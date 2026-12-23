import LeanSpv.Sbpf.Spec
import LeanSpv.Simt.Interface

/-!
# sBPF to Wave32 SPIR-V (`LeanSpv.Sbpf.Lower`)

One workgroup of 32 invocations runs 32 independent copies of a program, one per lane.

**Memory layout.** Binding 0 is an array of 64-bit words. A workgroup owns one record per lane; field
`k` of lane `u` in workgroup `g` is element `(g * R + k) * 32 + u`, where `R` is the number of fields:
`r0..r11`, the compute-unit meter, the status, then the memory window and the words behind it. The lanes'
records are interleaved, so that a field of all lanes is 32 consecutive elements. A narrow load shifts
and masks the word it lies in, and a narrow store writes the word back with some bits replaced; no other
lane touches that word.

**Control flow.** Each block becomes one block with the same label, merge annotation and targets.
SPIR-V does not allow a jump from inside nested constructs to a common exit, so a lane that has
stopped keeps following branches, with every effect suppressed, along a path on which the distance to
the nearest `exit` decreases (`drain`).

**Undefined behaviour.** Shift amounts are masked, divisors are replaced by 1 when they are 0, and
the index of a refused memory access is replaced by that of field 0 of the lane's own record.

Registers, meter and status are `Function` variables, loaded from the record on entry and written
back before `OpReturn`.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id StorageClass)
open LeanSpv.Cfg (MergeAnn Term Block Fn)
open LeanSpv.Simt

/-! ## Names -/

/-- Number of fields before the memory window. -/
def memField : Nat := 14
def cuField : Nat := 12
def statusField : Nat := 13

/-- Fields per record. -/
def SbpfCfgProg.fields (p : SbpfCfgProg) : Nat := memField + (p.memWords + p.spillWords)

def idSsbo : Id := 1
def idLocal : Id := 2
def idGroup : Id := 3
/-- Element index of field 0 of the lane's record. -/
def idBase : Id := 4
def idOffset : Id := 5

/-- The variable that holds field `k < memField`. -/
def vid (k : Nat) : Id := .ofNat (16 + k)

/-- Result `j` of the group of instructions numbered from `n`. -/
def tid (n j : Nat) : Id := .ofNat (n + j)

/-- Results per instruction group. -/
def stride : Nat := 64

/-! ## Distance to an exit -/

abbrev DrainTable := List (Id × Nat)

def DrainTable.dist (t : DrainTable) (l : Id) : Nat := (t.lookup l).getD 0

def relax (p : SbpfCfgProg) (t : DrainTable) : DrainTable :=
  p.blocks.map fun b => (b.label, match b.term with
    | .exit => 0
    | .jmp l => t.dist l + 1
    | .br _ _ _ l m => min (t.dist l) (t.dist m) + 1)

/-- `f n`, with `n` evaluated first. The kernel is lazy, and would otherwise recompute `n` at each use. -/
def forceNat {α : Type} (n : Nat) (f : Nat → α) : α := match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

def DrainTable.force {α : Type} : DrainTable → (DrainTable → α) → α
  | [], f => f []
  | (l, d) :: t, f => forceNat d fun d => DrainTable.force t fun t => f ((l, d) :: t)

theorem DrainTable.force_eq {α : Type} : ∀ (t : DrainTable) (f : DrainTable → α), t.force f = f t
  | [], _ => rfl
  | (l, d) :: t, f => by cases d <;> simp only [force, forceNat, force_eq t]

def relaxN (p : SbpfCfgProg) : Nat → DrainTable → DrainTable
  | 0, t => t
  | n + 1, t => (relax p t).force fun t' => if t' = t then t else relaxN p n t'

/-- Distance of every block to the nearest `exit`; blocks without one get large values. -/
def drainTable (p : SbpfCfgProg) : DrainTable :=
  relaxN p p.blocks.length (p.blocks.map fun b => (b.label, p.blocks.length))

/-- Does a stopped lane take the first of two targets? -/
def DrainTable.first (t : DrainTable) (l m : Id) : Bool := decide (t.dist l < t.dist m)

/-- Where a stopped lane goes from a block. -/
def DrainTable.drain (t : DrainTable) : SbpfTerm → Option Id
  | .exit => none
  | .jmp l => some l
  | .br _ _ _ l m => some (if t.first l m then l else m)

/-! ## Constants -/

def SbpfSrc.consts : SbpfSrc → List Scalar
  | .reg _ => []
  | .imm v => [.u64 (v.signExtend 64)]

/-- Added to a base register, this gives the offset into the window. -/
def windowOffset (p : SbpfCfgProg) (off : BitVec 16) : BitVec 64 := off.signExtend 64 - p.memBase

/-- The last offset in a word at which an access fits. -/
def SbpfSize.slack (w : SbpfSize) : BitVec 64 := BitVec.ofNat 64 (8 - w.bytes)

/-- Distance of field `k` from field 0. -/
def fieldConst (k : Nat) : Scalar := .u32 (BitVec.ofNat 32 (k * 32))

/-- The field of word `k` behind the window. -/
def SbpfCfgProg.spillField (p : SbpfCfgProg) (k : Nat) : Nat := memField + (p.memWords + k)

def SbpfInsn.consts (p : SbpfCfgProg) : SbpfInsn → List Scalar
  | .alu _ _ _ src => src.consts
  | .be w _ => (List.range w.bytes).map fun k => .u64 (BitVec.ofNat 64 (8 * k))
  | .lddw _ v => [.u64 v]
  | .load w _ _ off => [.u64 (windowOffset p off), .u64 w.slack, .u64 w.mask]
  | .store w _ off src => [.u64 (windowOffset p off), .u64 w.slack, .u64 w.mask] ++ src.consts
  | .spill k _ | .fill _ k => [fieldConst (p.spillField k)]
  | .trap => [.u64 Status.callDepth]

def SbpfTerm.consts : SbpfTerm → List Scalar
  | .br _ _ src _ _ => src.consts
  | _ => []

def SbpfBlock.costConst (b : SbpfBlock) : Scalar := .u64 (BitVec.ofNat 64 b.cost)

def SbpfBlock.consts (p : SbpfCfgProg) (b : SbpfBlock) : List Scalar :=
  b.costConst :: (b.body.flatMap (·.consts p) ++ b.term.consts)

/-- Elements per workgroup, as a constant. -/
def groupConst (p : SbpfCfgProg) : Scalar := .u32 (BitVec.ofNat 32 (p.fields * 32))

def fixedConsts (p : SbpfCfgProg) : List Scalar :=
  [.u64 0#64, .u64 1#64, .u64 2#64, .u64 3#64, .u64 7#64, .u64 14#64, .u64 63#64, .u64 255#64,
    .u64 (BitVec.ofNat 64 p.memWords), .u32 0#32, .u32 1#32, .u32 5#32, .u32 31#32, groupConst p] ++
  (List.range memField).map fieldConst

/-- All constants of the module, each once. -/
def pool (p : SbpfCfgProg) : List Scalar :=
  (fixedConsts p ++ p.blocks.flatMap (·.consts p)).eraseDups

/-- What lowering a block needs to know about the program. -/
structure Ctx where
  prog  : SbpfCfgProg
  pool  : List Scalar
  drain : DrainTable

def ctx (p : SbpfCfgProg) : Ctx := ⟨p, pool p, drainTable p⟩

/-- The id of a constant. -/
def Ctx.k (x : Ctx) (c : Scalar) : Id := .ofNat (32 + x.pool.idxOf c)

/-! ## Instructions -/

/-- Read a source operand; `tid n 1` if it needs an instruction. -/
def srcCode (n : Nat) : SbpfSrc → List Instr
  | .reg r => [.load (tid n 1) (vid r) {}]
  | .imm _ => []

def srcId (x : Ctx) (n : Nat) : SbpfSrc → Id
  | .reg _ => tid n 1
  | .imm v => x.k (.u64 (v.signExtend 64))

/-- A number as a constant of either width. -/
def scalarOf : SbpfWidth → Nat → Scalar
  | .w64, v => .u64 (BitVec.ofNat 64 v)
  | .w32, v => .u32 (BitVec.ofNat 32 v)

def shiftMask : SbpfWidth → Nat
  | .w64 => 63
  | .w32 => 31

/-- The operation itself on operands `a` and `b` of width `w`; the result is `coreId`. For divisions
`tid n 5` tells whether the divisor is zero. -/
def coreCode (x : Ctx) (n : Nat) (w : SbpfWidth) (op : SbpfAluOp) (a b : Id) : List Instr :=
  let bin o := [Instr.bin (tid n 8) o a b]
  let shift o := [Instr.bin (tid n 7) .bitwiseAnd b (x.k (scalarOf w (shiftMask w))),
    .bin (tid n 8) o a (tid n 7)]
  let divide o := [Instr.bin (tid n 5) .iEqual b (x.k (scalarOf w 0)),
    .select (tid n 6) (tid n 5) (x.k (scalarOf w 1)) b, .bin (tid n 8) o a (tid n 6)]
  match op with
  | .add => bin .iAdd
  | .sub => bin .iSub
  | .mul => bin .iMul
  | .or => bin .bitwiseOr
  | .and => bin .bitwiseAnd
  | .xor => bin .bitwiseXor
  | .div => divide .uDiv
  | .mod => divide .uMod
  | .lsh => shift .shiftLeftLogical
  | .rsh => shift .shiftRightLogical
  | .arsh => shift .shiftRightArithmetic
  | .mov => []
  | .neg => [.un (tid n 8) .sNegate a]

def coreId (n : Nat) (op : SbpfAluOp) (b : Id) : Id := match op with
  | .mov => b
  | _ => tid n 8

def SbpfAluOp.signExtends : SbpfAluOp → Bool
  | .add | .sub | .mul => true
  | _ => false

def SbpfAluOp.divides : SbpfAluOp → Bool
  | .div | .mod => true
  | _ => false

/-- The operation on 64-bit register values `tid n 0` and `y`; the result is `aluId`. -/
def aluCode (x : Ctx) (n : Nat) (w : SbpfWidth) (op : SbpfAluOp) (y : Id) : List Instr := match w with
  | .w64 => coreCode x n .w64 op (tid n 0) y
  | .w32 =>
    [.un (tid n 2) (.uConvert .u32) (tid n 0), .un (tid n 3) (.uConvert .u32) y] ++
      (coreCode x n .w32 op (tid n 2) (tid n 3) ++
      [.un (tid n 9) (if op.signExtends then .sConvert .u64 else .uConvert .u64)
        (coreId n op (tid n 3))])

def aluId (n : Nat) (w : SbpfWidth) (op : SbpfAluOp) (y : Id) : Id := match w with
  | .w64 => coreId n op y
  | .w32 => tid n 9

/-- Assign `v` to field `d` if `go`; `old` is its present value. -/
def assign (n : Nat) (go : Id) (d : Nat) (v old : Id) : List Instr :=
  [.select (tid n 10) go v old, .store (vid d) (tid n 10) {}]

/-- Stop with `code` if `live` and `bad`. -/
def stopIf (x : Ctx) (n : Nat) (live bad : Id) (code : BitVec 64) : List Instr :=
  [.bin (tid n 13) .logicalAnd live bad, .load (tid n 14) (vid statusField) {},
    .select (tid n 15) (tid n 13) (x.k (.u64 code)) (tid n 14), .store (vid statusField) (tid n 15) {}]

/-- Byte-swap accumulator before step `k`. -/
def beAcc (x : Ctx) (n : Nat) : Nat → Id
  | 0 => x.k (.u64 0#64)
  | k + 1 => tid n (4 * k + 19)

def beStep (x : Ctx) (n bytes k : Nat) : List Instr :=
  [.bin (tid n (4 * k + 16)) .shiftRightLogical (tid n 0) (x.k (.u64 (BitVec.ofNat 64 (8 * k)))),
    .bin (tid n (4 * k + 17)) .bitwiseAnd (tid n (4 * k + 16)) (x.k (.u64 255#64)),
    .bin (tid n (4 * k + 18)) .shiftLeftLogical (tid n (4 * k + 17))
      (x.k (.u64 (BitVec.ofNat 64 (8 * (bytes - 1 - k))))),
    .bin (tid n (4 * k + 19)) .bitwiseOr (beAcc x n k) (tid n (4 * k + 18))]

/-- Check an access of width `w` at `base + off`. `tid n 22` is its first byte in its word, `tid n 26` tells whether the address is
good, `tid n 27` whether the lane runs and it is, `tid n 33` is a pointer to the word, or to field 0
of the record if it is not. `windowCode` also loads the value there, as `tid n 34`. -/
def windowAddr (x : Ctx) (n : Nat) (live : Id) (w : SbpfSize) (base : SbpfReg) (off : BitVec 16) : List Instr :=
  [.load (tid n 20) (vid base) {},
    .bin (tid n 21) .iAdd (tid n 20) (x.k (.u64 (windowOffset x.prog off))),
    .bin (tid n 22) .bitwiseAnd (tid n 21) (x.k (.u64 7#64)),
    .bin (tid n 23) .uLessThanEqual (tid n 22) (x.k (.u64 w.slack)),
    .bin (tid n 24) .shiftRightLogical (tid n 21) (x.k (.u64 3#64)),
    .bin (tid n 25) .uLessThan (tid n 24) (x.k (.u64 (BitVec.ofNat 64 x.prog.memWords))),
    .bin (tid n 26) .logicalAnd (tid n 23) (tid n 25),
    .bin (tid n 27) .logicalAnd live (tid n 26),
    .bin (tid n 28) .iAdd (tid n 24) (x.k (.u64 14#64)),
    .select (tid n 29) (tid n 27) (tid n 28) (x.k (.u64 0#64)),
    .un (tid n 30) (.uConvert .u32) (tid n 29),
    .bin (tid n 31) .shiftLeftLogical (tid n 30) (x.k (.u32 5#32)),
    .bin (tid n 32) .iAdd idBase (tid n 31),
    .accessChain (tid n 33) idSsbo (tid n 32),
    .un (tid n 35) .logicalNot (tid n 26)]

def windowCode (x : Ctx) (n : Nat) (live : Id) (w : SbpfSize) (base : SbpfReg) (off : BitVec 16) : List Instr :=
  windowAddr x n live w base off ++ [.load (tid n 34) (tid n 33) {}]

/-- The part of the word `tid n 34` that an access reads; the result is `getId`. -/
def getCode (x : Ctx) (n : Nat) : SbpfSize → List Instr
  | .u64 => []
  | w => [.bin (tid n 36) .shiftLeftLogical (tid n 22) (x.k (.u64 3#64)),
    .bin (tid n 37) .shiftRightLogical (tid n 34) (tid n 36),
    .bin (tid n 38) .bitwiseAnd (tid n 37) (x.k (.u64 w.mask))]

def getId (n : Nat) : SbpfSize → Id
  | .u64 => tid n 34
  | _ => tid n 38

/-- The word `tid n 34` with the part that an access writes taken from `v`; the result is `putId`. The bits in which
the two differ are flipped where the mask allows it. -/
def putCode (x : Ctx) (n : Nat) (v : Id) : SbpfSize → List Instr
  | .u64 => []
  | w => [.bin (tid n 36) .shiftLeftLogical (tid n 22) (x.k (.u64 3#64)),
    .bin (tid n 37) .shiftLeftLogical (x.k (.u64 w.mask)) (tid n 36),
    .bin (tid n 38) .shiftLeftLogical v (tid n 36),
    .bin (tid n 39) .bitwiseXor (tid n 34) (tid n 38),
    .bin (tid n 40) .bitwiseAnd (tid n 39) (tid n 37),
    .bin (tid n 41) .bitwiseXor (tid n 34) (tid n 40)]

def putId (n : Nat) (v : Id) : SbpfSize → Id
  | .u64 => v
  | _ => tid n 41

/-- A pointer to field `k` of the record, `tid n 33`. `fieldCode` also loads what is there, as `tid n 34`. -/
def fieldAddr (x : Ctx) (n k : Nat) : List Instr :=
  [.bin (tid n 32) .iAdd idBase (x.k (fieldConst k)), .accessChain (tid n 33) idSsbo (tid n 32)]

def fieldCode (x : Ctx) (n k : Nat) : List Instr := fieldAddr x n k ++ [.load (tid n 34) (tid n 33) {}]

def insnCode (x : Ctx) (n : Nat) (live : Id) : SbpfInsn → List Instr
  | .alu w op d src =>
    [.load (tid n 0) (vid d) {}] ++ (srcCode n src ++ (aluCode x n w op (srcId x n src) ++
      if op.divides then
        [.un (tid n 11) .logicalNot (tid n 5), .bin (tid n 12) .logicalAnd live (tid n 11)] ++
          (assign n (tid n 12) d (aluId n w op (srcId x n src)) (tid n 0) ++
          stopIf x n live (tid n 5) Status.divByZero)
      else assign n live d (aluId n w op (srcId x n src)) (tid n 0)))
  | .be w d =>
    [.load (tid n 0) (vid d) {}] ++ ((List.range w.bytes).flatMap (beStep x n w.bytes) ++
      assign n live d (beAcc x n w.bytes) (tid n 0))
  | .lddw d v => [.load (tid n 0) (vid d) {}] ++ assign n live d (x.k (.u64 v)) (tid n 0)
  | .load w d b off =>
    windowCode x n live w b off ++ (getCode x n w ++ ([.load (tid n 0) (vid d) {}] ++
      (assign n (tid n 27) d (getId n w) (tid n 0) ++
        stopIf x n live (tid n 35) Status.accessViolation)))
  | .store w b off src =>
    windowCode x n live w b off ++ (srcCode n src ++ (putCode x n (srcId x n src) w ++
      ([.select (tid n 10) (tid n 27) (putId n (srcId x n src) w) (tid n 34), .store (tid n 33) (tid n 10) {}] ++
        stopIf x n live (tid n 35) Status.accessViolation)))
  | .spill k r => if k < x.prog.spillWords then
      fieldCode x n (x.prog.spillField k) ++ [.load (tid n 1) (vid r) {}, .select (tid n 10) live (tid n 1) (tid n 34),
        .store (tid n 33) (tid n 10) {}]
    else []
  | .fill d k => if k < x.prog.spillWords then
      fieldCode x n (x.prog.spillField k) ++ ([.load (tid n 0) (vid d) {}] ++ assign n live d (tid n 34) (tid n 0))
    else []
  | .trap => [.un (tid n 11) .logicalNot live, .bin (tid n 12) .logicalAnd live (tid n 11)] ++ stopIf x n live live Status.callDepth

/-- The Boolean that tells whether the lane still runs after the instruction. -/
def liveAfter (n : Nat) (live : Id) : SbpfInsn → Id
  | .alu _ op _ _ => if op.divides then tid n 12 else live
  | .load .. | .store .. => tid n 27
  | .trap => tid n 12
  | _ => live

def bodyCode (x : Ctx) : Nat → Id → List SbpfInsn → List Instr
  | _, _, [] => []
  | n, live, i :: is => insnCode x n live i ++ bodyCode x (n + stride) (liveAfter n live i) is

def liveAtEnd : Nat → Id → List SbpfInsn → Id
  | _, live, [] => live
  | n, live, i :: is => liveAtEnd (n + stride) (liveAfter n live i) is

/-! ## Blocks -/

/-- Pay for the block; `tid n 4` tells whether the lane still runs. -/
def chargeCode (x : Ctx) (n : Nat) (cost : Scalar) : List Instr :=
  [.load (tid n 0) (vid cuField) {}, .load (tid n 1) (vid statusField) {},
    .bin (tid n 2) .iEqual (tid n 1) (x.k (.u64 0#64)),
    .bin (tid n 3) .uGreaterThanEqual (tid n 0) (x.k cost),
    .bin (tid n 4) .logicalAnd (tid n 2) (tid n 3),
    .bin (tid n 5) .iSub (tid n 0) (x.k cost),
    .select (tid n 6) (tid n 4) (tid n 5) (tid n 0),
    .store (vid cuField) (tid n 6) {},
    .un (tid n 7) .logicalNot (tid n 3),
    .bin (tid n 8) .logicalAnd (tid n 2) (tid n 7),
    .select (tid n 9) (tid n 8) (x.k (.u64 Status.outOfCu)) (tid n 1),
    .store (vid statusField) (tid n 9) {}]

/-- A free block only has to know whether the lane still runs. -/
def freeCode (x : Ctx) (n : Nat) : List Instr :=
  [.load (tid n 1) (vid statusField) {}, .bin (tid n 4) .iEqual (tid n 1) (x.k (.u64 0#64))]

def payCode (x : Ctx) (n : Nat) (b : SbpfBlock) : List Instr :=
  if b.cost = 0 then freeCode x n else chargeCode x n b.costConst

/-- Copy field `k` from the record into its variable. -/
def copyIn (x : Ctx) (n k : Nat) : List Instr :=
  [.bin (tid n (3 * k)) .iAdd idBase (x.k (fieldConst k)),
    .accessChain (tid n (3 * k + 1)) idSsbo (tid n (3 * k)),
    .load (tid n (3 * k + 2)) (tid n (3 * k + 1)) {}, .store (vid k) (tid n (3 * k + 2)) {}]

/-- Copy the variable of field `k` back into the record. -/
def copyOut (x : Ctx) (n k : Nat) : List Instr :=
  [.bin (tid n (3 * k)) .iAdd idBase (x.k (fieldConst k)),
    .accessChain (tid n (3 * k + 1)) idSsbo (tid n (3 * k)),
    .load (tid n (3 * k + 2)) (vid k) {}, .store (tid n (3 * k + 1)) (tid n (3 * k + 2)) {}]

/-- Start of the entry block. -/
def prologue (x : Ctx) (n : Nat) : List Instr :=
  (List.range memField).map (fun k => .variable (vid k) .function .u64 1) ++
    [.bin idOffset .iMul idGroup (x.k (groupConst x.prog)), .bin idBase .iAdd idOffset idLocal] ++
    (List.range memField).flatMap (copyIn x n)

/-- The comparison `a <cond> b`; the result is `tid n 8`. -/
def condCode (x : Ctx) (n : Nat) (c : SbpfCond) (a b : Id) : List Instr :=
  let bin o := [Instr.bin (tid n 8) o a b]
  match c with
  | .jeq => bin .iEqual
  | .jne => bin .iNotEqual
  | .jgt => bin .uGreaterThan
  | .jge => bin .uGreaterThanEqual
  | .jlt => bin .uLessThan
  | .jle => bin .uLessThanEqual
  | .jsgt => bin .sGreaterThan
  | .jsge => bin .sGreaterThanEqual
  | .jslt => bin .sLessThan
  | .jsle => bin .sLessThanEqual
  | .jset => [.bin (tid n 7) .bitwiseAnd a b, .bin (tid n 8) .iNotEqual (tid n 7) (x.k (.u64 0#64))]

/-- Code before the terminator. A branch condition is `tid n 11`: the comparison if the lane runs, the
way out if it has stopped. -/
def termCode (x : Ctx) (n : Nat) (live : Id) : SbpfTerm → List Instr
  | .exit => (List.range memField).flatMap (copyOut x n)
  | .jmp _ => []
  | .br c d src t f =>
    [.load (tid n 0) (vid d) {}] ++ (srcCode n src ++ (condCode x n c (tid n 0) (srcId x n src) ++
      if x.drain.first t f then
        [.un (tid n 10) .logicalNot live, .bin (tid n 11) .logicalOr (tid n 10) (tid n 8)]
      else [.bin (tid n 11) .logicalAnd live (tid n 8)]))

def SbpfTerm.lower (n : Nat) : SbpfTerm → Term
  | .exit => .return_
  | .jmp t => .branch t
  | .br _ _ _ t f => .branchCond (tid n 11) t f

/-- Ids set aside for a block. -/
def SbpfBlock.idCount (b : SbpfBlock) : Nat := stride * (b.body.length + 3)

/-- The block's code from the charge on. The body starts at `n + 2 * stride`. -/
def mainCode (x : Ctx) (n : Nat) (b : SbpfBlock) : List Instr :=
  payCode x (n + stride) b ++ bodyCode x (n + 2 * stride) (tid (n + stride) 4) b.body ++
    termCode x (n + stride * (b.body.length + 2))
      (liveAtEnd (n + 2 * stride) (tid (n + stride) 4) b.body) b.term

def lowerBlock (x : Ctx) (n : Nat) (b : SbpfBlock) : Block Instr where
  label := b.label
  merge := b.merge
  body := (if b.label = x.prog.entry then prologue x n else []) ++ mainCode x n b
  term := b.term.lower (n + stride * (b.body.length + 2))

def lowerBlocks (x : Ctx) : Nat → List SbpfBlock → List (Block Instr)
  | _, [] => []
  | n, b :: bs => lowerBlock x n b :: lowerBlocks x (n + b.idCount) bs

/-- First id not taken by names and constants. -/
def firstTemp (p : SbpfCfgProg) : Nat := 32 + (pool p).length

def idBound (p : SbpfCfgProg) : Nat := firstTemp p + (p.blocks.map (·.idCount)).sum

/-- The compiler. -/
def compileSbpfWave32 (p : SbpfCfgProg) : Prog := ⟨lowerBlocks (ctx p) (firstTemp p) p.blocks⟩

/-- What the ids the program does not define stand for. -/
def sbpfInterface (p : SbpfCfgProg) : Interface where
  localSize := (32, 1, 1)
  preloads := [(idSsbo, .buffer 0 .u64), (idLocal, .builtin .localInvocationIndex),
    (idGroup, .builtin .workgroupIdX)] ++ (pool p).mapIdx fun i c => (.ofNat (32 + i), .const c)

/-! ## Well-formed programs -/

def SbpfTerm.shape : SbpfTerm → Term
  | .exit => .return_
  | .jmp t => .branch t
  | .br _ _ _ t f => .branchCond 0 t f

/-- The control-flow graph of the program itself. -/
def SbpfCfgProg.cfg (p : SbpfCfgProg) : Fn SbpfInsn :=
  ⟨p.blocks.map fun b => { label := b.label, merge := b.merge, body := b.body, term := b.term.shape }⟩

/-- What the compiler needs of a program to be correct, apart from the shape of its graph. -/
structure SbpfCfgProg.Runnable (p : SbpfCfgProg) : Prop where
  nonempty : p.blocks ≠ []
  nodup : (p.blocks.map (·.label)).Nodup
  /-- Every branch goes to a block other than the first. -/
  targets : ∀ b ∈ p.blocks, ∀ l ∈ b.term.shape.succs, l ∈ p.blocks.map (·.label) ∧ l ≠ p.entry
  /-- From every block an `exit` can be reached: some successor is nearer to one. -/
  exits : ∀ b ∈ p.blocks, ∀ l, (drainTable p).drain b.term = some l →
    (drainTable p).dist l < (drainTable p).dist b.label
  /-- No loop is free. -/
  progress : ∀ b ∈ p.blocks, b.cost = 0 → ∀ l ∈ b.term.shape.succs, p.hopsAt l < b.hops
  costs : ∀ b ∈ p.blocks, b.cost < 2 ^ 64
  /-- Ids fit into 32 bits. -/
  ids : idBound p ≤ 2 ^ 32
  /-- Indices into one workgroup's records fit into 32 bits. -/
  window : p.fields * 32 < 2 ^ 32

/-- Conditions on the source program. -/
structure SbpfCfgProg.WellFormed (p : SbpfCfgProg) : Prop extends p.Runnable where
  /-- The program's graph is structured in the sense of SPIR-V. -/
  structured : Cfg.checkStructuredCfgFast p.cfg = true

/-- The condition `exits` for a given table. -/
def exitsOk (p : SbpfCfgProg) (t : DrainTable) : Bool :=
  p.blocks.all fun b => match t.drain b.term with
    | none => true
    | some l => decide (t.dist l < t.dist b.label)

theorem exitsOk_iff {p : SbpfCfgProg} {t : DrainTable} :
    exitsOk p t = true ↔ ∀ b ∈ p.blocks, ∀ l, t.drain b.term = some l → t.dist l < t.dist b.label := by
  rw [exitsOk, List.all_eq_true]
  constructor
  · intro h x hx l hl
    have := h x hx
    rw [hl] at this; simpa using this
  · intro h x hx
    cases e : t.drain x.term with
    | none => rfl
    | some l => simpa using h x hx l e

/-- `Runnable` as a computation. -/
def SbpfCfgProg.runnable? (p : SbpfCfgProg) : Bool :=
  !p.blocks.isEmpty && decide (p.blocks.map (·.label)).Nodup &&
  (p.blocks.all fun b => b.term.shape.succs.all fun l => (p.blocks.map (·.label)).contains l && l != p.entry) &&
  (drainTable p).force (exitsOk p) &&
  (p.blocks.all fun b => b.cost != 0 || b.term.shape.succs.all fun l => decide (p.hopsAt l < b.hops)) &&
  (p.blocks.all fun b => decide (b.cost < 2 ^ 64)) && decide (idBound p ≤ 2 ^ 32) &&
  decide (p.fields * 32 < 2 ^ 32)

theorem SbpfCfgProg.runnable?_iff (p : SbpfCfgProg) : p.runnable? = true ↔ p.Runnable := by
  simp only [runnable?, DrainTable.force_eq, Bool.and_eq_true, exitsOk_iff, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, h3, h4, fun b hb h0 => (h5 b hb).resolve_left fun h => h h0, h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun b hb => ?_⟩, h6⟩, h7⟩, h8⟩
    by_cases h0 : b.cost = 0
    · exact .inr (h5 b hb h0)
    · exact .inl h0

instance (p : SbpfCfgProg) : Decidable p.Runnable := decidable_of_iff _ p.runnable?_iff

instance (p : SbpfCfgProg) : Decidable p.WellFormed :=
  decidable_of_iff (p.Runnable ∧ Cfg.checkStructuredCfgFast p.cfg = true)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.toRunnable, h.structured⟩⟩

end LeanSpv.Sbpf
