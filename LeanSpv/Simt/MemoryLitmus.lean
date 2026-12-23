import LeanSpv.Simt.Litmus

/-!
# Byte-granular memory (`LeanSpv.Simt.MemoryLitmus`)

One storage buffer with 8-, 16-, 32- and 64-bit members and a `uvec4`, accessed at every width.
-/

namespace LeanSpv.Simt.Litmus

open LeanSpv.Core LeanSpv.Cfg

/-- `struct { uint hdr; uint8_t a; uint8_t b; uint16_t c; uint64_t reg; uvec4 hash; }` with offsets
0, 4, 5, 6, 8 and 16: 32 bytes in binding 0, uninitialized except for `hdr`. -/
def structMem : Mem :=
  [⟨.storageBuffer, 0, (leBytes 4 0xCAFE0001).map some ++ List.replicate 28 none, false⟩]

def uvec4 : MemLayout := ElemTy.u32.vec 4

/-- Write every member, then read them back, `reg` also as two halves and `b`, `c` as part of a word.
Registers: `1` = the buffer, `2`–`6` = the values to store. -/
def structProg : Prog := ⟨[
  { label := 10, term := .return_, body := [
      .ptrChain 11 1 0 [] (some .u32), .ptrChain 12 1 4 [] (some .u8), .ptrChain 13 1 5 [] (some .u8),
      .ptrChain 14 1 6 [] (some .u16), .ptrChain 15 1 8 [] (some .u64), .ptrChain 16 1 16 [] (some .u32),
      .store 12 2 {}, .store 13 3 {}, .store 14 4 {}, .store 15 5 {}, .storeComposite 16 6 uvec4 {},
      .load 20 11 {}, .load 21 12 {}, .load 22 13 {}, .load 23 14 {}, .load 24 15 {},
      .loadComposite 25 16 uvec4 {},
      -- the same bytes at other widths
      .ptrChain 17 1 12 [] (some .u32), .ptrChain 18 1 4 [] (some .u32), .ptrChain 19 1 8 [] (some .u32),
      .load 26 19 {}, .load 27 17 {}, .load 28 18 {}, .loadComposite 29 15 [(0, .u32), (4, .u32)] {}] }]⟩

def structStart : State 1 :=
  init structProg (fun _ => true) (fun _ =>
    [(1, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (2, .scalar (.u8 0xAA)), (3, .scalar (.u8 0xBB)),
      (4, .scalar (.u16 0xCCDD)), (5, .scalar (.u64 0x1122334455667788)),
      (6, .comp [.u32 1, .u32 2, .u32 3, .u32 4])]) structMem

def structResult (s : State 1) : Bool :=
  s.core.ub.isNone && (!isDone s ||
    (reg s 0 20 == some (.scalar (.u32 0xCAFE0001)) && reg s 0 21 == some (.scalar (.u8 0xAA)) &&
      reg s 0 22 == some (.scalar (.u8 0xBB)) && reg s 0 23 == some (.scalar (.u16 0xCCDD)) &&
      reg s 0 24 == some (.scalar (.u64 0x1122334455667788)) &&
      reg s 0 25 == some (.comp [.u32 1, .u32 2, .u32 3, .u32 4]) &&
      reg s 0 26 == some (.scalar (.u32 0x55667788)) && reg s 0 27 == some (.scalar (.u32 0x11223344)) &&
      reg s 0 28 == some (.scalar (.u32 0xCCDDBBAA)) &&
      reg s 0 29 == some (.comp [.u32 0x55667788, .u32 0x11223344])))

/-- Every execution is free of undefined behaviour, and a complete one reads every member back, the
64-bit one also as its two halves, low half first. -/
theorem heterogeneous_ssbo_struct_ok {p : SimtStepPolicy} :
    Safe p env structProg structStart ∧
    (∀ tr s, Exec SSO env structProg structStart tr s → structResult s = true) ∧
    ∃ tr s, Exec SSO env structProg structStart tr s ∧ s.core.done := by
  have h : ∀ tr s, Exec SSO env structProg structStart tr s → structResult s = true :=
    fun _ _ he => explored_all (fuel := 100) (P := structResult) rfl (by decide +kernel) he
  refine ⟨safe_of_safe_sso (fun tr s he => ?_) p, h, ?_⟩
  · have := h tr s he
    simp only [structResult, Bool.and_eq_true] at this
    simpa using this.1
  · obtain ⟨tr, s, he, hd⟩ := exec_of_schedule (P := isDone) (pol := SSO) (env := env)
      (prog := structProg) (s := structStart) (List.replicate 26 (.lane 0 0)) (by decide +kernel)
    exact ⟨tr, s, he, (isDone_iff s).mp hd⟩

/-- A `uvec4` store is one step that emits one event per component. -/
theorem composite_events :
    (match execInstr .sc 0 (structStart.core.threads 0) structMem
        (.storeComposite 1 6 uvec4 {}) with
      | .ok r => r.2.2.map (·.1)
      | .ub _ => []) =
      [.write ⟨.storageBuffer, 0, 0⟩ 4 1 false, .write ⟨.storageBuffer, 0, 4⟩ 4 2 false,
        .write ⟨.storageBuffer, 0, 8⟩ 4 3 false, .write ⟨.storageBuffer, 0, 12⟩ 4 4 false] := by
  decide +kernel

/-- Under `MemMode.free` one oracle value supplies all 16 bytes of a `uvec4`. -/
theorem composite_oracle :
    (match execInstr .free 0x00000004000000030000000200000001 (structStart.core.threads 0) structMem
        (.loadComposite 30 1 uvec4 {}) with
      | .ok r => r.1.regs.lookup 30
      | .ub _ => none) = some (.comp [.u32 1, .u32 2, .u32 3, .u32 4]) := by
  decide +kernel

/-! ### What memory still forbids -/

/-- The undefined behaviour of a load of type `ty` at byte `off` of `structMem`. -/
def loadUb (off : Nat) (ty : ElemTy) : Option UbReason :=
  (Mem.read structMem ⟨.storageBuffer, 0, off, ty⟩).ub?

theorem byte_memory_teeth :
    loadUb 0 .u32 = none ∧ loadUb 3 .u8 = none ∧
    -- half of these bytes are initialized
    loadUb 0 .u64 = some .uninitializedRead ∧
    loadUb 2 .u32 = some .misalignedAccess ∧ loadUb 4 .u64 = some .misalignedAccess ∧
    loadUb 31 .u8 = some .uninitializedRead ∧ loadUb 32 .u8 = some .outOfBoundsAccess := by
  decide +kernel

/-- A store that covers only part of a 64-bit member leaves the rest uninitialized. -/
theorem partial_store_teeth :
    (do let m ← Mem.write structMem ⟨.storageBuffer, 0, 8, .u32⟩ 7
        m.read ⟨.storageBuffer, 0, 8, .u64⟩ : Res (BitVec 64)) = .ub .uninitializedRead := by
  decide +kernel

/-! ### Signed indices -/

/-- An index into an array of bytes, of a signed or an unsigned type. -/
def element (signed : Bool) (i : Scalar) : Option (Res Value) :=
  let th : Thread := { dyn := .entry 10, regs := [(1, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u8⟩)), (2, .scalar i)] }
  match execInstr .sc 0 th [] (.ptrChain 11 1 0 [⟨2, 1, none, signed⟩]) with
  | .ok r => (r.1.regs.lookup 11).map .ok
  | .ub r => some (.ub r)

/-- "Each index … is treated as signed" when its type is: the bits `0xFF` are element 255 for an unsigned index and
out of bounds for a signed one, in an array of any length; a positive signed index is an ordinary one. -/
theorem signed_index_teeth :
    element false (.u8 0xFF) = some (.ok (.scalar (.ptr ⟨.storageBuffer, 0, 255, .u8⟩))) ∧
    element true (.u8 0xFF) = some (.ub .outOfBoundsAccess) ∧
    element true (.u16 0xFFFF) = some (.ub .outOfBoundsAccess) ∧
    element true (.u32 0xFFFFFFFF) = some (.ub .outOfBoundsAccess) ∧
    element true (.u8 0x7F) = some (.ok (.scalar (.ptr ⟨.storageBuffer, 0, 127, .u8⟩))) := by
  decide +kernel

/-! ### Device addresses -/

/-- Buffer 1 is at device address `2^32` and holds the address of its element 2 in element 0. -/
def deviceMem : Mem := [.ofWords .physicalStorageBuffer 1 .u64 [some 0x100000010, some 0, some 99]]

/-- `*(*p)`, for `p` the address in register `1`: load an address, convert it, load through it. -/
def derefProg : Prog := ⟨[
  { label := 10, term := .return_, body := [
      .convertUToPtr 11 1 .u64, .load 12 11 {}, .convertUToPtr 13 12 .u64, .load 14 13 {},
      .convertPtrToU 15 13 .u64] }]⟩

def derefStart (a : BitVec 64) : State 1 :=
  init derefProg (fun _ => true) (fun _ => [(1, .scalar (.u64 a))]) deviceMem

/-- Following a stored address works, and converting the pointer back gives the address. -/
theorem device_address_ok {tr : List Emit} {s : State 1}
    (h : Exec SSO env derefProg (derefStart 0x100000000) tr s) :
    (s.core.ub.isNone && (!isDone s || (reg s 0 14 == some (.scalar (.u64 99)) &&
      reg s 0 15 == some (.scalar (.u64 0x100000010))))) = true :=
  explored_all (fuel := 50) (P := fun s => s.core.ub.isNone && (!isDone s ||
    (reg s 0 14 == some (.scalar (.u64 99)) && reg s 0 15 == some (.scalar (.u64 0x100000010))))) rfl
    (by decide +kernel) h

/-- Does dereferencing `a` access memory out of bounds? -/
def badDeref (a : BitVec 64) : Bool :=
  match runChoices SSO env derefProg (List.replicate 3 (.lane 0 0)) (derefStart a) with
  | some r => r.1.core.ub == some .outOfBoundsAccess
  | none => false

/-- Dereferencing null, an address in no buffer, and an address past the end of one. -/
theorem device_address_teeth : ∀ a ∈ [(0 : BitVec 64), 0x200000000, 0x100000018],
    ¬ Safe SSO env derefProg (derefStart a) := by
  intro a ha hs
  have key : [(0 : BitVec 64), 0x200000000, 0x100000018].all badDeref = true := by decide +kernel
  obtain ⟨tr, s, he, hu⟩ := exec_of_schedule (pol := SSO) (env := env) (prog := derefProg)
    (s := derefStart a) (P := fun s => s.core.ub == some .outOfBoundsAccess)
    (List.replicate 3 (.lane 0 0)) (List.all_eq_true.mp key a ha)
  rw [hs tr s he] at hu
  cases hu

/-- `OpCopyMemory` of 12 bytes, and reading them back through `OpVectorShuffle` with an undefined
component. -/
theorem copy_and_shuffle :
    (match runChoices (n := 1) SSO env ⟨[{ label := 10, term := .return_, body := [
        .ptrChain 11 1 0 [] (some .u32), .ptrChain 12 1 12 [] (some .u32),
        .copyMemory 12 11 (ElemTy.u32.vec 3) {} {}, .loadComposite 13 12 (ElemTy.u32.vec 3) {},
        .vectorShuffle 14 13 13 [2, 0xFFFFFFFF, 3]] }]⟩ (List.replicate 6 (.lane 0 0))
        (init ⟨[{ label := 10, term := .return_ }]⟩ (fun _ => true)
          (fun _ => [(1, .scalar (.ptr g))]) (gMem [5, 6, 7, 0, 0, 0])) with
      | some r => reg r.1 0 14 == some (.comp [.u32 7, .poison, .u32 5]) &&
          memIs r.1 [5, 6, 7, 5, 6, 7]
      | none => false) = true := by decide +kernel

#leanspv_verify_axioms heterogeneous_ssbo_struct_ok
#leanspv_verify_axioms composite_events
#leanspv_verify_axioms composite_oracle
#leanspv_verify_axioms byte_memory_teeth
#leanspv_verify_axioms partial_store_teeth
#leanspv_verify_axioms signed_index_teeth
#leanspv_verify_axioms device_address_ok
#leanspv_verify_axioms device_address_teeth
#leanspv_verify_axioms copy_and_shuffle

end LeanSpv.Simt.Litmus
