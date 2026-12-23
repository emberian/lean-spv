import LeanSpv.Emit.Kernel

/-!
# Sample kernels (`LeanSpv.Emit.Suite`)

Small SIMT-Step programs that between them use every kind of instruction the emitter supports. The
tests write them as modules and give them to `spirv-val`.
-/

namespace LeanSpv.Emit.Suite

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt

structure Sample where
  name  : String
  iface : Interface
  prog  : Prog
  opts  : Options := {}

/-- Registers: 1 and 2 are 64- and 32-bit buffers, 3 the invocation index, 10… constants. -/
def common (extra : List (Id × Preload) := []) : Interface where
  preloads := [(1, .buffer 0 .u64), (2, .buffer 1 .u32), (3, .builtin .localInvocationIndex),
    (10, .const (.u32 0)), (11, .const (.u32 1)), (12, .const (.u32 32)), (13, .const (.u64 0)),
    (14, .const (.u64 1)), (15, .const (.u64 0x9E3779B97F4A7C15)), (16, .const (.u32 5)),
    (17, .const (.u64 63)), (18, .const (.bool true))] ++ extra

def straight (body : List Instr) : Prog := ⟨[{ label := 1, body, term := .return_ }]⟩

/-- Load element `idx` of `buf` into `r` (pointer in `p`). -/
def fetch (r p buf idx : Id) : List Instr := [.accessChain p buf idx, .load r p {}]
def put (p buf idx v : Id) : List Instr := [.accessChain p buf idx, .store p v {}]

def arith64 : Sample where
  name := "arith64"
  iface := common
  prog := straight (fetch 100 101 1 3 ++ [
    .bin 102 .iMul 100 15, .bin 103 .bitwiseAnd 102 17, .bin 104 .shiftLeftLogical 100 103,
    .bin 105 .shiftRightLogical 102 103, .bin 106 .shiftRightArithmetic 102 103, .bin 107 .bitwiseOr 104 105,
    .bin 108 .bitwiseXor 107 106, .un 109 .sNegate 108, .un 110 .not 109, .bin 111 .iSub 110 100,
    .bin 112 .uGreaterThan 111 14, .select 113 112 111 14, .bin 114 .uDiv 102 113, .bin 115 .uMod 102 113,
    .bin 116 .sLessThan 114 115, .un 117 .logicalNot 116, .select 118 117 114 115,
    .un 119 (.uConvert .u32) 118, .un 120 (.sConvert .u64) 119, .bin 121 .iAdd 120 118] ++ put 122 1 3 121)

def umul128 : Sample where
  name := "umul128"
  iface := common
  prog := straight (fetch 100 101 1 3 ++ [
    .uMulExtended 102 100 15, .compositeExtract 103 102 0, .compositeExtract 104 102 1,
    .bin 105 .bitwiseXor 103 104, .un 106 (.uConvert .u32) 105, .uMulExtended 107 106 16,
    .compositeExtract 108 107 1] ++ put 109 1 3 105 ++ put 110 2 3 108)

/-- An `if`/`else` whose results meet in an `OpPhi`. -/
def diamond : Sample where
  name := "diamond_phi"
  iface := common
  prog := ⟨[
    { label := 1, body := fetch 100 101 1 3 ++ [.bin 102 .uLessThan 100 15], merge := .selectionMerge 4,
      term := .branchCond 102 2 3 },
    { label := 2, body := [.bin 103 .iAdd 100 14], term := .branch 4 },
    { label := 3, body := [.bin 104 .iMul 100 15], term := .branch 4 },
    { label := 4, phis := [⟨105, [(103, 2), (104, 3)]⟩], body := put 106 1 3 105, term := .return_ }]⟩

/-- `for (i = 0; i < 32; i++) acc += i * K`, with the loop state in phis. -/
def whileLoop : Sample where
  name := "while_loop_phi"
  iface := common
  prog := ⟨[
    { label := 1, term := .branch 2 },
    { label := 2, phis := [⟨100, [(10, 1), (106, 4)]⟩, ⟨101, [(13, 1), (105, 4)]⟩],
      body := [.bin 102 .uLessThan 100 12], merge := .loopMerge 5 4, term := .branchCond 102 3 5 },
    { label := 3, body := [.un 103 (.uConvert .u64) 100, .bin 104 .iMul 103 15], term := .branch 4 },
    { label := 4, body := [.bin 105 .iAdd 101 104, .bin 106 .iAdd 100 11], term := .branch 2 },
    { label := 5, body := put 107 1 3 101, term := .return_ }]⟩

/-- A loop with a nested `if` that breaks. -/
def breakLoop : Sample where
  name := "loop_with_break"
  iface := common
  prog := ⟨[
    { label := 1, body := [.variable 100 .function .u32 1, .store 100 10 {}], term := .branch 2 },
    { label := 2, merge := .loopMerge 7 6, term := .branch 3 },
    { label := 3, body := [.load 101 100 {}, .bin 102 .uGreaterThanEqual 101 12], merge := .selectionMerge 5,
      term := .branchCond 102 4 5 },
    { label := 4, term := .branch 7 },
    { label := 5, body := [.bin 103 .iAdd 101 16, .store 100 103 {}], term := .branch 6 },
    { label := 6, term := .branch 2 },
    { label := 7, body := [.load 104 100 {}] ++ put 105 2 3 104, term := .return_ }]⟩

def switch : Sample where
  name := "switch"
  iface := common
  prog := ⟨[
    { label := 1, body := fetch 100 101 2 3, merge := .selectionMerge 5,
      term := .switch 100 4 [(0, 2), (7, 3)] },
    { label := 2, term := .branch 5 },
    { label := 3, term := .branch 5 },
    { label := 4, term := .branch 5 },
    { label := 5, phis := [⟨102, [(10, 2), (11, 3), (100, 4)]⟩], body := put 103 2 3 102, term := .return_ }]⟩

/-- Workgroup memory, a control barrier, and a read of the neighbour's element. -/
def ldsBarrier : Sample where
  name := "lds_barrier"
  iface := common [(20, .shared 0 .u64 32), (21, .const (.u32 31))]
  prog := straight (fetch 100 101 1 3 ++ put 102 20 3 100 ++ [
    .controlBarrier .workgroup .workgroup
      ⟨MemSemMask.acquireRelease.bits ||| MemSemMask.workgroupMemory.bits⟩,
    .bin 103 .iAdd 3 11, .bin 104 .bitwiseAnd 103 21] ++ fetch 105 106 20 104 ++ put 107 1 3 105)

def subgroupArith : Sample where
  name := "subgroup_arith"
  iface := common [(22, .builtin .subgroupInvocationId), (23, .builtin .subgroupSize)]
  prog := straight (fetch 100 101 1 3 ++ fetch 102 103 2 3 ++ [
    .group 104 (.arith .iAdd .reduce) [100], .group 105 (.arith .iAdd .exclusiveScan) [102],
    .group 106 (.arith .uMax .inclusiveScan) [102], .group 107 (.arith .bitwiseXor .reduce) [100],
    .group 108 (.arith .uMin .clusteredReduce 4) [102], .bin 109 .bitwiseXor 104 107,
    .bin 110 .iAdd 105 106, .bin 111 .iAdd 110 108, .bin 112 .iAdd 111 22, .bin 113 .iMul 112 23] ++
    put 114 1 3 109 ++ put 115 2 3 113)

def ballots : Sample where
  name := "ballot_vote"
  iface := common
  prog := straight (fetch 100 101 2 3 ++ [
    .bin 102 .uLessThan 100 12, .group 103 .ballot [102], .group 104 (.ballotBitCount .reduce) [103],
    .group 105 (.ballotBitCount .exclusiveScan) [103], .group 106 .ballotFindLSB [103],
    .group 107 .ballotFindMSB [103], .group 108 .elect [], .group 109 .all [102], .group 110 .any [102],
    .group 111 .allEqual [100], .bin 112 .logicalOr 108 109, .bin 113 .logicalAnd 110 111,
    .bin 114 .logicalNotEqual 112 113, .select 115 114 104 105, .bin 116 .iAdd 106 107,
    .bin 117 .iAdd 115 116, .compositeExtract 118 103 0, .bin 119 .bitwiseXor 117 118] ++ put 120 2 3 119)

def shuffles : Sample where
  name := "shuffle"
  iface := common
  prog := straight (fetch 100 101 1 3 ++ [
    .group 102 .shuffleXor [100, 11], .group 103 .broadcastFirst [100], .bin 104 .bitwiseXor 3 11,
    .group 105 .shuffle [100, 104], .group 106 .shuffleUp [100, 10], .group 107 .shuffleDown [100, 10],
    .bin 108 .iAdd 102 103, .bin 109 .bitwiseXor 105 106, .bin 110 .iAdd 108 109, .bin 111 .iAdd 110 107] ++
    put 112 1 3 111)

def bits : Sample where
  name := "bitfields_glsl"
  iface := common [(24, .const (.u32 8))]
  prog := straight (fetch 100 101 2 3 ++ [
    .bitFieldInsert 102 100 3 24 24, .bitFieldExtract 103 true 102 24 24, .bitFieldExtract 104 false 102 24 24,
    .un 105 .findUMsb 103, .un 106 .findILsb 104, .un 107 .findSMsb 103, .un 108 .bitReverse 105,
    .un 109 .bitCount 108, .bin 110 .uMin 106 107, .bin 111 .uMax 110 109, .bin 112 .sMin 111 103,
    .bin 113 .sMax 112 104, .compositeConstruct 114 [113, 100], .compositeConstruct 115 [103, 104],
    .bin 116 .iAdd 114 115, .compositeExtract 117 116 1] ++ put 118 2 3 117)

def atomics : Sample where
  name := "atomics"
  iface := common [(20, .shared 0 .u32 4)]
  prog :=
    let acc : Access := { atomic := true, scope := .workgroup }
    let sem : MemSemMask := ⟨MemSemMask.acquireRelease.bits ||| MemSemMask.workgroupMemory.bits⟩
    straight ([.accessChain 100 20 10, .atomicRmw 101 100 .iAdd 11 acc, .atomicRmw 102 100 .uMax 101 acc,
      .atomicRmw 103 100 .xor 102 { acc with sem },
      .atomicCompareExchange 104 100 11 10 { acc with sem }
        { acc with sem := ⟨MemSemMask.acquire.bits ||| MemSemMask.workgroupMemory.bits⟩ }, .load 105 100 acc, .store 100 105 acc,
      .memoryBarrier .workgroup sem, .arrayLength 106 2 0 4, .bin 107 .iAdd 104 106] ++ put 108 2 3 107)

def localArray : Sample where
  name := "function_array"
  iface := common [(21, .const (.u32 3)), (25, .builtin .globalInvocationIdX), (26, .builtin .workgroupIdX)]
  prog := straight ([.variable 100 .function .u64 4, .bin 101 .bitwiseAnd 25 21, .accessChain 102 100 101,
    .store 102 15 {}, .load 103 102 {}, .un 104 (.uConvert .u64) 26, .undef 105, .bin 106 .iAdd 103 104] ++
    put 107 1 3 106)
  opts := { undefTypes := [(105, .uint 64)] }

/-- Release and acquire through availability and visibility operations of the Vulkan memory model. -/
def vulkanModel : Sample where
  name := "vulkan_memory_model"
  iface := common
  prog :=
    let av : Access := { scope := .workgroup, sem := .makeAvailable }
    let vis : Access := { scope := .workgroup, sem := .makeVisible }
    straight ([.accessChain 100 1 3, .load 101 100 {}, .bin 102 .iAdd 101 14, .store 100 102 av,
      .controlBarrier .workgroup .workgroup ⟨MemSemMask.acquireRelease.bits ||| MemSemMask.uniformMemory.bits⟩,
      .bin 103 .bitwiseXor 3 11, .accessChain 104 1 103, .load 105 104 vis,
      .controlBarrier .workgroup .workgroup ⟨MemSemMask.acquireRelease.bits ||| MemSemMask.uniformMemory.bits⟩,
      .store 100 105 av])
  opts := { version := .v1_6, vulkanMemoryModel := true }

def samples : List Sample := [arith64, umul128, diamond, whileLoop, breakLoop, switch, ldsBarrier,
  subgroupArith, ballots, shuffles, bits, atomics, localArray, vulkanModel]

end LeanSpv.Emit.Suite
