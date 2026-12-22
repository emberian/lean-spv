import LeanSpv.Simt.Explore
import LeanSpv.Simt.Outline
import LeanSpv.Cfg.StructuredCfg

/-!
# Round-ownership stage handoff on Wave32 (`LeanSpv.Examples.RoundHandoff`)

Each of 32 shared slots has one owner per round: slot `s` belongs to lane `s` in round 0 and to lane
`s - 1 (mod 32)` in round 1. In round 0 a lane fills its slot; after an `OpControlBarrier` it reads
and overwrites the slot it owns next. No slot is ever touched by a lane that does not own it in the
current round, so the kernel needs no atomics.

```glsl
shared uint slot[32];
slot[lane] = x[lane];
subgroupBarrier();
uint next = (lane + 1) & 31;
slot[next] = slot[next] + x[lane];
```

`handoff_final`: under every policy each slot ends up with both owners' contributions, for all inputs
`x`. The slots start uninitialized, so `handoff_safe` includes that round 1 never reads a slot before
its previous owner has written it. `noBarrier_unsafe` shows that this is the barrier's doing.
-/

namespace LeanSpv.Examples.RoundHandoff

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt

/-- Memory semantics of the barrier: acquire-release on `Workgroup` storage, with availability and
visibility. -/
def barrierSem : MemSemMask :=
  ⟨MemSemMask.acquireRelease.bits ||| MemSemMask.workgroupMemory.bits |||
    MemSemMask.makeAvailable.bits ||| MemSemMask.makeVisible.bits⟩

/-- Plain non-private accesses; the barrier's semantics make them available and visible. -/
def acc : Access := { scope := .subgroup }

def fill : List Instr :=
  [.accessChain 20 3 1, .load 21 20 acc, .accessChain 22 2 1, .store 22 21 acc]
def takeOver : List Instr :=
  [.bin 23 .iAdd 1 4, .bin 24 .bitwiseAnd 23 5, .accessChain 25 2 24, .load 26 25 acc,
    .bin 27 .iAdd 26 21, .store 25 27 acc]

def prog : Prog := ⟨[
  { label := 200, term := .return_,
    body := fill ++ [.controlBarrier .subgroup .subgroup barrierSem] ++ takeOver }]⟩

theorem prog_valid : StructurallyValid prog := checkStructuredCfg_sound _ (by decide +kernel)

def slots : Ptr := ⟨.workgroup, 0, 0, .u32⟩
def xs : Ptr := ⟨.storageBuffer, 1, 0, .u32⟩

/-- Preloaded: `1` = `SubgroupLocalInvocationId`, `2` = `slot`, `3` = `x`, `4` = 1, `5` = 31. -/
def regs (t : Fin 32) : List (Id × Value) :=
  [(1, .scalar (.u32 (BitVec.ofNat 32 t.val))), (2, .scalar (.ptr slots)), (3, .scalar (.ptr xs)),
    (4, .scalar (.u32 1)), (5, .scalar (.u32 31))]

def cell (v : UInt32) : Option (BitVec 64) := some (v.toBitVec.setWidth 64)

def mem (x : Fin 32 → UInt32) (slot : Fin 32 → Option (BitVec 64)) : Mem :=
  [.ofWords .workgroup 0 .u32 (List.ofFn slot),
    .ofWords .storageBuffer 1 .u32 (List.ofFn fun i => cell (x i))]

/-- All 32 lanes at the entry block, the slots uninitialized. -/
def start (p : Prog) (x : Fin 32 → UInt32) : State 32 :=
  init p (fun _ => true) regs (mem x fun _ => none)

/-- The slot lane `t` owns in round 1. -/
def next (t : Fin 32) : Fin 32 := ⟨(t.val + 1) % 32, Nat.mod_lt _ (by decide)⟩
/-- The round-1 owner of slot `s`. -/
def owner (s : Fin 32) : Fin 32 := ⟨(s.val + 31) % 32, Nat.mod_lt _ (by decide)⟩

theorem owner_next (t : Fin 32) : owner (next t) = t := by
  apply Fin.ext; simp only [owner, next]; omega
theorem next_owner (s : Fin 32) : next (owner s) = s := by
  apply Fin.ext; simp only [owner, next]; omega

/-- A slot holds its first owner's value after round 0 and the sum after round 1. -/
def slotAt (x : Fin 32 → UInt32) (k : Fin 32 → Nat) (s : Fin 32) : Option (BitVec 64) :=
  if 11 < k (owner s) then cell (x s + x (owner s))
  else if 4 < k s then cell (x s) else none

/-! ## The outline -/

section
variable (x : Fin 32 → UInt32)

def lane32 (t : Fin 32) : BitVec 32 := BitVec.ofNat 32 t.val
def xv (t : Fin 32) : BitVec 32 := ((x t).toBitVec.setWidth 64).setWidth 32
def nx (t : Fin 32) : BitVec 32 := (lane32 t + 1) &&& 31

def full (t : Fin 32) : List (Id × Value) :=
  [(27, .scalar (.u32 (xv x (next t) + xv x t))), (26, .scalar (.u32 (xv x (next t)))),
    (25, .scalar (.ptr ⟨.workgroup, 0, 0 + 4 * (nx t).toNat, .u32⟩)), (24, .scalar (.u32 (nx t))),
    (23, .scalar (.u32 (lane32 t + 1))),
    (22, .scalar (.ptr ⟨.workgroup, 0, 0 + 4 * (lane32 t).toNat, .u32⟩)),
    (21, .scalar (.u32 (xv x t))),
    (20, .scalar (.ptr ⟨.storageBuffer, 1, 0 + 4 * (lane32 t).toNat, .u32⟩))] ++ regs t

def rows : List Row := walk prog (fun _ => true) 20 { dyn := .entry 200, regs := 5 }
def row (k : Nat) : Row := rows[k]?.getD { dyn := .entry 0, regs := 0 }
def tr (t : Fin 32) (k : Nat) : Thread := (row k).thread (full x t)

theorem lane32_toNat (t : Fin 32) : (lane32 t).toNat = t.val := by
  simp only [lane32, BitVec.toNat_ofNat]; omega
theorem nx_toNat : ∀ t : Fin 32, (nx t).toNat = (next t).val := by decide +kernel

theorem xv_eq (t : Fin 32) : xv x t = (x t).toBitVec := by
  simp only [xv]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]; have := (x t).toBitVec.isLt; omega

theorem read_x {slot : Fin 32 → Option (BitVec 64)} (t : Fin 32) :
    (mem x slot).read ⟨.storageBuffer, 1, 0 + 4 * (lane32 t).toNat, .u32⟩ =
      .ok ((x t).toBitVec.setWidth 64) :=
  read_ofFn (i := t) (f := fun i => cell (x i)) rfl
    (by simp only [lane32_toNat, ElemTy.bytes, Nat.zero_add]) rfl (ElemTy.trunc_u32 _)

theorem write_slot {slot slot' : Fin 32 → Option (BitVec 64)} {off : Nat} (i : Fin 32)
    (v : BitVec 64) (ho : off = 4 * i.val)
    (hs : (fun j => if j = i then some v else slot j) = slot') :
    (mem x slot).write ⟨.workgroup, 0, off, .u32⟩ v = .ok (mem x slot') := by
  rw [write_ofFn (i := i) (f := slot) rfl ho]
  show Res.ok [(Buffer.ofWords .workgroup 0 .u32 (List.ofFn slot)).store off .u32 v, _] = _
  rw [store_ofFn (i := i) ho, hs]; rfl

/-- Steps that do not store leave `slotAt` as it is. -/
theorem slotAt_bump {k : Fin 32 → Nat} {t : Fin 32} (h1 : k t ≠ 4) (h2 : k t ≠ 11) :
    slotAt x (bump k t) = slotAt x k := by
  funext s; simp only [slotAt, lt_bump h1, lt_bump h2]

theorem slotAt_fill {k : Fin 32 → Nat} {t : Fin 32} (h : k t = 4) (hg : Together [5] k) :
    (fun j => if j = t then some ((xv x t).setWidth 64) else slotAt x k j) =
      slotAt x (bump k t) := by
  have h2 : k t ≠ 11 := by omega
  funext s
  simp only [slotAt, lt_bump h2]
  by_cases hs : s = t
  · subst hs
    have : ¬ 11 < k (owner s) := fun hx => by
      have := hg 5 (by simp) (owner s) s (by omega); omega
    simp [this, bump, h, cell, xv_eq]
  · simp [hs, bump]

theorem slotAt_take {k : Fin 32 → Nat} {t : Fin 32} (h : k t = 11) :
    (fun j => if j = next t then some ((xv x (next t) + xv x t).setWidth 64) else slotAt x k j) =
      slotAt x (bump k t) := by
  have h2 : k t ≠ 4 := by omega
  funext s
  simp only [slotAt, lt_bump h2]
  by_cases hs : s = next t
  · subst hs; simp [owner_next, bump, h, cell, xv_eq]
  · have : owner s ≠ t := fun e => hs (by rw [← e, next_owner])
    simp [hs, bump, this]

theorem slotAt_ready {k : Fin 32 → Nat} {t : Fin 32} (h : k t = 9) (hg : Together [5] k) :
    slotAt x k (next t) = some ((x (next t)).toBitVec.setWidth 64) := by
  have := hg 5 (by simp) t (next t) (by omega)
  simp only [slotAt, owner_next, h]
  rw [ite_eq_right (by decide), ite_eq_left (by omega)]
  rfl

def outline : Outline {} prog (start prog x) where
  len _ := 13
  tr := tr x
  colls := [5]
  MemInv k m := m = mem x (slotAt x k)
  threads₀ := rfl
  mem₀ := rfl
  ub₀ := rfl
  running := fun _ k hk => (by decide : ∀ k, k ≤ 13 → (row k).running = decide (k < 13)) k hk
  coll_lt := by decide
  cls := fun _ k hk => (by decide : ∀ k, k < 13 →
    (classAt prog (row k).dyn.label (row k).pc = .subgroup ↔ k ∈ [5])) k hk
  lane := by
    intro k m t rv _ hg hm hlt hc
    subst hm
    generalize hk : k t = j at hlt hc
    have hmem : k t ≠ 4 → k t ≠ 11 → mem x (slotAt x k) = mem x (slotAt x (bump k t)) :=
      fun h1 h2 => by rw [slotAt_bump x h1 h2]
    match j, hlt, hc with
    | 0, _, _ | 1, _, _ | 3, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 10, _, _ | 12, _, _ =>
      exact ⟨_, _, _, rfl, rfl, hmem (by omega) (by omega)⟩
    | 2, _, _ =>
      exact ⟨_, _, _, laneExec_load rfl rfl rfl (read_x x t), rfl, hmem (by omega) (by omega)⟩
    | 4, _, _ =>
      exact ⟨_, _, _, laneExec_store rfl rfl rfl rfl rfl (write_slot x t _
        (by simp only [lane32_toNat, Nat.zero_add]) (slotAt_fill x hk hg)), rfl, rfl⟩
    | 9, _, _ =>
      refine ⟨_, _, _, laneExec_load rfl rfl rfl (read_ofFn (i := next t) (f := slotAt x k) rfl
        (by simp only [nx_toNat, ElemTy.bytes, Nat.zero_add]) (slotAt_ready x hk hg)
        (ElemTy.trunc_u32 _)), rfl,
        hmem (by omega) (by omega)⟩
    | 11, _, _ =>
      exact ⟨_, _, _, laneExec_store rfl rfl rfl rfl rfl (write_slot x (next t) _
        (by simp only [nx_toNat, Nat.zero_add]) (slotAt_take x hk)), rfl, rfl⟩
    | 5, _, h => exact absurd (by simp) h
    | j + 13, h, _ => omega
  group := by
    intro c hc t b i hs core hth hub
    simp only [List.mem_singleton] at hc
    subst hc
    cases hs
    rw [groupStep_barrier]
    refine ⟨?_, hub, rfl⟩
    funext u
    simp only [hth]
    rfl
  mem_group := by
    intro c hc m hm
    simp only [List.mem_singleton] at hc
    subst hc; exact hm
  same := fun _ _ _ _ => ⟨rfl, rfl⟩
  before := by
    intro c hc t u j hj
    simp only [List.mem_singleton] at hc
    subst hc
    exact (by decide : ∀ j, j < 5 → (if (row j).dyn = (row 5).dyn then (row j).pc != (row 5).pc
      else mayReach (row j).dyn (row j).pc (row j).stack (row 5).dyn) = true) j hj

/-- No execution under any policy has undefined behaviour; in particular no lane reads a slot that
its previous owner has not written. -/
theorem handoff_safe (p : SimtStepPolicy) : Safe p {} prog (start prog x) := (outline x).safe p

/-- When all lanes have returned, slot `s` holds the contributions of its round-0 and round-1
owners. -/
theorem handoff_final {p : SimtStepPolicy} {tr : List Emit} {s : State 32}
    (he : Exec p {} prog (start prog x) tr s) (hd : s.core.done) :
    s.core.mem = mem x fun s => cell (x s + x (owner s)) := by
  have := ((outline x).final he hd).1
  rw [show (outline x).MemInv (outline x).len s.core.mem =
    (s.core.mem = mem x (slotAt x fun _ => 13)) from rfl] at this
  rw [this]; rfl

/-- `SSO` executions do not get stuck and do not run forever, so completed ones exist. -/
theorem handoff_total : (∃ tr s, Exec SSO {} prog (start prog x) tr s ∧ s.core.done) ∧
    Acc (fun s' s => ∃ c ev, step SSO {} prog s c = some (s', ev)) (start prog x) :=
  ⟨(outline x).exists_done, (outline x).terminates⟩

end

/-- The kernel without its barrier. -/
def noBarrier : Prog := ⟨[{ label := 200, term := .return_, body := fill ++ takeOver }]⟩

/-- Without the barrier lane 0 can reach slot 1 before lane 1 has filled it. -/
theorem noBarrier_unsafe : ¬ Safe SSO {} noBarrier (start noBarrier fun _ => 7) := by
  obtain ⟨tr, s, he, hs⟩ := exec_of_schedule (P := fun s => s.core.ub == some .uninitializedRead)
    (pol := SSO) (env := {}) (prog := noBarrier) (s := start noBarrier fun _ => 7)
    (List.replicate 9 (.lane 0 0)) (by decide +kernel)
  intro h
  rw [h tr s he] at hs
  cases hs

#leanspv_verify_axioms prog_valid
#leanspv_verify_axioms handoff_safe
#leanspv_verify_axioms handoff_final
#leanspv_verify_axioms handoff_total
#leanspv_verify_axioms noBarrier_unsafe

end LeanSpv.Examples.RoundHandoff
