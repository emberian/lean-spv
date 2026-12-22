import LeanSpv.Simt.Explore
import LeanSpv.Cfg.StructuredCfg

/-!
# Litmus tests separating the models (`LeanSpv.Simt.Litmus`)

The documenting tests of Table 1 in Chen et al. (PLDI 2026). Claims about all executions are proved
by exhaustive exploration, claims about some execution by an explicit schedule. Together with the
inclusions of `Simt.Hierarchy` they show the hierarchy is strict:
`CM ⊂ SM ⊂ SCF ⊂ SSO` (`hierarchy_strict`).
-/

namespace LeanSpv.Simt.Litmus

open LeanSpv.Core LeanSpv.Cfg

def u32 (k : Nat) : Value := .scalar (.u32 (BitVec.ofNat 32 k))
def u32Cell (k : Nat) : Option (BitVec 64) := some (BitVec.ofNat 64 k)

/-- `g`, a storage buffer of `u32`. -/
def g : Ptr := ⟨.storageBuffer, 0, 0, .u32⟩
def gMem (xs : List Nat) : Mem := [⟨.storageBuffer, 0, .u32, xs.map u32Cell⟩]

/-- Preloaded registers: `1` = lane index, `2` = 0, `3` = 1, `4` = `g`, `5` = (lane = 0). -/
def regs {n : Nat} (t : Fin n) : List (Id × Value) :=
  [(1, u32 t.val), (2, u32 0), (3, u32 1), (4, .scalar (.ptr g)), (5, .scalar (.bool (t.val == 0)))]

def start {n : Nat} (prog : Prog) (mem : List Nat) : State n :=
  init prog (fun _ => true) regs (gMem mem)

def atomic : Access := { atomic := true }
def env : Env := {}

def cells {n : Nat} (s : State n) : List (List (Option (BitVec 64))) := s.core.mem.map (·.cells)

/-- The final memory of `s` is `xs`. -/
def memIs {n : Nat} (s : State n) (xs : List Nat) : Bool := s.core.mem == gMem xs

def isDone {n : Nat} (s : State n) : Bool := (List.finRange n).all fun t => !(s.core.threads t).running

def reg {n : Nat} (s : State n) (t : Fin n) (r : Id) : Option Value :=
  (s.core.threads t).regs.lookup r

theorem isDone_iff {n : Nat} (s : State n) : isDone s = true ↔ s.core.done := by
  simp [isDone, Core.done, List.mem_finRange]

/-! ## Fig. 1: converged, diverged and merged collectives -/

/-- `a = subgroupAdd(1); if (tid == 0) b = subgroupAdd(1); else b' = subgroupAdd(1);
c = subgroupAdd(1);` -/
def fig1 : Prog := ⟨[
  { label := 10, merge := .selectionMerge 13, term := .branchCond 5 11 12,
    body := [.group 20 (.arith .iAdd .reduce) [3]] },
  { label := 11, term := .branch 13, body := [.group 21 (.arith .iAdd .reduce) [3]] },
  { label := 12, term := .branch 13, body := [.group 22 (.arith .iAdd .reduce) [3]] },
  { label := 13, term := .return_, body := [.group 24 (.arith .iAdd .reduce) [3]],
    phis := [⟨23, [(21, 11), (22, 12)]⟩] }]⟩

/-- Fig. 1 with the two identical arms flattened into straight-line code. -/
def fig1Flat : Prog := ⟨[
  { label := 10, term := .return_,
    body := [.group 20 (.arith .iAdd .reduce) [3], .group 23 (.arith .iAdd .reduce) [3],
      .group 24 (.arith .iAdd .reduce) [3]] }]⟩

theorem fig1_valid : StructurallyValid fig1 := checkStructuredCfg_sound _ (by decide +kernel)

/-- Both lanes see `a = 2`, `b = 1`, `c = 2`. -/
def fig1Outcome (b : Nat) (s : State 2) : Bool := s.core.ub.isNone && (!isDone s ||
  (List.finRange 2).all fun t =>
    reg s t 20 == some (u32 2) && reg s t 23 == some (u32 b) && reg s t 24 == some (u32 2))

/-- Every `SSO` execution (hence every execution of all four models) of Fig. 1 counts one lane in
each arm and both lanes before and after. -/
theorem fig1_all {tr : List Emit} {s : State 2} (h : Exec SSO env fig1 (start fig1 []) tr s) :
    fig1Outcome 1 s = true :=
  explored_all (fuel := 400) rfl (by decide +kernel) h

/-- After flattening, the collective that replaced the two arms counts both lanes: the compiler may
not merge the arms although they contain the same instruction. -/
theorem fig1Flat_all {tr : List Emit} {s : State 2}
    (h : Exec SSO env fig1Flat (start fig1Flat []) tr s) : fig1Outcome 2 s = true :=
  explored_all (fuel := 400) rfl (by decide +kernel) h

/-! ## Fig. 2: is memory synchronous? -/

/-- `atomicStore(&g[tid], 0); atomicStore(&g[1 - tid], 1);` -/
def fig2 : Prog := ⟨[
  { label := 10, term := .return_,
    body := [.accessChain 20 4 1, .bin 21 .bitwiseXor 1 3, .accessChain 22 4 21,
      .store 20 2 atomic, .store 22 3 atomic] }]⟩

/-- `SM`, and hence `CM`, forces `g[0] = 1 ∧ g[1] = 1`. -/
theorem fig2_sm {tr : List Emit} {s : State 2} (h : Exec SM env fig2 (start fig2 [0, 0]) tr s) :
    (!isDone s || memIs s [1, 1]) = true :=
  explored_all (fuel := 400) (P := fun s => !isDone s || memIs s [1, 1]) rfl (by decide +kernel) h

theorem fig2_cm {tr : List Emit} {s : State 2} (h : Exec CM env fig2 (start fig2 [0, 0]) tr s)
    (hd : s.core.done) : s.core.mem = gMem [1, 1] := by
  obtain ⟨s', he, hc⟩ := exec_mono (q := SM) rfl h
  have := fig2_sm he
  rw [← hc] at hd ⊢
  simpa [(isDone_iff s').mpr hd, memIs] using this

/-- `SCF` admits lane 1 running to completion first: `g[0] = 0 ∧ g[1] = 1`. -/
theorem fig2_scf_relaxed : ∃ tr s, Exec SCF env fig2 (start (n := 2) fig2 [0, 0]) tr s ∧
    (isDone s && memIs s [0, 1]) = true :=
  exec_of_schedule (P := fun s => isDone s && memIs s [0, 1])
    ([.collective 0 [(0, 0), (1, 0)]] ++ List.replicate 5 (.lane 1 0) ++
      List.replicate 5 (.lane 0 0) ++ [.collective 0 [(0, 0), (1, 0)]])
    (by decide +kernel)

/-! ## Fig. 9: does control flow synchronize? -/

/-- `atomicStore(&g[tid], 0); if (tid == 0) { [subgroupAdd(1);] atomicStore(&g[1], 1); }
else { [subgroupAdd(1);] atomicStore(&g[0], 1); }`, with the subgroup operations iff `sg`. -/
def fig9 (sg : Bool) : Prog :=
  let op (r : Id) : List Instr := if sg then [.group r (.arith .iAdd .reduce) [3]] else []
  ⟨[{ label := 10, merge := .selectionMerge 13, term := .branchCond 5 11 12,
      body := [.accessChain 20 4 1, .bin 21 .bitwiseXor 1 3, .accessChain 22 4 21,
        .store 20 2 atomic] },
    { label := 11, term := .branch 13, body := op 23 ++ [.store 22 3 atomic] },
    { label := 12, term := .branch 13, body := op 24 ++ [.store 22 3 atomic] },
    { label := 13, term := .return_ }]⟩

theorem fig9_valid (sg : Bool) : StructurallyValid (fig9 sg) :=
  checkStructuredCfg_sound _ (by cases sg <;> decide +kernel)

/-- Under `SCF` both lanes finish the first store before either leaves the entry block. -/
theorem fig9_scf {tr : List Emit} {s : State 2}
    (h : Exec SCF env (fig9 false) (start (fig9 false) [0, 0]) tr s) :
    (!isDone s || memIs s [1, 1]) = true :=
  explored_all (fuel := 600) (P := fun s => !isDone s || memIs s [1, 1]) rfl (by decide +kernel) h

/-- Without subgroup operations `SSO` lets lane 1 finish before lane 0 starts. -/
theorem fig9_sso_relaxed :
    ∃ tr s, Exec SSO env (fig9 false) (start (n := 2) (fig9 false) [0, 0]) tr s ∧
      (isDone s && memIs s [0, 1]) = true :=
  exec_of_schedule (P := fun s => isDone s && memIs s [0, 1])
    (List.replicate 11 (.lane 1 0) ++ List.replicate 11 (.lane 0 0)) (by decide +kernel)

/-- With them, each one-lane collective must first learn that the other lane branched away, which
orders the first stores before the second ones even under `SSO`. -/
theorem fig9_sso_sg {tr : List Emit} {s : State 2}
    (h : Exec SSO env (fig9 true) (start (fig9 true) [0, 0]) tr s) :
    (!isDone s || memIs s [1, 1]) = true :=
  explored_all (fuel := 600) (P := fun s => !isDone s || memIs s [1, 1]) rfl (by decide +kernel) h

/-! ## Collective loads (cf. Fig. 3)

Fig. 3 lets lanes of *other* subgroups write between two loads of one subgroup. Within one subgroup
a diverged lane plays that role: lanes 1 and 2 load `g[0]` while lane 0 stores to it. -/

def collLoad : Prog := ⟨[
  { label := 10, merge := .selectionMerge 13, term := .branchCond 5 11 12 },
  { label := 11, term := .branch 13, body := [.store 4 3 atomic] },
  { label := 12, term := .branch 13, body := [.load 20 4 atomic] },
  { label := 13, term := .return_ }]⟩

/-- Lanes 1 and 2 loaded the same value. -/
def sameLoad (s : State 3) : Bool := reg s 1 20 == reg s 2 20

theorem collLoad_cm {tr : List Emit} {s : State 3}
    (h : Exec CM env collLoad (start collLoad [0]) tr s) : (!isDone s || sameLoad s) = true :=
  explored_all (fuel := 600) (P := fun s => !isDone s || sameLoad s) rfl (by decide +kernel) h

theorem collLoad_sm_relaxed : ∃ tr s, Exec SM env collLoad (start (n := 3) collLoad [0]) tr s ∧
    (isDone s && !sameLoad s) = true :=
  exec_of_schedule (P := fun s => isDone s && !sameLoad s)
    (let all := [(0, 0), (1, 0), (2, 0)]
     let els := [(1, 0), (2, 0)]
     [.collective 0 all, .collective 0 all, .collective 0 [(0, 0)], .collective 1 els,
      .arrive 0, .arrive 1, .lane 1 0, .lane 0 0, .lane 2 0,
      .collective 0 [(0, 0)], .collective 1 els, .collective 0 all, .collective 0 all])
    (by decide +kernel)

/-! ## Strictness -/

/-- `p` admits an execution that `q` does not. -/
def NotSub (p q : SimtStepPolicy) : Prop :=
  ∃ (n : Nat) (env : Env) (prog : Prog) (s : State n) (tr : List Emit) (c : Core n),
    Admits p env prog s tr c ∧ ¬ Admits q env prog s tr c

theorem notSub_of {n : Nat} {p q : SimtStepPolicy} {prog : Prog} {s₀ : State n}
    (P : Core n → Bool) (hp : ∃ tr s, Exec p env prog s₀ tr s ∧ P s.core = true)
    (hq : ∀ tr s, Exec q env prog s₀ tr s → P s.core = false) : NotSub p q := by
  obtain ⟨tr, s, he, hs⟩ := hp
  refine ⟨n, env, prog, s₀, tr, s.core, ⟨s, he, rfl⟩, ?_⟩
  rintro ⟨s', he', hc⟩
  have := hq tr s' he'
  rw [hc, hs] at this
  cases this

/-- The four direct models are strictly ordered. -/
theorem hierarchy_strict : NotSub SM CM ∧ NotSub SCF SM ∧ NotSub SSO SCF := by
  refine ⟨notSub_of (fun c => isDone ⟨c, []⟩ && !sameLoad ⟨c, []⟩) collLoad_sm_relaxed ?_,
    notSub_of (fun c => isDone ⟨c, []⟩ && memIs ⟨c, []⟩ [0, 1]) fig2_scf_relaxed ?_,
    notSub_of (fun c => isDone ⟨c, []⟩ && memIs ⟨c, []⟩ [0, 1]) fig9_sso_relaxed ?_⟩
  · intro tr s h
    have := collLoad_cm h
    simp only [isDone, sameLoad, reg] at this ⊢
    revert this
    cases (List.finRange 3).all fun t => !(s.core.threads t).running <;> simp
  · intro tr s h
    have := fig2_sm h
    simp only [isDone, memIs] at this ⊢
    cases hx : (List.finRange 2).all fun t => !(s.core.threads t).running
    · rfl
    · simp only [hx, Bool.not_true, Bool.false_or, beq_iff_eq] at this
      rw [this]; decide +kernel
  · intro tr s h
    have := fig9_scf h
    simp only [isDone, memIs] at this ⊢
    cases hx : (List.finRange 2).all fun t => !(s.core.threads t).running
    · rfl
    · simp only [hx, Bool.not_true, Bool.false_or, beq_iff_eq] at this
      rw [this]; decide +kernel

/-! ## Undefined behaviour is reached, not defaulted -/

/-- `if (tid == 0) x = subgroupShuffle(1, 1);  x + 1` : lane 1 is inactive at the shuffle. -/
def shuffleBug : Prog := ⟨[
  { label := 10, merge := .selectionMerge 13, term := .branchCond 5 11 13 },
  { label := 11, term := .branch 13,
    body := [.group 20 .shuffle [3, 3], .bin 21 .iAdd 20 3] },
  { label := 13, term := .return_ }]⟩

theorem shuffleBug_unsafe (p : SimtStepPolicy) (hp : p ∈ [CM, SM, SCF, SSO]) :
    ¬ Safe p env shuffleBug (start (n := 2) shuffleBug []) := by
  have hcm : ∃ tr s, Exec CM env shuffleBug (start (n := 2) shuffleBug []) tr s ∧
      (s.core.ub == some .taintedPoison) = true :=
    exec_of_schedule (P := fun s => s.core.ub == some .taintedPoison)
      [.collective 0 [(0, 0), (1, 0)], .collective 0 [(0, 0), (1, 0)], .collective 0 [(0, 0)],
        .group 0, .lane 0 0] (by decide +kernel)
  obtain ⟨tr, s, he, hs⟩ := hcm
  have hw : CM.weakensTo p = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  intro hsafe
  obtain ⟨s', he', hc⟩ := exec_mono hw he
  have := hsafe tr s' he'
  rw [hc, beq_iff_eq.mp hs] at this
  cases this

#leanspv_verify_axioms fig1_all
#leanspv_verify_axioms fig1Flat_all
#leanspv_verify_axioms fig2_cm
#leanspv_verify_axioms fig2_scf_relaxed
#leanspv_verify_axioms fig9_scf
#leanspv_verify_axioms fig9_sso_relaxed
#leanspv_verify_axioms fig9_sso_sg
#leanspv_verify_axioms collLoad_cm
#leanspv_verify_axioms collLoad_sm_relaxed
#leanspv_verify_axioms hierarchy_strict
#leanspv_verify_axioms shuffleBug_unsafe

end LeanSpv.Simt.Litmus
