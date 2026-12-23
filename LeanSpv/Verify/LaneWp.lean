import LeanSpv.Verify.Segments
import LeanSpv.Verify.Inhabited
import LeanSpv.Simt.Straight

/-!
# A logic for one lane (`LeanSpv.Verify.LaneWp`)

`Wp prog M dec K P th`: whatever its loads return, a lane that is at `th` stops after `K` more steps, has met no other lane, and
its events satisfy `P`. There is a rule for a step (`Wp.step`), for a block (`Wp.label`, `Wp.instr`, `Wp.term`) and for forgetting
registers (`Wp.forget`), which loops need. Unoptimized shaders keep their values in `Function` variables; `varMem` describes
the lane's memory as a list of such variables.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan

/-! ## Variables of 32-bit words -/

/-- Storage class and contents. -/
abbrev Var := StorageClass × List (Option (BitVec 32))

/-- A cell as `Buffer.ofWords` takes it. -/
def cellOf (v : BitVec 32) : BitVec 64 := v.setWidth 64

def varBuf (i : Nat) (x : Var) : Buffer := .ofWords x.1 i .u32 (x.2.map (·.map cellOf))

/-- The memory of a lane with the variables `vs`, numbered from `n`. -/
def varMem (n : Nat) : List Var → Mem
  | [] => []
  | x :: vs => varBuf n x :: varMem (n + 1) vs

theorem varMem_length (n : Nat) (vs : List Var) : (varMem n vs).length = vs.length := by
  induction vs generalizing n with
  | nil => rfl
  | cons x vs ih => simp [varMem, ih]

theorem varMem_append (n : Nat) (vs ws : List Var) : varMem n (vs ++ ws) = varMem n vs ++ varMem (n + vs.length) ws := by
  induction vs generalizing n with
  | nil => rfl
  | cons x vs ih => simp only [List.cons_append, varMem, ih, List.length_cons]; rw [show n + 1 + vs.length = n + (vs.length + 1) by omega]

/-- Pointer to word `j` of variable `i`. -/
def varPtr (sc : StorageClass) (i j : Nat) : Ptr := ⟨sc, i, 4 * j, .u32⟩

theorem varMem_find {sc : StorageClass} {o : Nat} : ∀ {vs : List Var} {n i : Nat} {x : Var}, vs[i]? = some x → x.1 = sc →
    (varMem n vs).find? (Mem.isAt ⟨sc, n + i, o, .u32⟩) = some (varBuf (n + i) x)
  | [], _, _, _, h, _ => by simp at h
  | y :: vs, n, 0, x, h, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [varMem, Mem.isAt, varBuf, Buffer.ofWords, hs]
  | y :: vs, n, i + 1, x, h, hs => by
    rw [List.getElem?_cons_succ] at h
    have := varMem_find (sc := sc) (o := o) (n := n + 1) h hs
    rw [show n + 1 + i = n + (i + 1) by omega] at this
    rw [varMem, List.find?_cons_of_neg (by simp [Mem.isAt, varBuf, Buffer.ofWords])]
    exact this

theorem varMem_at {sc : StorageClass} {vs : List Var} {i j : Nat} {cs : List (Option (BitVec 32))} (h : vs[i]? = some (sc, cs))
    (hsc : sc = .function ∨ sc = .private_) : (varMem 0 vs).at? (varPtr sc i j) = some (varBuf i (sc, cs)) := by
  have := varMem_find (sc := sc) (o := 4 * j) (n := 0) h rfl
  rw [Nat.zero_add] at this
  unfold Mem.at?
  rw [ite_eq_right (by rcases hsc with rfl | rfl <;> simp [varPtr, Ptr.isNull])]
  exact this

theorem read_var {sc : StorageClass} {vs : List Var} {i j : Nat} {cs : List (Option (BitVec 32))} {v : BitVec 32}
    (h : vs[i]? = some (sc, cs)) (hsc : sc = .function ∨ sc = .private_) (hv : cs[j]? = some (some v)) :
    (varMem 0 vs).read (varPtr sc i j) = .ok (cellOf v) := by
  rw [Mem.read_ofWords (p := varPtr sc i j) (i := j) (v := cellOf v) (varMem_at h hsc) rfl (by simp [hv])]
  exact congrArg Res.ok (ElemTy.trunc_u32 v)

theorem varMem_set {sc : StorageClass} {j : Nat} {cs : List (Option (BitVec 32))} {v : BitVec 32} : ∀ {vs : List Var} {n i : Nat},
    vs[i]? = some (sc, cs) → j < cs.length →
    Mem.set (varMem n vs) ⟨sc, n + i, 4 * j, .u32⟩ (cellOf v) = varMem n (vs.set i (sc, cs.set j (some v)))
  | [], _, _, h, _ => by simp at h
  | y :: vs, n, 0, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have hrest : ∀ (ws : List Var) (m : Nat), n < m → Mem.set (varMem m ws) ⟨sc, n + 0, 4 * j, .u32⟩ (cellOf v) = varMem m ws := by
      intro ws
      induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih =>
        intro m hm
        have := ih (m + 1) (by omega)
        simp only [Mem.set] at this ⊢
        rw [varMem, List.map_cons, this, ite_eq_right (by simp [Mem.isAt, varBuf, Buffer.ofWords]; intro; omega)]
    have := hrest vs (n + 1) (by omega)
    simp only [Mem.set] at this ⊢
    rw [varMem, List.map_cons, this, List.set_cons_zero, varMem, ite_eq_left (by simp [Mem.isAt, varBuf, Buffer.ofWords])]
    congr 1
    rw [varBuf, varBuf, List.map_set]
    exact Buffer.store_ofWords (by simpa using hj) _
  | y :: vs, n, i + 1, h, hj => by
    rw [List.getElem?_cons_succ] at h
    have := varMem_set (v := v) (n := n + 1) h hj
    rw [show n + 1 + i = n + (i + 1) by omega] at this
    simp only [Mem.set] at this ⊢
    rw [varMem, List.map_cons, this, List.set_cons_succ, varMem, ite_eq_right (by simp [Mem.isAt, varBuf, Buffer.ofWords])]

theorem write_var {sc : StorageClass} {vs : List Var} {i j : Nat} {cs : List (Option (BitVec 32))} {v : BitVec 32}
    (h : vs[i]? = some (sc, cs)) (hsc : sc = .function ∨ sc = .private_) (hj : j < cs.length) :
    (varMem 0 vs).write (varPtr sc i j) (cellOf v) = .ok (varMem 0 (vs.set i (sc, cs.set j (some v)))) := by
  rw [Mem.write_ofWords (p := varPtr sc i j) (i := j) (cellOf v) (varMem_at h hsc) rfl (by simpa using hj)]
  have := varMem_set (v := v) (n := 0) h hj
  rw [Nat.zero_add] at this
  exact congrArg Res.ok this

/-! ## The logic -/

variable {prog : Prog} {M : Mem} {dec : Results}

def Wp (prog : Prog) (M : Mem) (dec : Results) (K : Nat) (P : List LaneEvent → Prop) (th : Thread) : Prop :=
  ∀ o, ∃ es, laneRows prog M dec o K th = some (false, es, []) ∧ P es

theorem Wp.halt {P : List LaneEvent → Prop} {th : Thread} (h : th.running = false) (hP : P []) : Wp prog M dec 0 P th :=
  fun o => ⟨[], by simp [laneRows, laneTrail, h], hP⟩

theorem Wp.step {K : Nat} {P : List LaneEvent → Prop} {th : Thread} (hm : ¬ Meeting prog (here th))
    (h : ∀ rv, ∃ th' es, laneF prog M dec rv th = some (th', es) ∧ Wp prog M dec K (fun es' => P (es ++ es')) th') :
    Wp prog M dec (K + 1) P th := by
  intro o
  obtain ⟨th', es, h1, h2⟩ := h (o 0)
  obtain ⟨es', h3, h4⟩ := h2 fun i => o (1 + i)
  have h5 : laneTrail prog M dec o 1 th = some (th', es, []) := by simp only [laneTrail, h1, List.nil_append, ite_eq_right hm]
  simp only [laneRows, Option.map_eq_some_iff, Prod.mk.injEq] at h3
  obtain ⟨⟨t, es₁, l⟩, h6, h7, rfl, h8⟩ := h3
  refine ⟨es ++ es₁, ?_, h4⟩
  have := laneTrail_add h5 h6
  rw [Nat.add_comm 1 K] at this
  simp only [List.reverse_eq_nil_iff] at h8
  simp only at h7
  simp only [laneRows, this, Option.map_some, h7, h8, later, List.map_nil, List.nil_append, List.reverse_nil]

/-- More registers do no harm. -/
theorem Wp.forget {K : Nat} {P : List LaneEvent → Prop} {th : Thread} {r : List (Id × Value)} (he : Ext r th.regs)
    (h : Wp prog M dec K P (withRegs th r)) : Wp prog M dec K P th := by
  intro o
  obtain ⟨es, h1, h2⟩ := h o
  simp only [laneRows, Option.map_eq_some_iff, Prod.mk.injEq] at h1
  obtain ⟨⟨t, es₁, l⟩, h3, h4, rfl, h5⟩ := h1
  obtain ⟨u, h6, h7, -⟩ := laneTrail_ext (th := withRegs th r) he h3
  refine ⟨es₁, ?_, h2⟩
  have h8 : laneTrail prog M dec o K th = some (u, es₁, l) := h6
  have h9 : u.running = false := by rw [h7]; exact h4
  simp only [laneRows, h8, Option.map_some, h9, h5]

theorem Wp.mono {K : Nat} {P Q : List LaneEvent → Prop} {th : Thread} (h : Wp prog M dec K P th) (hPQ : ∀ es, P es → Q es) : Wp prog M dec K Q th :=
  fun o => let ⟨es, h1, h2⟩ := h o; ⟨es, h1, hPQ es h2⟩

/-- A run that has been evaluated, and what follows. -/
theorem Wp.eval {K k : Nat} {P : List LaneEvent → Prop} {th c : Thread} {es : List LaneEvent} (h : ∀ o, Reaches prog M dec o k th es [] c)
    (h' : Wp prog M dec K (fun es' => P (es ++ es')) c) : Wp prog M dec (k + K) P th := by
  intro o
  obtain ⟨u, h1, h2, h3⟩ := h o
  have h'' : Wp prog M dec K (fun es' => P (es ++ es')) u := by
    refine Wp.forget h3 ?_
    have : withRegs u c.regs = c := by rw [h2]; rfl
    rw [this]; exact h'
  obtain ⟨es', h4, h5⟩ := h'' fun i => o (k + i)
  simp only [laneRows, Option.map_eq_some_iff, Prod.mk.injEq] at h4
  obtain ⟨⟨t, es₁, l⟩, h6, h7, rfl, h8⟩ := h4
  refine ⟨_, ?_, h5⟩
  simp only [List.reverse_eq_nil_iff] at h8
  simp only at h7
  simp only [laneRows, laneTrail_add h1 h6, Option.map_some, h7, h8, later, List.map_nil, List.nil_append, List.reverse_nil]

/-! ### Blocks -/

theorem site_label {l : Id} {b : Block Instr} (hb : prog.block? l = some b) : siteAt prog l 0 = some (.label b) := by simp [siteAt, hb]

theorem site_instr {l : Id} {b : Block Instr} (hb : prog.block? l = some b) {k : Nat} {i : Instr} (hi : b.body[k]? = some i) :
    siteAt prog l (k + 1) = some (.instr b i) := by simp [siteAt, hb, hi]

theorem site_term {l : Id} {b : Block Instr} (hb : prog.block? l = some b) : siteAt prog l (b.body.length + 1) = some (.term b) := by
  simp [siteAt, hb]

variable {K : Nat} {P : List LaneEvent → Prop} {th : Thread} {b : Block Instr}

theorem Wp.label (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = 0) {vs : List (Id × Value)}
    (hv : th.phis b.phis = .ok vs) (h : Wp prog M dec K P { th with regs := vs ++ th.regs, pc := 1 }) : Wp prog M dec (K + 1) P th := by
  have hs : siteAt prog th.dyn.label th.pc = some (.label b) := by rw [hpc]; exact site_label hb
  refine .step (by simp only [Meeting, here, classAt, hs]; simp) fun rv => ⟨_, [], ?_, h⟩
  unfold laneF laneExec
  rw [hr, hs]
  simp only [hv, Res.ok_bind, hpc]
  rfl

/-- One instruction that is not a collective or a barrier. -/
theorem Wp.instr (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) {k : Nat} (hpc : th.pc = k + 1) {i : Instr}
    (hi : b.body[k]? = some i) (hc : i.cls ≠ .subgroup)
    (h : ∀ rv, ∃ th' m es, execInstr .free rv th M i = .ok (th', m, es) ∧
      Wp prog M dec K (fun es' => P (es.map laneEvent ++ es')) { th' with po := th'.po + es.length }) : Wp prog M dec (K + 1) P th := by
  have hs : siteAt prog th.dyn.label th.pc = some (.instr b i) := by rw [hpc]; exact site_instr hb hi
  refine .step (by simp only [Meeting, here, classAt, hs]; exact hc) fun rv => ?_
  obtain ⟨th', m, es, h1, h2⟩ := h rv
  refine ⟨_, _, ?_, h2⟩
  unfold laneF laneExec
  rw [hr, hs]
  cases i <;> first | exact absurd rfl hc | simp only [h1]

theorem Wp.term (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = b.body.length + 1) {th' : Thread}
    (ht : execTerm th b = .ok th') (h : Wp prog M dec K P th') : Wp prog M dec (K + 1) P th := by
  have hs : siteAt prog th.dyn.label th.pc = some (.term b) := by rw [hpc]; exact site_term hb
  refine .step (by simp only [Meeting, here, classAt, hs]; simp) fun rv => ⟨th', [], ?_, h⟩
  unfold laneF laneExec
  rw [hr, hs]
  simp only [ht, Res.ok_bind]
  rfl

theorem goto_label (th : Thread) (b : Block Instr) (l : Id) : (th.goto b l).dyn.label = l := branchTo_label ..

/-! ### Instructions -/

/-- An access without attributes, as descriptors and variables have it. -/
abbrev bare : Access := {}

section
variable {vs : List Var} {k : Nat}

/-- An instruction without accesses. -/
theorem wp_pure (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {i : Instr}
    (hi : b.body[k]? = some i) (hc : i.cls ≠ .subgroup) {th' : Thread} (he : ∀ rv, execInstr .free rv th M i = .ok (th', M, []))
    (h : Wp prog M dec K P th') : Wp prog M dec (K + 1) P th :=
  .instr hr hb hpc hi hc fun rv => ⟨th', M, [], he rv, h⟩

theorem ofCell_u32 (v : BitVec 32) : Scalar.ofCell .u32 (cellOf v) = .u32 v := by
  show Scalar.u32 ((v.setWidth 64).setWidth 32) = _
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := v.isLt; omega

/-- Load of word `j` of a variable. -/
theorem wp_get (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {x p : Id}
    (hi : b.body[k]? = some (.load x p bare)) (hm : th.priv = varMem 0 vs) {sc : StorageClass} {i : Nat} (j : Nat) {cs : List (Option (BitVec 32))}
    {v : BitVec 32} (hp : th.getS p = .ok (.ptr (varPtr sc i j))) (hsc : sc = .function ∨ sc = .private_) (hv : vs[i]? = some (sc, cs))
    (hj : cs[j]? = some (some v)) (h : Wp prog M dec K P (th.def_ x (.scalar (.u32 v)))) : Wp prog M dec (K + 1) P th := by
  refine wp_pure hr hb hpc hi (by simp [Instr.cls]) (fun rv => ?_) h
  have hpr : (varPtr sc i j).isPrivate = true := by rcases hsc with rfl | rfl <;> rfl
  simp only [execInstr, hp, Res.ok_bind, Scalar.asPtr, loadCell, hpr, ite_true, hm, read_var hv hsc hj, readEvent]
  rw [show (varPtr sc i j).ty = .u32 from rfl, ofCell_u32]

/-- Store to word `j` of a variable. -/
theorem wp_set (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {x p : Id}
    (hi : b.body[k]? = some (.store p x bare)) (hm : th.priv = varMem 0 vs) {sc : StorageClass} {i : Nat} (j : Nat) {cs : List (Option (BitVec 32))}
    {v : BitVec 32} (hp : th.getS p = .ok (.ptr (varPtr sc i j))) (hsc : sc = .function ∨ sc = .private_) (hx : th.getS x = .ok (.u32 v))
    (hv : vs[i]? = some (sc, cs)) (hj : j < cs.length)
    (h : Wp prog M dec K P { th with priv := varMem 0 (vs.set i (sc, cs.set j (some v))), pc := th.pc + 1 }) : Wp prog M dec (K + 1) P th := by
  refine wp_pure hr hb hpc hi (by simp [Instr.cls]) (fun rv => ?_) h
  have hpr : (varPtr sc i j).isPrivate = true := by rcases hsc with rfl | rfl <;> rfl
  have hc : Scalar.toCell (varPtr sc i j).ty (.u32 v) = .ok (cellOf v) := rfl
  simp only [execInstr, hp, hx, Res.ok_bind, Scalar.asPtr, hc, storeCell, hpr, ite_true, hm, write_var hv hsc hj, writeEvent]

/-- Allocation of a variable of `n` words. -/
theorem wp_new (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {x : Id} {sc : StorageClass} {n : Nat}
    (hi : b.body[k]? = some (.variable x sc .u32 n)) (hm : th.priv = varMem 0 vs) (ht : th.retired = 0) (hsc : sc = .function ∨ sc = .private_)
    (h : Wp prog M dec K P ({ th with priv := varMem 0 (vs ++ [(sc, List.replicate n none)]) }.def_ x (.scalar (.ptr (varPtr sc vs.length 0))))) :
    Wp prog M dec (K + 1) P th := by
  refine wp_pure hr hb hpc hi (by simp [Instr.cls]) (fun rv => ?_) h
  simp only [execInstr, hsc, ite_true, hm, ht, varMem_length, Nat.add_zero, varMem_append, Nat.zero_add]
  simp only [varMem, varBuf, List.map_replicate, Option.map_none, varPtr, Nat.mul_zero]

/-- An access chain without indices. -/
theorem wp_offset (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {x p : Id} {o : Nat}
    (hi : b.body[k]? = some (.ptrChain x p o [])) {q : Ptr} (hp : th.getS p = .ok (.ptr q))
    (h : Wp prog M dec K P (th.def_ x (.scalar (.ptr { q with offset := q.offset + o })))) : Wp prog M dec (K + 1) P th :=
  wp_pure hr hb hpc hi (by simp [Instr.cls]) (fun rv => by simp only [execInstr, hp, Res.ok_bind, Scalar.asPtr, Thread.chain]; rfl) h

/-- An access chain to element `v` of a runtime array of words. -/
theorem wp_index (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {x p y : Id}
    (hi : b.body[k]? = some (.ptrChain x p 0 [⟨y, 4, none, false⟩])) {sc : StorageClass} {bi : Nat} (hp : th.getS p = .ok (.ptr ⟨sc, bi, 0, .u32⟩))
    {v : BitVec 32} (hy : th.getS y = .ok (.u32 v)) (h : Wp prog M dec K P (th.def_ x (.scalar (.ptr ⟨sc, bi, 4 * v.toNat, .u32⟩)))) :
    Wp prog M dec (K + 1) P th := by
  refine wp_pure hr hb hpc hi (by simp [Instr.cls]) (fun rv => ?_) h
  simp only [execInstr, hp, hy, Res.ok_bind, Scalar.asPtr, Thread.chain, Scalar.asElement_unsigned, Scalar.asIndex, Option.all_none, ite_true,
    Nat.add_zero, Nat.zero_add]
  rfl

/-- An operation on two registers. -/
theorem wp_bin (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {x p q : Id} {op : BinOp}
    (hi : b.body[k]? = some (.bin x op p q)) {u v w : Value} (hp : th.get p = .ok u) (hq : th.get q = .ok v) (hw : Value.bin op u v = .ok w)
    (h : Wp prog M dec K P (th.def_ x w)) : Wp prog M dec (K + 1) P th :=
  wp_pure hr hb hpc hi (by simp [Instr.cls]) (fun rv => by simp only [execInstr, hp, hq, hw, Res.ok_bind]) h

/-- The lane after a branch from `b`: what matters of its dynamic instance is the label. -/
theorem wp_goto (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = b.body.length + 1) {l : Id} (ht : b.term = .branch l)
    (h : ∀ d st, d.label = l → Wp prog M dec K P { th with dyn := d, stack := st, pc := 0, prev := b.label }) : Wp prog M dec (K + 1) P th :=
  .term hr hb hpc (by unfold execTerm; rw [ht]; rfl) (h (th.goto b l).dyn (th.goto b l).stack (goto_label th b l))

theorem wp_cond (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = b.body.length + 1) {x t f : Id} {v : Bool}
    (ht : b.term = .branchCond x t f) (hx : th.getS x = .ok (.bool v))
    (h : ∀ d st, d.label = (if v then t else f) → Wp prog M dec K P { th with dyn := d, stack := st, pc := 0, prev := b.label }) :
    Wp prog M dec (K + 1) P th :=
  .term hr hb hpc (by unfold execTerm; rw [ht]; simp only [hx, Res.ok_bind, Scalar.asBool]; rfl)
    (h (th.goto b (if v then t else f)).dyn (th.goto b (if v then t else f)).stack (goto_label th b _))

end

/-- A variable that two of the updates leave alone. -/
theorem get_set {vs : List Var} {i j : Nat} {x y : Var} (h : vs[i]? = some x) (hne : j ≠ i) : (vs.set j y)[i]? = some x := by
  rw [List.getElem?_set_ne hne]; exact h

theorem get_set_self {vs : List Var} {i : Nat} {x y : Var} (h : vs[i]? = some x) : (vs.set i y)[i]? = some y := by
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1]

theorem get_append {vs ws : List Var} {i : Nat} {x : Var} (h : vs[i]? = some x) : (vs ++ ws)[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

/-- The registers `r` keep their values if others are added, which an evaluation checks. -/
theorem regs_ext {r r' : List (Id × Value)} (h : r.map (fun p => r'.lookup p.1) = r.map (fun p => r.lookup p.1)) : Ext r r' := by
  intro y w hy
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ r, p.1 = y := by
    clear h
    induction r with
    | nil => cases hy
    | cons q l ih =>
      rw [List.lookup_cons] at hy
      split at hy
      · rename_i he; exact ⟨q, List.mem_cons_self .., (beq_iff_eq.mp he).symm⟩
      · obtain ⟨p, h1, h2⟩ := ih hy; exact ⟨p, List.mem_cons_of_mem _ h1, h2⟩
  rw [← hy]
  exact List.map_inj_left.mp h p hp

/-! ### Tactics

Each closes the side conditions of one rule by evaluation. `hb` is the hypothesis that names the block. -/

set_option hygiene false in
macro "wp_new" : tactic => `(tactic| refine wp_new rfl hb rfl rfl rfl rfl (by first | exact .inl rfl | exact .inr rfl) ?_)
set_option hygiene false in
macro "wp_get" j:(num)? : tactic => do
  let j := j.getD (Lean.quote 0)
  `(tactic| refine wp_get rfl hb rfl rfl rfl $j rfl (by first | exact .inl rfl | exact .inr rfl) rfl rfl ?_)
set_option hygiene false in
macro "wp_set" j:(num)? : tactic => do
  let j := j.getD (Lean.quote 0)
  `(tactic| refine wp_set rfl hb rfl rfl rfl $j rfl (by first | exact .inl rfl | exact .inr rfl) rfl rfl (by first | exact Nat.zero_lt_succ _ | exact Nat.le_of_ble_eq_true rfl) ?_)
set_option hygiene false in
/-- `wp_bin v` for a result `v`, and `wp_bin v by h` if the instruction is defined only under a condition. -/
macro "wp_bin" v:term:max : tactic => `(tactic| refine wp_bin (w := .scalar $v) rfl hb rfl rfl rfl rfl rfl ?_)
set_option hygiene false in
macro "wp_bin" v:term:max "by" h:term : tactic => `(tactic| refine wp_bin (w := .scalar $v) rfl hb rfl rfl rfl rfl $h ?_)
set_option hygiene false in
macro "wp_label" : tactic => `(tactic| refine .label (vs := []) rfl hb rfl rfl ?_)

#leanspv_verify_axioms Wp.step
#leanspv_verify_axioms Wp.eval
#leanspv_verify_axioms write_var

end LeanSpv.Verify
