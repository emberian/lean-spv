import LeanSpv.Sbpf.ProgramSound

/-!
# Every id is defined once (`LeanSpv.Sbpf.Ssa`)

The SIMT-Step semantics lets a register be assigned again; SPIR-V does not. `compileSbpf_ssa`: in a
compiled program no two instructions, and no instruction and preloaded name, define the same id.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)
open LeanSpv.Simt

/-- The register an instruction defines. -/
def resultOf : Instr → Option Id
  | .undef r | .variable r .. | .bin r .. | .un r .. | .select r .. | .uMulExtended r .. | .compositeConstruct r _
  | .compositeExtract r .. | .accessChain r .. | .ptrChain r .. | .arrayLength r .. | .bitFieldInsert r ..
  | .bitFieldExtract r .. | .load r .. | .atomicRmw r .. | .atomicCompareExchange r .. | .group r ..
  | .loadComposite r .. | .copyObject r _ | .bitcast r .. | .compositeInsert r .. | .vectorShuffle r ..
  | .vectorExtractDynamic r .. | .vectorInsertDynamic r .. | .wide r .. | .convertUToPtr r .. | .convertPtrToU r .. =>
    some r
  | .call r .. => r
  | .storeComposite .. | .copyMemory .. | .store .. | .controlBarrier .. | .memoryBarrier .. => none

def results (is : List Instr) : List Id := is.filterMap resultOf

theorem results_append (is js : List Instr) : results (is ++ js) = results is ++ results js :=
  List.filterMap_append

/-- All ids of a compiled program's blocks. -/
def progResults (g : Prog) : List Id := g.blocks.flatMap fun b => results b.body

/-- Different ids, all from `lo ≤ i < hi`. -/
structure Within (lo hi : Nat) (l : List Id) : Prop where
  nodup : l.Nodup
  range : ∀ r ∈ l, lo ≤ r.toNat ∧ r.toNat < hi

theorem Within.nil (a b : Nat) : Within a b [] := ⟨.nil, by simp⟩

/-- For lists of literals. -/
theorem Within.of_check {lo hi : Nat} {l : List Id}
    (h : (decide (l.map UInt32.toNat).Nodup && (l.map UInt32.toNat).all fun n => Nat.ble lo n && Nat.blt n hi) = true) :
    Within lo hi l := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, Nat.blt, Nat.ble_eq] at h
  exact ⟨List.Pairwise.imp (fun hne e => hne (congrArg _ e)) (List.pairwise_map.mp h.1),
    fun r hr => h.2 _ ⟨r, hr, rfl⟩⟩

theorem Within.mono {a b a' b' : Nat} {l : List Id} (h : Within a b l) (ha : a' ≤ a) (hb : b ≤ b') :
    Within a' b' l := ⟨h.nodup, fun r hr => by have := h.range r hr; omega⟩

theorem Within.append {a b c : Nat} {l l' : List Id} (h : Within a b l) (h' : Within b c l')
    (hab : a ≤ b) (hbc : b ≤ c) : Within a c (l ++ l') := by
  refine ⟨List.nodup_append.mpr ⟨h.nodup, h'.nodup, fun r hr s hs e => ?_⟩, fun r hr => ?_⟩
  · subst e; have := h.range r hr; have := h'.range r hs; omega
  · rcases List.mem_append.mp hr with hr | hr
    · have := h.range r hr; omega
    · have := h'.range r hr; omega

/-- The results of a group of instructions are `tid n j` for different `j < 64`. -/
theorem within_group {n : Nat} {is : List Instr} {js : List Nat} (hn : n + 64 ≤ 2 ^ 32)
    (h : results is = js.map (tid n)) (hd : js.Nodup) (hj : ∀ j ∈ js, j < 64) :
    Within n (n + 64) (results is) := by
  have hv : ∀ j, j < 64 → (tid n j).toNat = n + j := by
    intro j hj; rw [tid, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h]
  refine ⟨?_, fun r hr => ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine hd.imp_of_mem fun {i j} hi hj' hij e => hij ?_
    have := congrArg UInt32.toNat e
    rw [hv i (hj i hi), hv j (hj j hj')] at this; omega
  · obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hr
    have := hj j hj'
    rw [hv j this]; omega

/-- Whether an instruction's group reads a source register. -/
def srcSlots : SbpfSrc → List Nat
  | .reg _ => [1]
  | .imm _ => []

def coreSlots : SbpfAluOp → List Nat
  | .div | .mod => [5, 6, 8]
  | .lsh | .rsh | .arsh => [7, 8]
  | .mov => []
  | _ => [8]

def aluSlots (w : SbpfWidth) (op : SbpfAluOp) : List Nat := match w with
  | .w64 => coreSlots op
  | .w32 => [2, 3] ++ coreSlots op ++ [9]

def getSlots : SbpfSize → List Nat
  | .u64 => []
  | _ => [36, 37, 38]

def putSlots : SbpfSize → List Nat
  | .u64 => []
  | _ => [36, 37, 38, 39, 40, 41]

/-- The results of an instruction in a program with `m` words behind the window. -/
def slots (m : Nat) : SbpfInsn → List Nat
  | .alu w op _ src => [0] ++ srcSlots src ++ aluSlots w op ++
      if op.divides then [11, 12, 10, 13, 14, 15] else [10]
  | .be w _ => [0] ++ (List.range w.bytes).flatMap (fun k => [4 * k + 16, 4 * k + 17, 4 * k + 18, 4 * k + 19]) ++ [10]
  | .lddw .. => [0, 10]
  | .load w .. => (List.range 14).map (· + 20) ++ [35, 34] ++ getSlots w ++ [0, 10, 13, 14, 15]
  | .store w _ _ src => (List.range 14).map (· + 20) ++ [35, 34] ++ srcSlots src ++ putSlots w ++ [10, 13, 14, 15]
  | .spill k _ => if k < m then [32, 33, 34, 1, 10] else []
  | .fill _ k => if k < m then [32, 33, 34, 0, 10] else []
  | .trap => [11, 12, 13, 14, 15]

theorem insn_slots (x : Ctx) (n : Nat) (live : Id) (i : SbpfInsn) :
    results (insnCode x n live i) = (slots x.prog.spillWords i).map (tid n) := by
  cases i with
  | alu w op d src => cases w <;> cases op <;> cases src <;> rfl
  | be w d => cases w <;> rfl
  | lddw d v => rfl
  | load w d b off => cases w <;> rfl
  | store w b off src => cases w <;> cases src <;> rfl
  | spill k r | fill d k => simp only [insnCode, slots]; split <;> rfl
  | trap => rfl

theorem slots_ok (m : Nat) (i : SbpfInsn) : (slots m i).Nodup ∧ ∀ j ∈ slots m i, j < 64 := by
  cases i with
  | alu w op d src => cases w <;> cases op <;> cases src <;> simp only [slots, srcSlots] <;> decide +kernel
  | be w d => cases w <;> simp only [slots] <;> decide +kernel
  | lddw d v => simp only [slots]; decide +kernel
  | load w d b off => cases w <;> simp only [slots, getSlots] <;> decide +kernel
  | store w b off src => cases w <;> cases src <;> simp only [slots, srcSlots, putSlots] <;> decide +kernel
  | spill k r | fill d k => simp only [slots]; split <;> decide +kernel
  | trap => simp only [slots]; decide +kernel

theorem body_within (x : Ctx) : ∀ (is : List SbpfInsn) (n : Nat) (live : Id),
    n + 64 * is.length ≤ 2 ^ 32 → Within n (n + 64 * is.length) (results (bodyCode x n live is))
  | [], n, live, _ => .nil _ _
  | i :: is, n, live, h => by
    simp only [List.length_cons, Nat.mul_succ] at h ⊢
    rw [bodyCode, results_append]
    have h1 := within_group (n := n) (by omega) (insn_slots x n live i) (slots_ok _ i).1 (slots_ok _ i).2
    have h2 := body_within x is (n + 64) (liveAfter n live i) (by omega)
    exact h1.append (h2.mono (Nat.le_refl _) (by omega)) (by omega) (by omega)

theorem charge_results (x : Ctx) (n : Nat) (c : Scalar) :
    results (chargeCode x n c) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map (tid n) := rfl

def paySlots (b : SbpfBlock) : List Nat := if b.cost = 0 then [1, 4] else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

theorem pay_results (x : Ctx) (n : Nat) (b : SbpfBlock) : results (payCode x n b) = (paySlots b).map (tid n) := by
  unfold payCode paySlots; split <;> rfl

theorem paySlots_ok (b : SbpfBlock) : (paySlots b).Nodup ∧ ∀ j ∈ paySlots b, j < 64 := by
  unfold paySlots; split <;> decide +kernel

def condSlots : SbpfCond → List Nat
  | .jset => [7, 8]
  | _ => [8]

def termSlots (first : Bool) : SbpfTerm → List Nat
  | .exit => List.range 42
  | .jmp _ => []
  | .br c _ src _ _ => [0] ++ srcSlots src ++ condSlots c ++ if first then [10, 11] else [11]

def SbpfTerm.first (d : DrainTable) : SbpfTerm → Bool
  | .br _ _ _ t f => d.first t f
  | _ => false

theorem term_results (x : Ctx) (n : Nat) (live : Id) (t : SbpfTerm) :
    results (termCode x n live t) = (termSlots (t.first x.drain) t).map (tid n) := by
  cases t with
  | exit => rfl
  | jmp t => rfl
  | br c d src t f =>
    simp only [SbpfTerm.first, termCode]
    cases x.drain.first t f <;> cases src <;> cases c <;> rfl

theorem termSlots_ok (b : Bool) (t : SbpfTerm) : (termSlots b t).Nodup ∧ ∀ j ∈ termSlots b t, j < 64 := by
  cases t with
  | exit => simp only [termSlots]; exact ⟨List.nodup_range, fun j hj => by rw [List.mem_range] at hj; omega⟩
  | jmp t => simp [termSlots]
  | br c d src t f => cases b <;> cases src <;> cases c <;> simp only [termSlots, srcSlots, condSlots] <;> decide +kernel

theorem main_within (x : Ctx) (n : Nat) (b : SbpfBlock) (h : n + b.idCount ≤ 2 ^ 32) :
    Within (n + 64) (n + b.idCount) (results (mainCode x n b)) := by
  simp only [SbpfBlock.idCount, stride] at h ⊢
  rw [mainCode, List.append_assoc, results_append, results_append]
  have h1 := within_group (n := n + 64) (by omega) (pay_results x (n + 64) b) (paySlots_ok b).1 (paySlots_ok b).2
  have h2 := body_within x b.body (n + 2 * 64) (tid (n + 64) 4) (by omega)
  have h3 := within_group (n := n + 64 * (b.body.length + 2)) (by omega)
    (term_results x (n + 64 * (b.body.length + 2)) (liveAtEnd (n + 2 * 64) (tid (n + 64) 4) b.body) b.term)
    (termSlots_ok _ _).1 (termSlots_ok _ _).2
  rw [← List.append_assoc]
  exact (h1.append (h2.mono (by omega) (Nat.le_refl _)) (by omega) (by omega)).append
    (h3.mono (by omega) (by omega)) (by omega) (by omega)

/-- Ids the entry block gives to variables and to the position of the record. -/
def entryIds : List Id := (List.range memField).map vid ++ [idOffset, idBase]

theorem entryIds_within : Within 4 32 entryIds := .of_check (by decide +kernel)

theorem copyIn_results (x : Ctx) (n : Nat) : ∀ m,
    results ((List.range m).flatMap (copyIn x n)) = (List.range (3 * m)).map (tid n)
  | 0 => rfl
  | m + 1 => by
    have e : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by omega
    rw [List.range_succ, List.flatMap_append, results_append, copyIn_results x n m, e, List.range_succ,
      List.range_succ, List.range_succ]
    simp [copyIn, results, resultOf]

theorem prologue_results (x : Ctx) (n : Nat) :
    results (prologue x n) = entryIds ++ (List.range 42).map (tid n) := by
  have h : results ((List.range memField).map fun k => .variable (vid k) .function .u64 1) =
      (List.range memField).map vid := by
    rw [results, List.filterMap_map]
    exact List.filterMap_eq_map (f := vid) |> fun h => congrFun h _
  rw [prologue, results_append, results_append, h, copyIn_results, entryIds]
  simp [results, resultOf, memField]

theorem rest_within (x : Ctx) : ∀ (bs : List SbpfBlock) (n : Nat), (∀ b ∈ bs, b.label ≠ x.prog.entry) →
    n + (bs.map (·.idCount)).sum ≤ 2 ^ 32 →
    Within n (n + (bs.map (·.idCount)).sum) ((lowerBlocks x n bs).flatMap fun b => results b.body)
  | [], _, _, _ => .nil _ _
  | b :: bs, n, he, h => by
    simp only [List.map_cons, List.sum_cons, lowerBlocks, List.flatMap_cons] at h ⊢
    have hb : (lowerBlock x n b).body = mainCode x n b := by
      simp only [lowerBlock, he b (by simp), ite_false, List.nil_append]
    rw [hb]
    have h1 := main_within x n b (by omega)
    have h2 := rest_within x bs (n + b.idCount) (fun c hc => he c (by simp [hc])) (by omega)
    exact (h1.mono (by omega) (Nat.le_refl _)).append (h2.mono (Nat.le_refl _) (by omega)) (by omega) (by omega)

/-- No id is defined twice, by an instruction or by the interface. -/
theorem compileSbpf_ssa {p : SbpfCfgProg} (hw : p.Runnable) :
    ((sbpfInterface p).preloads.map (·.1) ++ progResults (compileSbpfWave32 p)).Nodup := by
  have hid := hw.ids
  have hn := hw.nodup
  -- constants
  have hc : Within 32 (firstTemp p) ((pool p).mapIdx fun i _ => (UInt32.ofNat (32 + i) : Id)) := by
    have hf : firstTemp p ≤ 2 ^ 32 := Nat.le_trans (Nat.le_add_right _ _) hid
    simp only [firstTemp] at hf ⊢
    have e : ((pool p).mapIdx fun i _ => (UInt32.ofNat (32 + i) : Id)) =
        (List.range (pool p).length).map fun i => UInt32.ofNat (32 + i) := by
      apply List.ext_getElem <;> simp
    have hv : ∀ i, i < (pool p).length → (UInt32.ofNat (32 + i)).toNat = 32 + i := by
      intro i hi; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [e]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine List.nodup_range.imp_of_mem fun {i j} hi hj hij e => hij ?_
      have := congrArg UInt32.toNat e
      rw [hv i (List.mem_range.mp hi), hv j (List.mem_range.mp hj)] at this; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have := List.mem_range.mp hi
      rw [hv i this]; omega
  -- instructions
  obtain ⟨es, ts, hp, he, ht⟩ : ∃ es ts, progResults (compileSbpfWave32 p) = es ++ ts ∧ Within 4 32 es ∧
      Within (firstTemp p) (idBound p) ts := by
    unfold progResults compileSbpfWave32
    simp only [idBound] at hid ⊢
    cases hb : p.blocks with
    | nil => exact ⟨[], [], rfl, .nil _ _, .nil _ _⟩
    | cons b bs =>
      have hentry : p.entry = b.label := by simp [SbpfCfgProg.entry, hb]
      rw [hb] at hn hid
      simp only [List.map_cons, List.nodup_cons, List.sum_cons] at hn hid
      have hbody : (lowerBlock (ctx p) (firstTemp p) b).body =
          prologue (ctx p) (firstTemp p) ++ mainCode (ctx p) (firstTemp p) b := by
        have : b.label = (ctx p).prog.entry := hentry.symm
        simp only [lowerBlock, this, ite_true]
      have hcount : 64 ≤ b.idCount := by simp only [SbpfBlock.idCount, stride]; omega
      have h1 : Within (firstTemp p) (firstTemp p + 64) ((List.range 42).map (tid (firstTemp p))) := by
        have hv : ∀ j, j < 64 → (tid (firstTemp p) j).toNat = firstTemp p + j := by
          intro j hj; rw [tid, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        refine ⟨?_, fun r hr => ?_⟩
        · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
          refine List.nodup_range.imp_of_mem fun {i j} hi hj hij e => hij ?_
          rw [List.mem_range] at hi hj
          have := congrArg UInt32.toNat e
          rw [hv i (by omega), hv j (by omega)] at this; omega
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          rw [List.mem_range] at hi
          rw [hv i (by omega)]; omega
      have h2 := main_within (ctx p) (firstTemp p) b (by omega)
      have h3 := rest_within (ctx p) bs (firstTemp p + b.idCount) (fun c hc e => hn.1 (by
        rw [← hentry]; exact e ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)) (by omega)
      refine ⟨entryIds, _, ?_, entryIds_within,
        (h1.append h2 (by omega) (by omega)).append (h3.mono (Nat.le_refl _) ?_) (by omega) (by simp only [List.map_cons, List.sum_cons]; omega)⟩
      · simp only [lowerBlocks, List.flatMap_cons, hbody, results_append, prologue_results, List.append_assoc]
      · simp only [List.map_cons, List.sum_cons]; omega
  have hpre : (sbpfInterface p).preloads.map (·.1) =
      [idSsbo, idLocal, idGroup] ++ (pool p).mapIdx fun i _ => (UInt32.ofNat (32 + i) : Id) := by
    simp only [sbpfInterface, List.map_append, List.map_cons, List.map_nil]
    congr 1
    apply List.ext_getElem <;> simp
  have h3 : Within 1 4 [idSsbo, idLocal, idGroup] := .of_check (by decide +kernel)
  rw [hpre, hp]
  refine List.nodup_append.mpr ⟨((h3.mono (Nat.le_refl _) (by omega : 4 ≤ 32)).append hc (by omega)
      (by simp only [firstTemp]; omega)).nodup,
    ((he.mono (Nat.le_refl _) (by simp only [firstTemp]; omega : 32 ≤ firstTemp p)).append ht
      (by simp only [firstTemp]; omega) (Nat.le_add_right _ _)).nodup, ?_⟩
  intro r hr t ht' e
  subst e
  rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp ht' with hs | hs
  · have := h3.range r hr; have := he.range r hs; omega
  · have := h3.range r hr; have := ht.range r hs; simp only [firstTemp] at this; omega
  · have := hc.range r hr; have := he.range r hs; omega
  · have := hc.range r hr; have := ht.range r hs; omega

#leanspv_verify_axioms compileSbpf_ssa

end LeanSpv.Sbpf
