import LeanSpv.Verify.KernelSound

/-!
# Evaluating `compile` on long binaries (`LeanSpv.Verify.FastCompile`)

The decoder reads its input by position and collects instructions in an array. In the kernel both are lists, so the
work grows with the square of the length. `compileList` does the same in one pass over a list. `compile_of_list` gives
the result back for `compile`.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Binary LeanSpv.Cfg LeanSpv.Simt LeanSpv.Lift

/-- `k` words from a number: 8 hexadecimal digits each, in reading order. -/
def lineWords : Nat → Nat → List UInt32
  | 0, _ => []
  | k + 1, n => .ofNat (n >>> (32 * k)) :: lineWords k n

/-- The first `n` words of lines of 14 words. A long binary written as single words is too deep a term. -/
def ofLines (n : Nat) (lines : List Nat) : Array UInt32 := ((lines.flatMap (lineWords 14)).take n).toArray

example : lineWords 3 0x072302030001060000000011 = [0x07230203, 0x00010600, 0x11] := by decide +kernel

/-- The first `n` elements and the rest, if there are that many. -/
def takeExact {α : Type} : Nat → List α → Option (List α × List α)
  | 0, l => some ([], l)
  | _ + 1, [] => none
  | n + 1, a :: l => match takeExact n l with
    | none => none
    | some (x, y) => some (a :: x, y)

theorem takeExact_spec {α : Type} : ∀ {n : Nat} {l x y : List α}, takeExact n l = some (x, y) → l = x ++ y ∧ x.length = n
  | 0, l, x, y, h => by cases h; exact ⟨rfl, rfl⟩
  | _ + 1, [], x, y, h => by cases h
  | n + 1, a :: l, x, y, h => by
    simp only [takeExact] at h
    split at h
    · cases h
    · rename_i h1
      cases h
      obtain ⟨h2, h3⟩ := takeExact_spec h1
      exact ⟨by rw [h2]; rfl, by rw [List.length_cons, h3]⟩

/-- The instructions in a list of words. -/
def decodeList : Nat → List UInt32 → Option (List RawInst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, w :: ws => match headerWordCount w with
    | 0 => none
    | n + 1 => match takeExact n ws with
      | none => none
      | some (ops, rest) => match decodeList fuel rest with
        | none => none
        | some is => some (⟨headerOpcode w, ops.toArray⟩ :: is)

theorem decodeList_spec : ∀ {fuel : Nat} {ws : List UInt32} {is : List RawInst}, decodeList fuel ws = some is →
    ∀ (pre : List UInt32) (acc : Array RawInst), decodeFrom (pre ++ ws).toArray pre.length acc = .ok (acc ++ is.toArray) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ws is h pre acc
    cases ws with
    | nil => cases h; unfold decodeFrom; simp
    | cons => cases h
  | succ fuel ih =>
    intro ws is h pre acc
    cases ws with
    | nil => cases h; unfold decodeFrom; simp
    | cons w ws =>
      simp only [decodeList] at h
      split at h
      · cases h
      rename_i n hn
      split at h
      · cases h
      rename_i ops rest h1
      split at h
      · cases h
      rename_i is' h2
      cases h
      obtain ⟨rfl, hl⟩ := takeExact_spec h1
      have hget : (pre ++ w :: (ops ++ rest)).toArray[pre.length]'(by simp) = w := by simp
      unfold decodeFrom
      rw [dite_eq_left (by simp)]
      simp only [hget, hn]
      rw [dite_eq_right (by omega), ite_eq_right (by simp; omega)]
      have hs : pre ++ w :: (ops ++ rest) = (pre ++ w :: ops) ++ rest := by simp
      have hp : pre.length + (n + 1) = (pre ++ w :: ops).length := by simp [hl]
      have hx : (pre ++ w :: (ops ++ rest)).toArray.extract (pre.length + 1) (pre.length + (n + 1)) = ops.toArray := by
        simp only [List.extract_toArray, List.extract_eq_take_drop]
        rw [show pre ++ w :: (ops ++ rest) = (pre ++ [w]) ++ (ops ++ rest) by simp,
          show pre.length + 1 = (pre ++ [w]).length by simp, List.drop_left,
          show pre.length + (n + 1) - (pre ++ [w]).length = ops.length by simp [hl]; omega, List.take_left]
      rw [hx, hs, hp, ih h2]
      simp

/-- `typeInsts` on lists. -/
def typeList (env : WidthEnv) : List RawInst → Option (List Inst)
  | [] => some []
  | i :: is => match typeInst env i with
    | .error _ => none
    | .ok j => match typeList env is with
      | none => none
      | some js => some (j :: js)

theorem typeList_spec {env : WidthEnv} : ∀ {is : List RawInst} {js : List Inst}, typeList env is = some js →
    ∀ acc : Array Inst, typeInstsFrom env is acc = .ok (acc ++ js.toArray)
  | [], js, h, acc => by cases h; simp [typeInstsFrom]
  | i :: is, js, h, acc => by
    simp only [typeList] at h
    split at h
    · cases h
    rename_i j h1
    split at h
    · cases h
    rename_i js' h2
    cases h
    simp only [typeInstsFrom, h1, typeList_spec h2]
    simp

/-- What `validateVulkan` asks of a view. -/
def vulkanOk (v : ModuleView) : Bool :=
  decide (AddressingOk v) && decide (MemoryModelOk v) && v.computeEntries.all fun f => decide (LocalSizeOk v f)

theorem validateVulkan_of {m : RawModule} {v : ModuleView} (h : validate m = .ok v) (h' : vulkanOk v = true) :
    validateVulkan m = .ok v := by
  simp only [vulkanOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  have h4 : checkAll (fun f => if LocalSizeOk v f then .ok () else .error (localSizeError v f)) v.computeEntries = .ok () := by
    revert h3
    generalize v.computeEntries = l
    intro h3
    induction l with
    | nil => rfl
    | cons f l ih =>
      simp only [checkAll, ite_eq_left (h3 f (List.mem_cons_self ..))]
      exact ih fun g hg => h3 g (List.mem_cons_of_mem _ hg)
  simp only [validateVulkan, h, h1, h2, not_true, ite_false, h4]

/-- The view of a binary given as a list of words. -/
def viewList : List UInt32 → Option (RawModule × ModuleView)
  | magic :: version :: generator :: bound :: schema :: ws =>
    if magic = spirvMagic ∧ bound ≠ 0 ∧ schema = 0 then
      match decodeList ws.length ws with
      | none => none
      | some is => match typeList (is.foldl WidthEnv.add {}) is with
        | none => none
        | some js => match splitModule ⟨version, generator, bound, schema⟩ js with
          | .error _ => none
          | .ok v => some (⟨⟨version, generator, bound, schema⟩, is.toArray⟩, v)
    else none
  | _ => none

theorem viewList_spec {ws : List UInt32} {m : RawModule} {v : ModuleView} (h : viewList ws = some (m, v)) :
    decodeWords ws.toArray = .ok m ∧ (checkView v = .ok () → validate m = .ok v) := by
  unfold viewList at h
  split at h
  · rename_i magic version generator bound schema ws
    split at h
    · rename_i hc
      split at h
      · cases h
      rename_i is h1
      split at h
      · cases h
      rename_i js h2
      split at h
      · cases h
      rename_i v' h3
      cases h
      have hd := decodeList_spec h1 [magic, version, generator, bound, schema] #[]
      constructor
      · unfold decodeWords
        rw [dite_eq_right (by simp)]
        simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [ite_eq_right (by simp [hc.1]), ite_eq_right hc.2.1, ite_eq_right (by simp [hc.2.2])]
        have : decodeFrom (magic :: version :: generator :: bound :: schema :: ws).toArray 5 #[] = .ok is.toArray := by
          simpa using hd
        rw [this]; rfl
      · intro hv
        have ht : typeInsts is.toArray = .ok js.toArray := by
          unfold typeInsts WidthEnv.ofRawInsts
          rw [List.foldl_toArray, typeList_spec h2]
          simp
        simp only [validate, ht, h3, hv]
    · cases h
  · cases h

/-- `compile` on a list of words. -/
def compileList (ws : List UInt32) : Option Compiled :=
  match viewList ws with
  | none => none
  | some (m, v) => match checkView v with
    | .error _ => none
    | .ok () => if vulkanOk v then match checkSsaAndCfg v with
        | .error _ => none
        | .ok () => match lift v with
          | .error _ => none
          | .ok k => some ⟨m, v, k⟩
      else none

theorem compile_of_list {ws : List UInt32} {c : Compiled} (h : compileList ws = some c) : compile ws.toArray = some c := by
  unfold compileList at h
  split at h
  · cases h
  rename_i m v h1
  obtain ⟨h2, h3⟩ := viewList_spec h1
  split at h
  · cases h
  rename_i h4
  split at h
  · rename_i h5
    split at h
    · cases h
    rename_i h6
    split at h
    · cases h
    rename_i k h7
    cases h
    simp [compile, h2, validateVulkan_of (h3 h4) h5, h6, h7, Except.toOption]
  · cases h

theorem compilesTo_list {ws : Array UInt32} {e : Entry} (h : (compileList ws.toList).map (·.kernel.entry) = some e) :
    CompilesTo ws e := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  exact compilesTo (by rw [compile_of_list h1, Option.map_some, h2])

#leanspv_verify_axioms compile_of_list
#leanspv_verify_axioms compilesTo_list

end LeanSpv.Verify
