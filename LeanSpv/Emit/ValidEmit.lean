import LeanSpv.Emit.Builder

/-!
# What the builder guarantees (`LeanSpv.Emit.ValidEmit`)

* `buildRawModule_wf`: every module has an encoding, so words and bytes decode back to it
  (`buildRawModule_decodeWords`, `buildRawModule_decodeBytes`);
* `buildRawModule_ids`: the results, in file order, are exactly `1, 2, …, bound - 1`, hence
  `buildRawModule_ids_unique_and_bounded`.
-/

namespace LeanSpv.Emit

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary

/-- The result id of an instruction, read off its words: after the result type if there is one. -/
def rawResultId? (i : RawInst) : Option Id :=
  match Opcode.ofWord? i.opcode with
  | none => none
  | some o =>
    if o.hasResultType then i.operands[1]? else if o.hasResultId then i.operands[0]? else none

def resultIds (m : RawModule) : List Id := m.insts.toList.filterMap rawResultId?

/-- Every opcode with a result type has a result. -/
theorem hasResultId_of_hasResultType (o : Opcode) (h : o.hasResultType = true) : o.hasResultId = true := by
  revert h; cases o <;> decide

section
variable {ν : Type} [BEq ν] [Hashable ν]

theorem encodeInst_ok {env : Std.HashMap ν Id} {id : Id} {i : SInst ν} {r : RawInst}
    (h : encodeInst env id i = .ok r) :
    r.operands.size + 1 < 65536 ∧ rawResultId? r = if i.result.isSome then some id else none := by
  unfold encodeInst at h
  split at h
  · rename_i hshape
    obtain ⟨ht, hr⟩ := hshape
    split at h
    · rename_i type args htype hargs
      simp only at h
      generalize hw : type ++ ((if i.result.isSome = true then [id] else []) ++ args) = words at h
      split at h
      · rename_i hlen
        subst hw
        obtain rfl := (Except.ok.inj h).symm
        refine ⟨by simpa using hlen, ?_⟩
        simp only [rawResultId?, Opcode.ofWord?_toWord]
        cases hty : i.type with
        | none =>
          rw [hty] at htype ht
          obtain rfl := (Except.ok.inj htype).symm
          rw [← ht, ← hr]
          cases i.result <;> simp
        | some t =>
          rw [hty] at htype ht
          have hres := hasResultId_of_hasResultType _ ht.symm
          simp only [typeWords] at htype
          split at htype
          · cases htype
          · obtain rfl := (Except.ok.inj htype).symm
            rw [← ht, hr, hres]; simp
      · cases h
    · cases h
    · cases h
  · cases h

/-- The numbers given out while encoding. -/
theorem encodeFrom_ok {env : Std.HashMap ν Id} : ∀ {is : List (SInst ν)} {n m : Nat}
    {acc out : Array RawInst}, encodeFrom env n acc is = .ok (m, out) →
    ∃ rs : List RawInst, out = acc ++ rs.toArray ∧ n ≤ m ∧
      (∀ r ∈ rs, r.operands.size + 1 < 65536) ∧
      rs.filterMap rawResultId? = (List.range' n (m - n)).map UInt32.ofNat
  | [], n, m, acc, out, h => by
    simp only [encodeFrom, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, Nat.le_refl _, by simp, by simp⟩
  | i :: is, n, m, acc, out, h => by
    simp only [encodeFrom] at h
    split at h
    · cases h
    rename_i r hr
    obtain ⟨h1, h2⟩ := encodeInst_ok hr
    obtain ⟨rs, hout, hle, hsz, hids⟩ := encodeFrom_ok h
    refine ⟨r :: rs, by rw [hout]; apply Array.toList_inj.mp; simp, ?_, ?_, ?_⟩
    · split at hle <;> omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact hsz x hx
    · rw [List.filterMap_cons, h2, hids]
      cases hres : i.result with
      | none => simp
      | some y =>
        simp only [hres, Option.isSome_some, ite_true] at hle ⊢
        have : m - n = (m - (n + 1)) + 1 := by omega
        rw [this, List.range'_succ]; simp

variable {b : ModuleBuilder ν} {m : RawModule}

theorem buildRawModule_spec (h : b.buildRawModule = .ok m) : RawModuleWf m ∧
    m.header.version = b.version.toWord ∧ m.header.bound.toNat ≤ maxBound ∧
    resultIds m = (List.range' 1 (m.header.bound.toNat - 1)).map UInt32.ofNat := by
  unfold ModuleBuilder.buildRawModule at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i env _ _ n insts henc
  split at h
  · rename_i hn
    cases h
    obtain ⟨rs, hout, hle, hsz, hids⟩ := encodeFrom_ok henc
    rw [Array.empty_append] at hout
    subst hout
    have hb : (UInt32.ofNat n).toNat = n := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by simp only [maxBound] at hn; omega)]
    refine ⟨⟨?_, rfl, fun i hi => hsz i (by simpa using hi)⟩, rfl, by rw [hb]; exact hn, ?_⟩
    · show (0 : UInt32) < UInt32.ofNat n
      rw [UInt32.lt_iff_toNat_lt, hb]; exact hle
    · show rs.filterMap rawResultId? = _
      rw [hids, hb]
  · cases h

/-- Every built module has a binary encoding. -/
theorem buildRawModule_wf (h : b.buildRawModule = .ok m) : RawModuleWf m := (buildRawModule_spec h).1

theorem buildRawModule_decodeWords (h : b.buildRawModule = .ok m) : decodeWords (encodeWords m) = .ok m :=
  decodeWords_encodeWords m (buildRawModule_wf h)

theorem buildRawModule_decodeBytes (h : b.buildRawModule = .ok m) (e : ByteOrder) :
    decodeBytes (encodeBytes e m) = .ok (e, m) := decodeBytes_encodeBytes e m (buildRawModule_wf h)

/-- The results are numbered densely, in file order. -/
theorem buildRawModule_ids (h : b.buildRawModule = .ok m) :
    resultIds m = (List.range' 1 (m.header.bound.toNat - 1)).map UInt32.ofNat :=
  (buildRawModule_spec h).2.2.2

theorem buildRawModule_ids_unique_and_bounded (h : b.buildRawModule = .ok m) :
    (resultIds m).Nodup ∧ ∀ i ∈ resultIds m, 0 < i ∧ i < m.header.bound := by
  have hlt := m.header.bound.toNat_lt
  rw [buildRawModule_ids h]
  constructor
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range' (step := 1))
    intro i j hi hj hij e
    simp only [List.mem_range'_1] at hi hj
    have := congrArg UInt32.toNat e
    rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact hij this
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    simp only [List.mem_range'_1] at hk
    rw [UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact ⟨by simp; omega, by omega⟩

end

#leanspv_verify_axioms buildRawModule_wf
#leanspv_verify_axioms buildRawModule_decodeWords
#leanspv_verify_axioms buildRawModule_decodeBytes
#leanspv_verify_axioms buildRawModule_ids
#leanspv_verify_axioms buildRawModule_ids_unique_and_bounded

end LeanSpv.Emit
