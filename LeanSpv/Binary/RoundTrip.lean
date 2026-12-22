import LeanSpv.Binary.Decode
import LeanSpv.Binary.Encode

/-!
# The codec is a bijection

`decodeWords` and `encodeWords` are mutually inverse between accepted word streams and the modules
satisfying `RawModuleWf`. The refusal theorems hold at every position of a stream: a malformed
instruction after any valid prefix is reported with its exact offset.
-/

namespace LeanSpv.Binary

open LeanSpv.Core

/-! ## Instruction header words -/

theorem toNat_instHeader {wc : Nat} (h : wc < 65536) (op : UInt16) :
    (instHeader wc op).toNat = wc * 65536 + op.toNat := by
  have hop := op.toNat_lt
  have : (instHeader wc op).toNat = (wc <<< 16) ||| op.toNat := by
    simp [instHeader, UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
    congr 1
    omega
  rw [this, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hop), Nat.shiftLeft_eq]

theorem toNat_headerWordCount (w : UInt32) : headerWordCount w = w.toNat / 65536 := by
  simp [headerWordCount, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem headerWordCount_lt (w : UInt32) : headerWordCount w < 65536 := by
  have := w.toNat_lt
  rw [toNat_headerWordCount]; omega

theorem headerWordCount_instHeader {wc : Nat} (h : wc < 65536) (op : UInt16) :
    headerWordCount (instHeader wc op) = wc := by
  have := op.toNat_lt
  rw [toNat_headerWordCount, toNat_instHeader h]; omega

theorem headerOpcode_instHeader {wc : Nat} (h : wc < 65536) (op : UInt16) :
    headerOpcode (instHeader wc op) = op := by
  have := op.toNat_lt
  apply UInt16.toNat_inj.mp
  simp [headerOpcode, toNat_instHeader h]

theorem instHeader_eta (w : UInt32) : instHeader (headerWordCount w) (headerOpcode w) = w := by
  have := w.toNat_lt
  apply UInt32.toNat_inj.mp
  rw [toNat_instHeader (headerWordCount_lt w), toNat_headerWordCount]
  simp [headerOpcode]
  omega

/-! ## Instruction streams -/

/-- Concatenated encodings, as a list for reasoning. -/
def instWords (is : List RawInst) : List UInt32 :=
  is.flatMap fun i => instHeader (i.operands.size + 1) i.opcode :: i.operands.toList

@[simp] theorem instWords_nil : instWords [] = [] := rfl

@[simp] theorem instWords_cons (i : RawInst) (is : List RawInst) :
    instWords (i :: is) =
      instHeader (i.operands.size + 1) i.opcode :: (i.operands.toList ++ instWords is) := by
  simp [instWords]

theorem toList_encodeWords (m : RawModule) :
    (encodeWords m).toList = (encodeHeader m.header).toList ++ instWords m.insts.toList := by
  have key : ∀ (is : List RawInst) (out : Array UInt32),
      (is.foldl (fun out i => out.push (instHeader (i.operands.size + 1) i.opcode) ++ i.operands)
        out).toList = out.toList ++ instWords is := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih => intro out; simp [ih]
  rw [encodeWords, ← Array.foldl_toList]
  exact key _ _

/-- One decoding step at a well-formed instruction. -/
theorem decodeFrom_step (ws : Array UInt32) (pos : Nat) (acc : Array RawInst) (i : RawInst)
    (rest : List UInt32) (hi : i.operands.size + 1 < 65536)
    (h : ws.toList.drop pos =
      instHeader (i.operands.size + 1) i.opcode :: (i.operands.toList ++ rest)) :
    decodeFrom ws pos acc = decodeFrom ws (pos + (i.operands.size + 1)) (acc.push i) ∧
      ws.toList.drop (pos + (i.operands.size + 1)) = rest := by
  have hlen := congrArg List.length h
  simp at hlen
  have hpos : pos < ws.size := by omega
  have hhead : ws[pos] = instHeader (i.operands.size + 1) i.opcode := by
    have := congrArg (·[0]?) h
    simpa [hpos] using this
  have htail : ws.toList.drop (pos + 1) = i.operands.toList ++ rest := by
    have := congrArg (List.drop 1) h
    simpa [List.drop_drop] using this
  have hops : ws.extract (pos + 1) (pos + (i.operands.size + 1)) = i.operands := by
    apply Array.toList_inj.mp
    rw [Array.toList_extract, List.extract_eq_take_drop, htail]
    have : pos + (i.operands.size + 1) - (pos + 1) = i.operands.toList.length := by simp; omega
    rw [this, List.take_left]
  constructor
  · rw [decodeFrom]
    have hfit : ¬ ws.size < pos + (i.operands.size + 1) := by omega
    simp only [hpos, dite_true, hhead, headerWordCount_instHeader hi, headerOpcode_instHeader hi,
      hops, hfit, ite_false, Nat.add_one_ne_zero, dite_false]
  · have : ws.toList.drop (pos + (i.operands.size + 1))
        = (ws.toList.drop (pos + 1)).drop i.operands.size := by
      rw [List.drop_drop]; congr 1; omega
    rw [this, htail]
    simp

/-- Decoding consumes any well-formed prefix instruction by instruction. -/
theorem decodeFrom_instWords (ws : Array UInt32) (is : List RawInst) (rest : List UInt32)
    (his : ∀ i ∈ is, i.operands.size + 1 < 65536) :
    ∀ (pos : Nat) (acc : Array RawInst), ws.toList.drop pos = instWords is ++ rest →
      decodeFrom ws pos acc = decodeFrom ws (pos + (instWords is).length) (acc ++ is.toArray) ∧
        ws.toList.drop (pos + (instWords is).length) = rest := by
  induction is with
  | nil => intro pos acc h; simpa using h
  | cons i is ih =>
    intro pos acc h
    have hstep := decodeFrom_step ws pos acc i (instWords is ++ rest) (his i (by simp))
      (by simpa using h)
    have hrec := ih (fun j hj => his j (by simp [hj])) _ (acc.push i) hstep.2
    have hlen : pos + (instWords (i :: is)).length
        = pos + (i.operands.size + 1) + (instWords is).length := by simp; omega
    rw [hlen]
    refine ⟨?_, hrec.2⟩
    rw [hstep.1, hrec.1]
    congr 1
    apply Array.toList_inj.mp
    simp

/-- Whatever is decoded re-encodes to the words that were read, and has encodable sizes. -/
theorem decodeFrom_sound (ws : Array UInt32) (pos : Nat) (acc out : Array RawInst)
    (h : decodeFrom ws pos acc = .ok out) :
    ∃ is : List RawInst, out = acc ++ is.toArray ∧ ws.toList.drop pos = instWords is ∧
      ∀ i ∈ is, i.operands.size + 1 < 65536 := by
  fun_induction decodeFrom ws pos acc with
  | case1 pos acc hpos wc hz => simp at h
  | case2 pos acc hpos wc hz hfit => simp at h
  | case3 pos acc hpos wc hz hfit ih =>
    obtain ⟨is, hout, hws, hsz⟩ := ih h
    have hlt : wc < 65536 := headerWordCount_lt _
    have hsize : (ws.extract (pos + 1) (pos + wc)).size + 1 = wc := by simp; omega
    refine ⟨⟨headerOpcode ws[pos], ws.extract (pos + 1) (pos + wc)⟩ :: is, ?_, ?_, ?_⟩
    · rw [hout]; apply Array.toList_inj.mp; simp
    · rw [instWords_cons]
      simp only [hsize]
      rw [show instHeader wc (headerOpcode ws[pos]) = ws[pos] from instHeader_eta _, ← hws,
        Array.toList_extract, List.extract_eq_take_drop,
        List.drop_eq_getElem_cons (by simpa using hpos)]
      have h2 : ws.toList.drop (pos + wc) = (ws.toList.drop (pos + 1)).drop (pos + wc - (pos + 1)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [h2, List.take_append_drop]
      simp
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp only [hsize]; exact hlt
      · exact hsz i hi
  | case4 pos acc hpos =>
    refine ⟨[], ?_, ?_, by simp⟩
    · simpa using h.symm
    · simp; omega

/-! ## Whole modules -/

/-- The five header words followed by `body`. -/
def withHeader (h : RawHeader) (body : List UInt32) : Array UInt32 :=
  encodeHeader h ++ body.toArray

theorem encodeWords_eq (m : RawModule) : encodeWords m = withHeader m.header (instWords m.insts.toList) := by
  apply Array.toList_inj.mp
  rw [toList_encodeWords]; simp [withHeader]

/-- With a good header, decoding is decoding of the instruction stream. -/
theorem decodeWords_withHeader (h : RawHeader) (body : List UInt32) (hb : 0 < h.bound)
    (hs : h.schema = 0) :
    decodeWords (withHeader h body) =
      (decodeFrom (withHeader h body) 5 #[]).map fun insts => ⟨h, insts⟩ := by
  have hb' : h.bound ≠ 0 := by
    intro h0; rw [h0] at hb; exact absurd hb (by decide)
  have hsz : ¬ (withHeader h body).size < 5 := by simp [withHeader, encodeHeader]
  have g0 : (withHeader h body)[0]'(by omega) = spirvMagic := by simp [withHeader, encodeHeader]
  have g1 : (withHeader h body)[1]'(by omega) = h.version := by simp [withHeader, encodeHeader]
  have g2 : (withHeader h body)[2]'(by omega) = h.generator := by simp [withHeader, encodeHeader]
  have g3 : (withHeader h body)[3]'(by omega) = h.bound := by simp [withHeader, encodeHeader]
  have g4 : (withHeader h body)[4]'(by omega) = h.schema := by simp [withHeader, encodeHeader]
  unfold decodeWords
  simp [hsz, g0, g1, g2, g3, g4, hb', hs]
  cases h; simp_all

theorem drop_withHeader (h : RawHeader) (body : List UInt32) :
    (withHeader h body).toList.drop 5 = body := by
  simp [withHeader, encodeHeader]

theorem decodeWords_encodeWords (m : RawModule) (hwf : RawModuleWf m) :
    decodeWords (encodeWords m) = .ok m := by
  rw [encodeWords_eq, decodeWords_withHeader _ _ hwf.bound_pos hwf.schema_eq]
  have hd := drop_withHeader m.header (instWords m.insts.toList)
  have key := decodeFrom_instWords (withHeader m.header (instWords m.insts.toList))
    m.insts.toList [] (fun i hi => hwf.inst_size i (by simpa using hi)) 5 #[] (by simpa using hd)
  have hend : ¬ 5 + (instWords m.insts.toList).length
      < (withHeader m.header (instWords m.insts.toList)).size := by
    simp [withHeader, encodeHeader]; omega
  rw [key.1, decodeFrom]
  simp [hend, Except.map]

/-- Acceptance determines the input exactly, and accepted modules are well formed. -/
theorem decodeWords_sound {ws : Array UInt32} {m : RawModule} (h : decodeWords ws = .ok m) :
    encodeWords m = ws ∧ RawModuleWf m := by
  unfold decodeWords at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hsz hmagic hbound hschema
  simp only [ne_eq, Decidable.not_not] at hmagic hschema
  cases hd : decodeFrom ws 5 #[] with
  | error e => simp [hd, Except.map] at h
  | ok insts =>
    simp only [hd, Except.map, Except.ok.injEq] at h
    obtain ⟨is, hout, hws, hlt⟩ := decodeFrom_sound ws 5 #[] insts hd
    subst h
    simp only [Array.empty_append] at hout
    subst hout
    constructor
    · apply Array.toList_inj.mp
      rw [toList_encodeWords]
      simp only [← hws]
      have h5 : ws.toList.take 5 = [ws[0], ws[1], ws[2], ws[3], ws[4]] := by
        apply List.ext_getElem
        · simp; omega
        · intro n h1 h2
          simp at h2
          rcases n with _ | _ | _ | _ | _ | n <;> simp
          omega
      conv => rhs; rw [← List.take_append_drop 5 ws.toList, h5, hmagic]
      simp [encodeHeader]
    · refine ⟨?_, hschema, ?_⟩
      · exact UInt32.pos_iff_ne_zero.mpr hbound
      · intro i hi; exact hlt i (by simpa using hi)

theorem encodeWords_decodeWords (ws : Array UInt32) (m : RawModule) :
    decodeWords ws = .ok m → encodeWords m = ws :=
  fun h => (decodeWords_sound h).1

theorem encodeWords_injective {a b : RawModule} (ha : RawModuleWf a) (hb : RawModuleWf b)
    (h : encodeWords a = encodeWords b) : a = b := by
  have := decodeWords_encodeWords a ha
  rw [h, decodeWords_encodeWords b hb] at this
  exact (Except.ok.inj this).symm

theorem decodeWords_injective {ws ws' : Array UInt32} {m : RawModule}
    (h : decodeWords ws = .ok m) (h' : decodeWords ws' = .ok m) : ws = ws' := by
  rw [← encodeWords_decodeWords ws m h, encodeWords_decodeWords ws' m h']

/-- The accepted streams are exactly the encodings of well-formed modules. -/
theorem decodeWords_isOk_iff (ws : Array UInt32) :
    (∃ m, decodeWords ws = .ok m) ↔ ∃ m, RawModuleWf m ∧ encodeWords m = ws :=
  ⟨fun ⟨m, h⟩ => ⟨m, (decodeWords_sound h).2, (decodeWords_sound h).1⟩,
   fun ⟨m, hwf, h⟩ => ⟨m, h ▸ decodeWords_encodeWords m hwf⟩⟩

/-! ## Files -/

theorem encodeBytes_decodeBytes {bs : ByteArray} {e : ByteOrder} {m : RawModule}
    (h : decodeBytes bs = .ok (e, m)) : encodeBytes e m = bs := by
  unfold decodeBytes at h
  split at h
  · simp at h
  rename_i hal
  simp only [ne_eq, Decidable.not_not] at hal
  simp only at h
  cases hd : decodeWords (bytesToWords ((detectByteOrder bs).getD .little) bs) with
  | error e => simp [hd, Except.map] at h
  | ok m' =>
    simp only [hd, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [encodeBytes, encodeWords_decodeWords _ _ hd, wordsToBytes_bytesToWords _ _ hal]

theorem decodeBytes_encodeBytes (e : ByteOrder) (m : RawModule) (hwf : RawModuleWf m) :
    decodeBytes (encodeBytes e m) = .ok (e, m) := by
  have hdet : detectByteOrder (encodeBytes e m) = some e := by
    rw [detectByteOrder_eq_some, encodeBytes, bytesToWords_wordsToBytes, encodeWords_eq]
    simp [withHeader, encodeHeader]
  have hal : (encodeBytes e m).size % 4 = 0 := by simp [encodeBytes]
  have hws : bytesToWords e (encodeBytes e m) = encodeWords m := bytesToWords_wordsToBytes _ _
  simp [decodeBytes, hdet, hal, hws, decodeWords_encodeWords m hwf, Except.map]

/-! ## Refusals -/

theorem decodeWords_truncatedHeader (ws : Array UInt32) (h : ws.size < 5) :
    decodeWords ws = .error (.truncatedHeader ws.size) := by
  simp [decodeWords, h]

theorem decodeWords_badMagic (ws : Array UInt32) (h : 5 ≤ ws.size) (hm : ws[0] ≠ spirvMagic) :
    decodeWords ws = .error (.badMagic ws[0]) := by
  simp [decodeWords, Nat.not_lt.mpr h, hm]

theorem decodeWords_zeroBound (ws : Array UInt32) (h : 5 ≤ ws.size) (hm : ws[0] = spirvMagic)
    (hb : ws[3] = 0) : decodeWords ws = .error .zeroBound := by
  simp [decodeWords, Nat.not_lt.mpr h, hm, hb]

theorem decodeWords_nonzeroSchema (ws : Array UInt32) (h : 5 ≤ ws.size) (hm : ws[0] = spirvMagic)
    (hb : ws[3] ≠ 0) (hs : ws[4] ≠ 0) : decodeWords ws = .error (.nonzeroSchema ws[4]) := by
  simp [decodeWords, Nat.not_lt.mpr h, hm, hb, hs]

theorem getElem_of_drop {ws : Array UInt32} {n : Nat} {w : UInt32} {rest : List UInt32}
    (h : ws.toList.drop n = w :: rest) : ∃ hlt : n < ws.size, ws[n] = w := by
  have hlen := congrArg List.length h
  simp at hlen
  have hlt : n < ws.size := by omega
  refine ⟨hlt, ?_⟩
  have := congrArg (·[0]?) h
  simpa [hlt] using this

/-- After any valid prefix `m`, a word with word count zero is refused at its exact offset. -/
theorem decodeWords_zeroWordCount (m : RawModule) (hwf : RawModuleWf m) (w : UInt32)
    (rest : List UInt32) (hw : headerWordCount w = 0) :
    decodeWords (encodeWords m ++ (w :: rest).toArray) =
      .error (.zeroWordCount (encodeWords m).size) := by
  have he : encodeWords m ++ (w :: rest).toArray
      = withHeader m.header (instWords m.insts.toList ++ (w :: rest)) := by
    rw [encodeWords_eq]; apply Array.toList_inj.mp; simp [withHeader]
  have hsize : (encodeWords m).size = 5 + (instWords m.insts.toList).length := by
    rw [encodeWords_eq]; simp [withHeader, encodeHeader]; omega
  rw [he, hsize, decodeWords_withHeader _ _ hwf.bound_pos hwf.schema_eq]
  have key := decodeFrom_instWords _ m.insts.toList (w :: rest)
    (fun i hi => hwf.inst_size i (by simpa using hi)) 5 #[] (drop_withHeader m.header _)
  rw [key.1, decodeFrom]
  obtain ⟨hlt, hget⟩ := getElem_of_drop key.2
  simp [hlt, hget, hw, Except.map]

/-- After any valid prefix `m`, an instruction claiming more words than remain is refused. -/
theorem decodeWords_truncatedInst (m : RawModule) (hwf : RawModuleWf m) (w : UInt32)
    (rest : List UInt32) (hw : rest.length + 1 < headerWordCount w) :
    decodeWords (encodeWords m ++ (w :: rest).toArray) =
      .error (.truncatedInst (encodeWords m).size (headerWordCount w) (rest.length + 1)) := by
  have he : encodeWords m ++ (w :: rest).toArray
      = withHeader m.header (instWords m.insts.toList ++ (w :: rest)) := by
    rw [encodeWords_eq]; apply Array.toList_inj.mp; simp [withHeader]
  have hsize : (encodeWords m).size = 5 + (instWords m.insts.toList).length := by
    rw [encodeWords_eq]; simp [withHeader, encodeHeader]; omega
  rw [he, hsize, decodeWords_withHeader _ _ hwf.bound_pos hwf.schema_eq]
  have key := decodeFrom_instWords _ m.insts.toList (w :: rest)
    (fun i hi => hwf.inst_size i (by simpa using hi)) 5 #[] (drop_withHeader m.header _)
  rw [key.1, decodeFrom]
  obtain ⟨hlt, hget⟩ := getElem_of_drop key.2
  have hlen := congrArg List.length key.2
  simp only [List.length_drop, Array.length_toList, List.length_cons] at hlen
  have hz : headerWordCount w ≠ 0 := by omega
  have hbig : (withHeader m.header (instWords m.insts.toList ++ (w :: rest))).size
      < 5 + (instWords m.insts.toList).length + headerWordCount w := by omega
  simp only [hlt, dite_true, hget, hz, dite_false, hbig, ite_true, Except.map, hlen]

theorem decodeBytes_unalignedSize (bs : ByteArray) (h : bs.size % 4 ≠ 0) :
    decodeBytes bs = .error (.unalignedSize bs.size) := by
  simp [decodeBytes, h]

#leanspv_verify_axioms decodeWords_encodeWords
#leanspv_verify_axioms encodeWords_decodeWords
#leanspv_verify_axioms encodeWords_injective
#leanspv_verify_axioms decodeWords_injective
#leanspv_verify_axioms decodeWords_isOk_iff
#leanspv_verify_axioms encodeBytes_decodeBytes
#leanspv_verify_axioms decodeBytes_encodeBytes
#leanspv_verify_axioms decodeWords_truncatedHeader
#leanspv_verify_axioms decodeWords_badMagic
#leanspv_verify_axioms decodeWords_zeroBound
#leanspv_verify_axioms decodeWords_nonzeroSchema
#leanspv_verify_axioms decodeWords_zeroWordCount
#leanspv_verify_axioms decodeWords_truncatedInst
#leanspv_verify_axioms decodeBytes_unalignedSize

end LeanSpv.Binary
