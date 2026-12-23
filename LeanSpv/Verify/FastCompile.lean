import LeanSpv.Verify.KernelSound

/-!
# Evaluating `compile` on long binaries (`LeanSpv.Verify.FastCompile`)

The decoder reads its input by position and collects instructions in an array. In the kernel both are lists, so the
work grows with the square of the length. The parser of operands and the split into functions and blocks recurse on a
length, for which the kernel has to evaluate a proof at every step. `viewList` does the same in one pass over lists, by
recursion on a number.

The kernel also keeps all it has computed until a proof ends, and forgets it then. So the parsed view is written down as a
definition (`embed_view`, in `LeanSpv.Verify.ViewLiteral`), one proof says that the words parse to it (`ViewOf`), and each
part of the validator has a proof of its own about it (`Checked`). `compilesTo_view` puts them together.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary LeanSpv.Cfg LeanSpv.Simt LeanSpv.Lift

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

/-- `parseOperandsFrom` with fuel. -/
def parseList (width : Nat) : Nat → List OperandSpec → List UInt32 → Option (List Operand)
  | _, specs, [] => match specs.find? (·.quant = .one) with
    | some _ => none
    | none => some []
  | _, [], _ :: _ => none
  | 0, _ :: _, _ :: _ => none
  | fuel + 1, s :: specs, w :: ws =>
    let (k, more) := splitKind s.kind
    match scanOperand width k w ws with
    | .error _ => none
    | .ok (n, params) =>
      match parseList width fuel (params ++ more.map (⟨·, .one, s.name⟩) ++ if s.quant = .many then s :: specs else specs) (ws.drop n) with
      | none => none
      | some ops => some (⟨k, w :: ws.take n⟩ :: ops)

theorem parseList_spec {width : Nat} : ∀ {fuel : Nat} {specs : List OperandSpec} {ws : List UInt32} {ops : List Operand},
    parseList width fuel specs ws = some ops → ∀ acc : Array Operand, parseOperandsFrom width specs ws acc = .ok (acc ++ ops.toArray) := by
  have nil : ∀ {fuel : Nat} {specs : List OperandSpec} {ops : List Operand}, parseList width fuel specs [] = some ops →
      ∀ acc : Array Operand, parseOperandsFrom width specs [] acc = .ok (acc ++ ops.toArray) := by
    intro fuel specs ops h acc
    unfold parseList at h
    unfold parseOperandsFrom
    cases hf : specs.find? (·.quant = .one) with
    | some s => rw [hf] at h; cases h
    | none => rw [hf] at h; cases h; simp
  intro fuel
  induction fuel with
  | zero =>
    intro specs ws ops h acc
    cases ws with
    | nil => exact nil h acc
    | cons => cases specs <;> cases h
  | succ fuel ih =>
    intro specs ws ops h acc
    cases ws with
    | nil => exact nil h acc
    | cons w ws =>
      cases specs with
      | nil => cases h
      | cons s specs =>
        simp only [parseList] at h
        unfold parseOperandsFrom
        dsimp only
        split at h
        · cases h
        · rename_i n params h1
          split at h
          · cases h
          · rename_i ops' h2
            cases h
            simp only [h1]
            rw [ih h2]
            simp

/-- `typeInst` with `parseList`. -/
def typeFast (env : WidthEnv) (i : RawInst) : Option Inst := match Opcode.ofWord? i.opcode with
  | none => none
  | some o => match env.width? o i.operands with
    | none => none
    | some width => match parseList width i.operands.size o.operands i.operands.toList with
      | none => none
      | some ops => some ⟨i, o, ops.toArray⟩

theorem typeFast_spec {env : WidthEnv} {i : RawInst} {j : Inst} (h : typeFast env i = some j) : typeInst env i = .ok j := by
  unfold typeFast at h
  unfold typeInst
  split at h
  · cases h
  rename_i o h1
  split at h
  · cases h
  rename_i width h2
  split at h
  · cases h
  rename_i ops h3
  cases h
  have h4 : parseOperandsFrom width o.operands i.operands.toList #[] = .ok ops.toArray := (parseList_spec h3 #[]).trans (by simp)
  simp only [h1, h2, h4]

/-- `typeInsts` on lists. -/
def typeList (env : WidthEnv) : List RawInst → Option (List Inst)
  | [] => some []
  | i :: is => match typeFast env i with
    | none => none
    | some j => match typeList env is with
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
    simp only [typeInstsFrom, typeFast_spec h1, typeList_spec h2]
    simp

theorem onOp_eq {α : Type} (f : Opcode → α) : onOp f = fun i => f i.op := rfl

/-- `splitBlocks` with fuel. -/
def splitBlocksList : Nat → List Inst → Option (List BasicBlock × List Inst × Inst × List Inst)
  | 0, _ => none
  | fuel + 1, is => match is.dropWhile (onOp isLine) with
    | [] => none
    | i :: rest =>
      if onOp (· == .OpFunctionEnd) i then some ([], is.takeWhile (onOp isLine), i, rest)
      else if onOp (· == .OpLabel) i then
        let inBody := onOp fun o => !isTerminator o && !isBoundary o && !isModuleOnly o
        match rest.dropWhile inBody with
        | [] => none
        | t :: rest' =>
          if isTerminator t.op then match splitBlocksList fuel rest' with
            | none => none
            | some (bs, r) => some (⟨is.takeWhile (onOp isLine), i, rest.takeWhile inBody, t⟩ :: bs, r)
          else none
      else none

theorem splitBlocksList_spec : ∀ {fuel : Nat} {is : List Inst} {bs : List BasicBlock} {tail rest : List Inst} {footer : Inst},
    splitBlocksList fuel is = some (bs, tail, footer, rest) → ∀ acc : Array BasicBlock, splitBlocks is acc = .ok (acc ++ bs.toArray, tail, footer, rest)
  | 0, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, is, bs, tail, rest, footer, h, acc => by
    simp only [splitBlocksList, onOp_eq, beq_iff_eq] at h
    unfold splitBlocks
    split at h
    · cases h
    rename_i i r hd
    split
    · rename_i hd'; rw [hd] at hd'; cases hd'
    rename_i i' r' hd'
    rw [hd] at hd'; cases hd'
    split at h
    · rename_i he; rw [ite_eq_left he]; cases h; simp
    · rename_i he
      rw [ite_eq_right he]
      split at h
      · rename_i hl
        rw [ite_eq_left hl]
        dsimp only
        split at h
        · cases h
        rename_i t r'' hb
        split
        · rename_i hb'; rw [hb] at hb'; cases hb'
        rename_i t' s' hb'
        rw [hb] at hb'; cases hb'
        by_cases ht : isTerminator t.op = true
        · rw [ite_eq_left ht] at h ⊢
          split at h
          · cases h
          rename_i bs' x hr
          cases h
          rw [splitBlocksList_spec hr]
          simp
        · rw [ite_eq_right ht] at h; cases h
      · cases h

/-- `splitFunctions` with fuel; the second fuel is for the blocks. -/
def splitFunctionsList (n : Nat) : Nat → List Inst → Option (List Function × List Inst)
  | 0, _ => none
  | fuel + 1, is => match is.dropWhile (onOp fun o => isLine o || isExtInst o) with
    | [] => some ([], is)
    | i :: rest =>
      if onOp (· == .OpFunction) i then match splitBlocksList n (rest.dropWhile (onOp fun o => o == .OpFunctionParameter || isLine o)) with
        | none => none
        | some (blocks, tail, footer, rest') => match splitFunctionsList n fuel rest' with
          | none => none
          | some (fs, r) => some (⟨is.takeWhile (onOp fun o => isLine o || isExtInst o), i, rest.takeWhile (onOp fun o => o == .OpFunctionParameter || isLine o), blocks, tail, footer⟩ :: fs, r)
      else none

theorem splitFunctionsList_spec {n : Nat} : ∀ {fuel : Nat} {is : List Inst} {fs : List Function} {trailing : List Inst},
    splitFunctionsList n fuel is = some (fs, trailing) → ∀ acc : Array Function, splitFunctions is acc = .ok (acc ++ fs.toArray, trailing)
  | 0, _, _, _, h, _ => by cases h
  | fuel + 1, is, fs, trailing, h, acc => by
    simp only [splitFunctionsList, onOp_eq, beq_iff_eq, show (fun i : Inst => isLine i.op || isExtInst i.op) = betweenFunctions from rfl,
      show (fun i : Inst => i.op == .OpFunctionParameter || isLine i.op) = inParams from rfl] at h
    unfold splitFunctions
    split at h
    · rename_i hd
      cases h
      split
      · simp
      · rename_i hd'; rw [hd] at hd'; cases hd'
    rename_i i r hd
    split
    · rename_i hd'; rw [hd] at hd'; cases hd'
    rename_i i' r' hd'
    rw [hd] at hd'; cases hd'
    split at h
    · rename_i hf
      rw [ite_eq_left hf]
      split at h
      · cases h
      rename_i blocks tail footer rest' hb
      have hb' := splitBlocksList_spec hb #[]
      split
      · rename_i hx; rw [hb'] at hx; cases hx
      rename_i b2 t2 f2 r2 hx
      rw [hb'] at hx; cases hx
      split at h
      · cases h
      rename_i fs' x hr
      cases h
      rw [splitFunctionsList_spec hr]
      simp
    · cases h

/-- `section_` with `onOp`. -/
def sectionList (p : Opcode → Bool) (is : List Inst) : List Inst × List Inst := (is.takeWhile (onOp p), is.dropWhile (onOp p))

theorem sectionList_eq : sectionList = section_ := rfl

/-- `splitModule` with `splitFunctionsList`. -/
def splitList (header : RawHeader) (is : List Inst) : Option ModuleView :=
  let caps := sectionList isCapability is
  let exts := sectionList isExtension caps.2
  let imports := sectionList (· == .OpExtInstImport) exts.2
  match imports.2 with
  | [] => none
  | mm :: rest =>
    if mm.op ≠ .OpMemoryModel then none
    else
      let entries := sectionList isEntryPoint rest
      let modes := sectionList isExecutionMode entries.2
      let sources := sectionList isSource modes.2
      let names := sectionList isName sources.2
      let processed := sectionList (· == .OpModuleProcessed) names.2
      let annotations := sectionList isAnnotation processed.2
      let globals := sectionList isGlobal annotations.2
      match splitFunctionsList is.length is.length globals.2 with
      | none => none
      | some (functions, trailing) =>
        some ⟨header, caps.1, exts.1, imports.1, mm, entries.1, modes.1, sources.1, names.1,
          processed.1, annotations.1, globals.1, functions, trailing⟩

theorem splitList_spec {header : RawHeader} {is : List Inst} {v : ModuleView} (h : splitList header is = some v) : splitModule header is = .ok v := by
  unfold splitList at h
  simp only [sectionList_eq] at h
  unfold splitModule
  dsimp only
  split at h
  · cases h
  rename_i mm rest hm
  simp only [hm]
  split at h
  · cases h
  rename_i hop
  rw [ite_eq_right hop]
  split at h
  · cases h
  rename_i fs trailing hf
  cases h
  rw [splitFunctionsList_spec hf]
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
        | some js => match splitList ⟨version, generator, bound, schema⟩ js with
          | none => none
          | some v => some (⟨⟨version, generator, bound, schema⟩, is.toArray⟩, v)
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
        simp only [validate, ht, splitList_spec h3, hv]
    · cases h
  · cases h

/-- Has a check passed? -/
def passed {ε : Type} : Except ε Unit → Bool
  | .ok () => true
  | .error _ => false

theorem passed_ok {ε : Type} : ∀ {x : Except ε Unit}, passed x = true → x = .ok ()
  | .ok (), _ => rfl
  | .error _, h => by cases h

/-- The words parse to `v`. -/
def ViewOf (ws : Array UInt32) (v : ModuleView) : Prop := (viewList ws.toList).map (·.2) = some v

/-- `v` passes the checks of `validateVulkanComplete`, part by part. -/
structure Checked (v : ModuleView) : Prop where
  ids        : (passed (checkVersion v.header.version) && passed (checkIds v.header.bound v.flatten) && passed (checkWidthOrder v.flatten {})) = true
  blocks     : (passed (checkAll checkFunction v.functions) && passed (checkVariables v) && passed (checkDeclarations v.functions)) = true
  caps       : passed (checkAll (checkCapabilities v.enabling) v.flatten) = true
  entries    : (passed (checkEntryPoints v) && passed (checkExtInsts v) && vulkanOk v) = true
  structured : passed (checkSsaAndCfg v) = true
  typed      : passed (checkTyping (.ofView v) v) = true
  interface  : passed (checkInterface (.ofView v) v) = true

theorem validate_of_checked {m : RawModule} {v : ModuleView} (h : checkView v = .ok () → validate m = .ok v) (c : Checked v) :
    validateVulkanComplete m = .ok ⟨m, v, .ofView v⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := c
  simp only [Bool.and_eq_true] at h1 h2 h4
  have hv : checkView v = .ok () := by
    simp only [checkView, seq_ok]
    exact ⟨passed_ok h1.1.1, passed_ok h1.1.2, passed_ok h1.2, passed_ok h2.1.1, passed_ok h3, passed_ok h2.1.2, passed_ok h2.2,
      passed_ok h4.1.1, passed_ok h4.1.2⟩
  unfold validateVulkanComplete
  rw [validateVulkan_of (h hv) h4.2]
  simp only [passed_ok h5, passed_ok h6, passed_ok h7]

/-- Words with a checked view are a valid module. -/
theorem valid_of_view {ws : Array UInt32} {v : ModuleView} (hv : ViewOf ws v) (hc : Checked v) :
    ∃ m, decodeWords ws = .ok m ∧ validateVulkanComplete m = .ok ⟨m, v, .ofView v⟩ ∧ ValidVulkanComplete m v := by
  simp only [ViewOf, Option.map_eq_some_iff] at hv
  obtain ⟨⟨m, v'⟩, h1, rfl⟩ := hv
  obtain ⟨h2, h3⟩ := viewList_spec h1
  have h4 := validate_of_checked h3 hc
  exact ⟨m, h2, h4, (validateVulkanComplete_sound h4).2.2⟩

/-- **Words with a checked view compile**, to what the lifter makes of the view. -/
theorem compile_of_view {ws : Array UInt32} {v : ModuleView} {k : LiftedKernel} (hv : ViewOf ws v) (hc : Checked v)
    (hk : lift v = .ok k) : ∃ m, compile ws = some ⟨m, v, k⟩ := by
  simp only [ViewOf, Option.map_eq_some_iff] at hv
  obtain ⟨⟨m, v'⟩, h1, rfl⟩ := hv
  obtain ⟨h2, h3⟩ := viewList_spec h1
  exact ⟨m, by simp [compile, h2, validate_of_checked h3 hc, hk, Except.toOption]⟩

/-- Does the view lift to a kernel with `q`? -/
def liftsTo (q : LiftedKernel → Bool) (v : ModuleView) : Bool := match lift v with
  | .ok k => q k
  | .error _ => false

theorem liftsTo_ok {q : LiftedKernel → Bool} {v : ModuleView} (h : liftsTo q v = true) : ∃ k, lift v = .ok k ∧ q k = true := by
  unfold liftsTo at h
  split at h
  · rename_i k hk; exact ⟨k, hk, h⟩
  · cases h

theorem compilesTo_view {ws : Array UInt32} {v : ModuleView} {e : Entry} (hv : ViewOf ws v) (hc : Checked v)
    (h : liftsTo (fun k => decide (k.entry = e)) v = true) : CompilesTo ws e := by
  obtain ⟨k, h1, h2⟩ := liftsTo_ok h
  obtain ⟨m, h3⟩ := compile_of_view hv hc h1
  exact ⟨_, compile_ok h3, of_decide_eq_true h2⟩

#leanspv_verify_axioms valid_of_view
#leanspv_verify_axioms compile_of_view
#leanspv_verify_axioms compilesTo_view

end LeanSpv.Verify
