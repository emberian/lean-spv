import LeanSpv.Verify.FastCompile

/-!
# Views as literals (`LeanSpv.Verify.ViewLiteral`)

`embed_view view words` runs the parser on a binary, writes down what it returns as the definition `view`, and proves
`view_eq : ViewOf words view` by letting the kernel parse the words. What the parser returned here is not trusted: a wrong
`view` has no such proof.
-/

namespace LeanSpv.Verify

open LeanSpv.Core LeanSpv.Grammar LeanSpv.Binary

namespace ViewLiteral

open Lean

def word (w : UInt32) : Expr := mkApp (mkConst ``UInt32.ofNat) (mkRawNatLit w.toNat)

def list (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) ty a r) (mkApp (mkConst ``List.nil [0]) ty)

def array (ty : Expr) (l : List Expr) : Expr := mkApp2 (mkConst ``Array.mk [0]) ty (list ty l)

/-- Constructor `idx` of an enumeration. -/
def ctor (env : Environment) (enum : Name) (idx : Nat) : Expr := match env.find? enum with
  | some (.inductInfo i) => mkConst (i.ctors.getD idx .anonymous)
  | _ => mkConst .anonymous

variable (env : Environment)

def operand (o : Operand) : Expr :=
  mkApp2 (mkConst ``Operand.mk) (ctor env ``OperandKind o.kind.ctorIdx) (list (mkConst ``UInt32) (o.words.map word))

def inst (i : Inst) : Expr :=
  mkApp3 (mkConst ``Inst.mk) (mkApp2 (mkConst ``RawInst.mk) (mkApp (mkConst ``UInt16.ofNat) (mkRawNatLit i.raw.opcode.toNat))
      (array (mkConst ``UInt32) (i.raw.operands.toList.map word)))
    (ctor env ``Opcode i.op.ctorIdx) (array (mkConst ``Operand) (i.operands.toList.map (operand env)))

def insts (l : List Inst) : Expr := list (mkConst ``Inst) (l.map (inst env))

def block (b : BasicBlock) : Expr :=
  mkApp4 (mkConst ``BasicBlock.mk) (insts env b.lead) (inst env b.label) (insts env b.body) (inst env b.terminator)

def function (f : Function) : Expr :=
  mkAppN (mkConst ``Function.mk) #[insts env f.lead, inst env f.header, insts env f.params,
    list (mkConst ``BasicBlock) (f.blocks.map (block env)), insts env f.tail, inst env f.footer]

def view (v : ModuleView) : Expr :=
  mkAppN (mkConst ``ModuleView.mk) #[
    mkAppN (mkConst ``RawHeader.mk) #[word v.header.version, word v.header.generator, word v.header.bound, word v.header.schema],
    insts env v.capabilities, insts env v.extensions, insts env v.extInstImports, inst env v.memoryModel, insts env v.entryPoints,
    insts env v.executionModes, insts env v.sources, insts env v.names, insts env v.processed, insts env v.annotations,
    insts env v.globals, list (mkConst ``Function) (v.functions.map (function env)), insts env v.trailing]

end ViewLiteral

open Lean Elab Command Term in
/-- `embed_view view words` defines `view : ModuleView` and proves `view_eq : ViewOf words view`. -/
elab "embed_view " n:ident ws:ident : command => liftTermElabM do
  let ws ← realizeGlobalConstNoOverloadWithInfo ws
  let words ← unsafe evalConst (Array UInt32) ws
  let some (_, v) := viewList words.toList | throwError "the words do not parse"
  let name := (← getCurrNamespace) ++ n.getId
  let value := ShareCommon.shareCommon' (ViewLiteral.view (← getEnv) v)
  addDecl (.defnDecl { name, levelParams := [], type := mkConst ``ModuleView, value, hints := .abbrev, safety := .safe })
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``ModuleView)
  addDecl (.thmDecl {
    name := name.appendAfter "_eq", levelParams := [], type := mkApp2 (mkConst ``ViewOf) (mkConst ws) (mkConst name)
    value := mkApp2 (mkConst ``Eq.refl [1]) opt (mkApp2 (mkConst ``Option.some [0]) (mkConst ``ModuleView) (mkConst name)) })

end LeanSpv.Verify
