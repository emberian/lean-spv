import LeanSpv.Sbpf.Lower

/-!
# Structured statements as sBPF programs (`LeanSpv.Sbpf.Structured`)

`SbpfStmt.toProg` lays out sequences, conditionals and loops as basic blocks with the merge
annotations SPIR-V asks for.
-/

namespace LeanSpv.Sbpf

open LeanSpv.Core (Id)

inductive SbpfStmt where
  | code (is : List SbpfInsn)
  | seq (a b : SbpfStmt)
  | ite (c : SbpfCond) (dst : SbpfReg) (src : SbpfSrc) (a b : SbpfStmt)
  | loop (c : SbpfCond) (dst : SbpfReg) (src : SbpfSrc) (body : SbpfStmt)
  deriving Repr, Inhabited

/-- Blocks of a statement that starts at label `l` and continues at `next`; `n` is the first unused
label. Returns the next unused label. -/
def SbpfStmt.blocks : SbpfStmt → (l next : Id) → (n : Id) → List SbpfBlock × Id
  | .code is, l, next, n => ([{ label := l, body := is, term := .jmp next }], n)
  | .seq a b, l, next, n =>
    let (xs, n₁) := a.blocks l n (n + 1)
    let (ys, n₂) := b.blocks n next n₁
    (xs ++ ys, n₂)
  | .ite c d s a b, l, next, n =>
    let (xs, n₁) := a.blocks n (n + 2) (n + 3)
    let (ys, n₂) := b.blocks (n + 1) (n + 2) n₁
    ({ label := l, merge := .selectionMerge (n + 2), term := .br c d s n (n + 1) } :: (xs ++ ys ++
      [{ label := n + 2, term := .jmp next }]), n₂)
  | .loop c d s body, l, next, n =>
    let (xs, n₁) := body.blocks (n + 1) (n + 2) (n + 4)
    ([{ label := l, term := .jmp n },
      { label := n, merge := .loopMerge (n + 3) (n + 2), term := .br c d s (n + 1) (n + 3) }] ++ xs ++
      [{ label := n + 2, term := .jmp n }, { label := n + 3, term := .jmp next }], n₁)

def SbpfStmt.toProg (s : SbpfStmt) (memWords : Nat) : SbpfCfgProg :=
  { blocks := (s.blocks 1 2 3).1 ++ [{ label := 2, term := .exit }], memWords }

end LeanSpv.Sbpf
