import LeanSpv.Cfg.StructuredCfg
import LeanSpv.Cfg.Solve

/-!
# The checker of structured control flow (`LeanSpv.Cfg.FastCfg`)

`checkStructuredCfgFast` decides `StructurallyValid`. Blocks are numbered in the order of the module, and a set of blocks
is one number (`Core.Bits`). Three systems of set equations (`Cfg.Solve`) give each block the blocks that dominate it,
the headers whose merge block or continue target dominates it, the loops whose back edge post-dominates it, and what it
reaches along forward edges. From these come the constructs around each block (`Facts.sig`), and every rule is then a
test on one block, one edge or one switch, with a few operations on sets.

With `B` blocks and `E` edges the work is about `(B + E)` set operations times the depth to which constructs are nested,
each on numbers of `4 B` bits.
-/

namespace LeanSpv.Cfg

open LeanSpv.Core LeanSpv.Core.Bits

variable {ι : Type}

/-- A block with its number, and its neighbours by number. -/
structure Node where
  pos    : Nat
  /-- Branch targets in operand order. -/
  succ   : List Nat
  ids    : List Id
  merge  : Option Nat
  cont   : Option Nat
  switch : Bool

namespace Node

def structSucc (x : Node) : List Nat := x.succ ++ x.merge.toList ++ x.cont.toList

/-- The branch targets that are not the merge block. -/
def cases (x : Node) : List Nat := x.succ.filter fun t => x.merge != some t

end Node

/-- The number of each label. -/
def positions (g : Fn ι) : IdMap Nat := .ofList g.labels.zipIdx

def posOf (g : Fn ι) (m : IdMap Nat) (a : Id) : Nat := match m.get? a with
  | some i => i
  | none => g.blocks.length

def MergeAnn.merge? : MergeAnn → Option Id
  | .none => .none
  | .selectionMerge m => some m
  | .loopMerge m _ => some m

def MergeAnn.cont? : MergeAnn → Option Id
  | .loopMerge _ c => some c
  | _ => .none

def Term.isSwitch : Term → Bool
  | .switch .. => true
  | _ => false

def mkNode (p : Id → Nat) (b : Block ι) : Node where
  pos := p b.label
  succ := b.term.succs.map p
  ids := b.term.succs
  merge := b.merge.merge?.map p
  cont := b.merge.cont?.map p
  switch := b.term.isSwitch

/-- Part `k` of a number made of parts of `w` bits. -/
def part (w k r : Nat) : Nat := (r >>> (k * w)) &&& below w

/-- Is `s` empty? -/
def none? (s : Nat) : Bool := s == 0

/-- The elements of `s` that satisfy `f`. -/
def keepIf (f : Nat → Bool) (s : Nat) : Nat := orAll (fun i => if f i then bit i else 0) (elems s) 0

/-- The union of the four parts of a set of constructs: their headers. -/
def heads (w r : Nat) : Nat := part w 0 r ||| part w 1 r ||| part w 2 r ||| part w 3 r

/-- All constructs with a header in `s`. -/
def spread (w s : Nat) : Nat := s ||| s <<< w ||| s <<< (2 * w) ||| s <<< (3 * w)

/-- The elements `h` of `s` such that no other element is inside `h`; `sig i` are the `h` that `i` is inside of. -/
def innermost (sig : Nat → Nat) (s : Nat) : Nat := diff s (orAll (fun i => diff (sig i) (bit i)) (elems s) 0)

/-- What the rules read. Sets of blocks unless said otherwise; tables are by the number of a block. -/
structure Facts where
  /-- One more than the number of blocks. -/
  w        : Nat
  nodes    : List Node
  succ     : Trie (List Nat)
  /-- Sources of the edges to a block, headers with this merge block, with this continue target. -/
  preds    : Trie Nat
  mergeInv : Trie Nat
  contInv  : Trie Nat
  contOf   : Trie Nat
  /-- Part 0: the dominators, and number `w - 1` for an unreachable block. Parts 1 and 2: headers whose merge block or
  whose continue target dominates the block. -/
  dom      : Trie Nat
  reach    : Nat
  loops    : Nat
  sels     : Nat
  switches : Nat
  headers  : Nat
  conts    : Nat
  cases    : Nat
  /-- The switches of which a block is a case. -/
  owners   : Trie Nat
  /-- The sources of the back edges to a loop header. -/
  backs    : Nat → List Nat
  /-- Loops whose back edge comes from a block that post-dominates the block. -/
  post     : Trie Nat
  /-- The constructs a block is in: loop, selection, continue and case constructs in parts 0 to 3. -/
  sig      : Trie Nat
  /-- For each construct that is not empty, those that include it. -/
  above    : Trie Nat
  /-- The headers of constructs around a block, or around a construct that it heads. -/
  outer    : Trie Nat
  inner    : Trie Nat

namespace Facts

def full (w k : Nat) : Nat := below (k * w)

/-- What `x` holds in the equations of dominance: itself, and in parts 1 and 2 the headers with this merge block or
continue target. -/
def holds (w : Nat) (mergeInv contInv : Trie Nat) (x : Nat) : Nat :=
  bit x ||| at0 mergeInv x <<< w ||| at0 contInv x <<< (2 * w)

/-- Equations of dominance: a block is dominated by itself and by what dominates all its structural predecessors. -/
def domEqns (w entry : Nat) (nodes : List Node) (spreds mergeInv contInv : Trie Nat) : List Eqn :=
  nodes.map fun x =>
    let own := holds w mergeInv contInv x.pos
    { key := x.pos, nbrs := elems (at0 spreds x.pos), keep := if x.pos = entry then own else full w 3, hold := own }

/-- Equations of post-dominance by the sources `latch` of back edges, and of not reaching them (part 1). Here
the last blocks come first, since a set depends on those of the successors. -/
def postEqns (w : Nat) (nodes : List Node) (latch : Trie Nat) : List Eqn :=
  nodes.reverse.map fun x =>
    let own := at0 latch x.pos
    { key := x.pos, nbrs := x.structSucc, keep := (if x.succ.isEmpty then own else below w) ||| diff (below w) own <<< w, hold := own }

/-- Equations of not reaching a block along the edges `next`. -/
def awayEqns (w : Nat) (nodes : List Node) (next : Node → List Nat) : List Eqn :=
  nodes.reverse.map fun x => { key := x.pos, nbrs := next x, keep := diff (below w) (bit x.pos), hold := 0 }

/-- For each block the set of the blocks `x` that have it in `f x`. -/
def inverse (nodes : List Node) (f : Node → List Nat) : Trie Nat := gather (nodes.flatMap fun x => (f x).map (·, bit x.pos))

/-- The blocks that satisfy `f`. -/
def select (nodes : List Node) (f : Node → Bool) : Nat := orAll (fun x => if f x then bit x.pos else 0) nodes 0

/-- The images of the elements of `s`. -/
def image (f : Nat → Nat) (s : Nat) : Nat := orAll (fun i => bit (f i)) (elems s) 0

/-- The constructs around a reachable block with dominators `r` and post-dominating back edges `q`: those of the headers
that dominate it while their merge blocks do not. A continue construct reaches from the continue target to the back
edge, and is no part of the loop constructs with that target. -/
def around (w loops sels cases : Nat) (contOf contInv owners : Trie Nat) (r q : Nat) : Nat :=
  let d := part w 0 r
  let m := part w 1 r
  let latched := part w 2 r &&& loops &&& diff (part w 0 q) (part w 1 q)
  let loop := diff (diff (d &&& loops) m) (orAll (fun h => at0 contInv (at0 contOf h)) (elems latched) 0)
  let sel := diff (d &&& sels) m
  let cont := image (at0 contOf) latched
  let case_ := keepIf (fun t => !none? (diff (at0 owners t) m)) (d &&& cases)
  loop ||| sel <<< w ||| cont <<< (2 * w) ||| case_ <<< (3 * w)

/-- For each construct the intersection of the sets `sig` of its blocks. -/
def common (sig : Nat → Nat) : List Nat → Trie Nat → Trie Nat
  | [], t => t
  | x :: xs, t => common sig xs ((elems (sig x)).foldl (fun t k => match t.get? k with
      | none => set t k (sig x)
      | some r => force (r &&& sig x) (set t k)) t)

/-- The headers of the constructs that `above` gives for the constructs headed by `x`. -/
def aroundHeader (w : Nat) (above : Trie Nat) (x : Nat) : Nat :=
  orAll (fun k => match above.get? (k * w + x) with | some r => heads w r | none => 0) [0, 1, 2, 3] 0

/-- The facts about a graph with `n` blocks. -/
def build (n entry : Nat) (nodes : List Node) : Facts :=
  let w := n + 1
  let preds := inverse nodes (·.succ)
  let mergeInv := inverse nodes (·.merge.toList)
  let contInv := inverse nodes (·.cont.toList)
  let contOf := table (·.pos) (·.cont.getD n) nodes
  let dom := Solve.solve n (3 * w) (domEqns w entry nodes (inverse nodes (·.structSucc)) mergeInv contInv)
  let reach := select nodes fun x => !(at0 dom x.pos).testBit n
  let loops := select nodes (·.cont.isSome) &&& reach
  let headers := select nodes (·.merge.isSome) &&& reach
  let switches := select nodes (·.switch) &&& reach
  let sels := diff headers loops
  let conts := image (at0 contOf) loops
  let owners := inverse (nodes.filter fun x => switches.testBit x.pos) (·.cases)
  let cases := select nodes fun x => !none? (at0 owners x.pos)
  let backs (h : Nat) := (elems (at0 preds h &&& reach)).filter fun e => (at0 dom e).testBit h
  let latch := gather ((elems loops).filterMap fun h => (backs h).head?.map (·, bit h))
  let post := Solve.solve n (2 * w) (postEqns w nodes latch)
  let sig := table (·.pos) (fun x => if reach.testBit x.pos then
    force (around w loops sels cases contOf contInv owners (at0 dom x.pos) (at0 post x.pos)) id else 0) nodes
  let above := common (at0 sig) (nodes.map (·.pos)) .leaf
  let constructHeaders := (headers ||| conts ||| cases) &&& reach
  let outer := table (·.pos) (fun x => if constructHeaders.testBit x.pos then aroundHeader w above x.pos
    else heads w (at0 sig x.pos)) nodes
  let inner := table (·.pos) (fun x => innermost (at0 outer) (at0 outer x.pos &&& constructHeaders)) nodes
  { w, nodes, succ := table (·.pos) (·.succ) nodes, preds, mergeInv, contInv, contOf, dom, reach, loops, sels, switches,
    headers, conts, cases, owners, backs, post, sig, above, outer, inner }

def make (g : Fn ι) (p : Id → Nat) : Facts := build g.blocks.length (p g.entry) (g.blocks.map (mkNode p))

/-! ## The rules -/

variable (F : Facts)

/-- `a` dominates the reachable block `b`. -/
def sdom (a b : Nat) : Bool := F.reach.testBit b && (at0 F.dom b).testBit a
/-- The loops whose back edge comes from a block that post-dominates `b`. -/
def spdom (h b : Nat) : Bool := (at0 F.post b).testBit h && !(at0 F.post b).testBit (F.w + h)

def loopSig (b : Nat) : Nat := part F.w 0 (at0 F.sig b)
def selSig (b : Nat) : Nat := part F.w 1 (at0 F.sig b)
def contSig (b : Nat) : Nat := part F.w 2 (at0 F.sig b)
def caseSig (b : Nat) : Nat := part F.w 3 (at0 F.sig b)

def innerLoop (b : Nat) : Nat := innermost F.loopSig (F.loopSig b)
def innerCont (b : Nat) : Nat := innermost F.contSig (F.contSig b)
def innerSwitch (b : Nat) : Nat := innermost F.selSig (F.selSig b &&& F.switches)

/-- Every construct with a header in `hs` that contains `b` contains `x`. -/
def inInner (hs b x : Nat) : Bool := !none? hs && none? (diff (at0 F.sig b) (at0 F.sig x) &&& spread F.w hs)

def exitEdge (b x : Nat) : Bool :=
  let hs := at0 F.inner b
  !none? hs && !F.inInner hs b x

/-- Headers whose merge block `x` branches to. -/
def mergeOut (x : Node) : Nat := orAll (at0 F.mergeInv) x.succ 0
def contOut (x : Node) : Nat := orAll (at0 F.contInv) x.succ 0

/-- The reachable blocks in `s`. -/
def forIn (s : Nat) (f : Node → Bool) : Bool := F.nodes.all fun x => !s.testBit x.pos || f x

def edges (s t : Nat → Bool) (p : Id → Nat) : List Id :=
  (F.nodes.filter fun x => F.reach.testBit x.pos && s x.pos).flatMap fun x => (x.ids.eraseDups).filter (t ∘ p)

def caseBranches (t u : Nat) : Bool := (elems (at0 F.preds u)).any fun a => (F.caseSig a).testBit t

def allowedExit (a b : Nat) : Bool :=
  let hs := at0 F.inner a
  let ls := F.innerLoop a
  let ic := F.innerCont a
  let is := F.innerSwitch a
  let back := keepIf (fun l => F.sdom l a) (orAll bit ((F.succ.get? a).getD []) 0 &&& F.loops)
  let merges := at0 F.mergeInv b
  let allConts := none? (diff hs F.conts)
  let loopInCont := none? ic || (elems ls).any fun l => !none? (F.contSig l &&& ic)
  !none? (hs &&& merges) ||
  (allConts && (elems (back &&& merges)).any fun l => hs.testBit (at0 F.contOf l)) ||
  (allConts && back.testBit b && ic.testBit (at0 F.contOf b)) ||
  (none? back && loopInCont && !none? (ls &&& (merges ||| at0 F.contInv b))) ||
  ((none? ic || (elems is).any fun s => !none? (F.contSig s &&& ic)) &&
    (none? ls || (elems is).any fun s => !none? (F.loopSig s &&& ls)) && !none? (is &&& merges))

def caseFallthrough (a b : Nat) : Bool :=
  let ha := at0 F.inner a
  let hb := at0 F.inner b
  let sources (hs : Nat) := orAll (at0 F.preds) (elems hs) 0 &&& F.switches
  !none? (sources ha &&& sources hb) &&
    !((elems (ha &&& (F.headers ||| F.conts))).any fun h => F.inInner (at0 F.inner h) h a)

/-! One definition for each rule, named as in `Rules.AllIn`. -/

def uniqueMerge : Bool := F.nodes.all fun x => match elems (at0 F.mergeInv x.pos &&& F.headers) with
  | [] | [_] => true
  | _ => false

def headerDomMerge : Bool := F.forIn F.headers fun x => x.merge.all fun m => x.pos != m && F.sdom x.pos m

def backEdgesToLoop : Bool := F.forIn F.reach fun x => x.succ.all fun b => !F.sdom b x.pos || F.loops.testBit b

/-- Parallel edges count separately. -/
def oneBackEdge : Bool := (elems F.loops).all fun h => match F.backs h with
  | [e] => ((F.succ.get? e).getD []).count h == 1
  | _ => false

def loopDomCont : Bool := F.forIn F.loops fun x => x.cont.all (F.sdom x.pos)

def contDomBack : Bool := F.forIn F.loops fun x => x.cont.all fun c => (F.backs x.pos).all (F.sdom c)

def backPostDomCont : Bool := F.forIn F.loops fun x => (F.backs x.pos).isEmpty || x.cont.all (F.spdom x.pos)

/-- Every construct around a header is around its merge block, except the constructs that belong to the header. -/
def containsHeader : Bool := F.forIn F.headers fun x => x.merge.all fun m =>
  none? (diff (at0 F.sig x.pos) (at0 F.sig m ||| (bit x.pos ||| bit x.pos <<< F.w |||
    (match x.cont with | some c => bit c | none => 0) <<< (2 * F.w))))

/-- No edge from `x` leads to the merge block (continue target) of a loop around its innermost loop. -/
def breaks (out : Node → Nat) : Bool := F.forIn F.reach fun x =>
  let o := out x &&& F.loops
  none? o || (elems (F.innerLoop x.pos)).all fun l => none? (diff (F.loopSig l) (bit l) &&& o)

def validBreak : Bool := F.breaks F.mergeOut
def validContinue : Bool := F.breaks F.contOut

def validOuterSwitch : Bool := F.forIn F.reach fun x =>
  let o := F.mergeOut x &&& F.switches
  none? o || (elems (F.selSig x.pos &&& F.switches)).all fun s =>
    none? (diff (F.innerSwitch x.pos) (bit s)) || none? (diff (F.selSig s) (bit s) &&& o)

/-- Has the switch `s` a case construct that includes the loop construct of `h`? -/
def inCaseOf (h : Nat) (s : Node) : Bool := F.switches.testBit s.pos && s.cases.any fun t => match F.above.get? h with
  | some r => r.testBit (3 * F.w + t)
  | none => true

/-- The switches around those switches. -/
def aroundCases (h : Nat) : Nat :=
  orAll (fun s => if F.inCaseOf h s then diff (F.selSig s.pos &&& F.switches) (bit s.pos) else 0) F.nodes 0

def invalidOuterSwitch : Bool := none? F.switches ||
  let t := table id F.aroundCases (elems F.loops)
  F.forIn F.reach fun x =>
    let o := F.mergeOut x
    none? o || (elems (F.loopSig x.pos)).all fun h => none? (at0 t h &&& o)

def noBranchBetweenCases : Bool := F.forIn F.reach fun x => x.succ.all fun b =>
  let out := diff (F.caseSig x.pos) (F.caseSig b)
  let into := diff (F.caseSig b) (F.caseSig x.pos)
  none? out || none? into || (elems out).all fun t => (elems into).all fun u =>
    (elems (at0 F.owners t)).all fun s => none? (diff (at0 F.owners u) (bit s))

/-- An edge enters a construct at its header only. -/
def branchesBetween : Bool := F.forIn F.reach fun x => x.succ.all fun b =>
  none? (diff (at0 F.sig b) (at0 F.sig x.pos ||| spread F.w (bit b)))

def switchDomCases : Bool := F.forIn F.switches fun s => s.cases.all (F.sdom s.pos)

def caseOut (p : Id → Nat) : Bool := F.forIn F.switches fun s => s.cases.all fun t =>
  (F.edges (fun a => (F.caseSig a).testBit t) (fun b => (F.selSig b).testBit s.pos && b != s.pos && !(F.caseSig b).testBit t) p).length ≤ 1

def caseIn (p : Id → Nat) : Bool := F.forIn F.switches fun s => s.cases.all fun t =>
  (F.edges (fun a => (F.selSig a).testBit s.pos && a != s.pos && !(F.caseSig a).testBit t) (fun b => (F.caseSig b).testBit t) p).length ≤ 1

/-- Is the case construct of `t` not empty? -/
def someCase (t : Nat) : Bool := (F.above.get? (3 * F.w + t)).isSome

def switchOrder (p : Id → Nat) : Bool := F.forIn F.switches fun s => match s.ids with
  | [] => true
  | dflt :: tl =>
    (tl.all fun t => tl.all fun u => t == u || !(F.someCase (p t) && F.someCase (p u) &&
      (F.caseBranches (p t) (p u) || (F.caseBranches (p t) (p dflt) && !tl.contains dflt && F.caseBranches (p dflt) (p u)))) ||
        tl.idxOf u == Rules.afterLast tl t) &&
    tl.all fun t => ((tl.take (Rules.afterLast tl t)).drop (tl.idxOf t)).all (· == t)

def entryNotTargeted (entry : Nat) : Bool := none? (at0 F.preds entry)

def loopMergeLast : Bool := F.forIn F.loops fun x => !x.switch && (x.succ.length == 1 || x.succ.length == 2)

def selMergeLast : Bool := F.forIn F.sels fun x => x.switch || x.succ.length == 2

def switchIsSel : Bool := none? (diff F.switches F.sels)

def multipleOut : Bool := F.forIn F.reach fun x => F.headers.testBit x.pos ||
  (match x.succ with | [] => true | b :: l => l.all (· == b)) || x.succ.any (F.exitEdge x.pos)

def exiting : Bool := F.forIn F.reach fun x => x.succ.all fun b => x.pos == b || !F.exitEdge x.pos b ||
  F.caseFallthrough x.pos b || F.allowedExit x.pos b

def branchToCont : Bool := F.forIn F.loops fun x => x.cont.all fun c => x.pos == c ||
  (elems (at0 F.preds c &&& F.reach)).all fun a => (F.loopSig a).testBit x.pos || F.sdom c a

def avoidCondLoop : Bool := F.forIn F.loops fun x => x.succ.length != 2 || x.succ.any fun b => x.merge == some b || x.cont == some b

/-- The rules in the order of `Rules.AllIn`, with the names of the Alloy model. -/
def verdicts (p : Id → Nat) (entry : Nat) : List (String × Bool) :=
  [("UniqueMergeBlock", F.uniqueMerge),
   ("HeaderBlockStrictlyStructurallyDominatesItsMergeBlock", F.headerDomMerge),
   ("BackEdgesBranchToLoopHeader", F.backEdgesToLoop),
   ("OneBackEdgeBranchingToLoopHeader", F.oneBackEdge),
   ("LoopHeaderStructurallyDominatesContinueTarget", F.loopDomCont),
   ("ContinueTargetStructurallyDominatesBackEdge", F.contDomBack),
   ("BackEdgeStructurallyPostDominatesContinueTarget", F.backPostDomCont),
   ("ConstructContainsAnotherHeader", F.containsHeader),
   ("ValidBreakBlock", F.validBreak),
   ("ValidContinueBlock", F.validContinue),
   ("ValidBranchToOuterOpSwitchMerge", F.validOuterSwitch),
   ("InvalidBranchToOuterOpSwitchMerge", F.invalidOuterSwitch),
   ("NobranchBetweenCaseConstructs", F.noBranchBetweenCases),
   ("BranchesBetweenConstructs", F.branchesBetween),
   ("OpSwitchBlockDominatesAllItsCases", F.switchDomCases),
   ("AtMostOneBranchToAnotherCaseConstruct", F.caseOut p),
   ("CaseConstructBranchedToByAtMostOneOther", F.caseIn p),
   ("OrderOfOpSwitchTargetOperands", F.switchOrder p),
   ("EntryBlockIsNotTargeted", F.entryNotTargeted entry),
   ("OpLoopMergeSecondToLast", F.loopMergeLast),
   ("OpSelectionMergeSecondToLast", F.selMergeLast),
   ("SwitchIsSelectionHeader", F.switchIsSel),
   ("MultipleOutEdges", F.multipleOut),
   ("ExitingTheConstruct", F.exiting),
   ("BranchToContinue", F.branchToCont),
   ("AvoidConditionalBranchOnLoopHeader", F.avoidCondLoop)]

/-- The structural edges from `x` that are not back edges. -/
def forward (x : Node) : List Nat := x.structSucc.filter fun b => !(x.succ.contains b && F.sdom b x.pos)

def acyclic : Bool :=
  let away := Solve.solve (F.w - 1) F.w (awayEqns F.w F.nodes F.forward)
  F.forIn F.reach fun x => (F.forward x).all fun b => (at0 away b).testBit x.pos

end Facts

/-! ## Well-formedness -/

/-- The numbers in `l` as a set, unless one occurs twice or is not below `n`. -/
def setOf (n : Nat) : List Nat → Nat → Option Nat
  | [], s => some s
  | i :: l, s => if i < n && !s.testBit i then force (s ||| bit i) (setOf n l) else none

/-- Are the labels numbered in order? With a label that occurs twice they are not. -/
def numbered (p : Id → Nat) : List Id → Nat → Bool
  | [], _ => true
  | a :: l, i => p a == i && numbered p l (i + 1)

def wellFormed (g : Fn ι) (p : Id → Nat) (F : Facts) : Bool :=
  let n := g.blocks.length
  (g.blocks.all fun b => b.phis.all fun q => setOf n (q.incoming.map fun x => p x.2) 0 == some (at0 F.preds (p b.label))) &&
  (g.blocks.all fun b => match b.merge with | .loopMerge m c => m != c && m != b.label | _ => true) &&
  (g.blocks.all fun b => match b.term with | .branchCond _ t f => t != f | _ => true)

/-- There is a block, labels are distinct, and every edge leads to a block. -/
def closed (g : Fn ι) (p : Id → Nat) : Bool :=
  !g.blocks.isEmpty && numbered p g.labels 0 && g.blocks.all fun b =>
    b.term.succs.all (p · < g.blocks.length) && b.merge.merge?.all (p · < g.blocks.length) &&
      b.merge.cont?.all (p · < g.blocks.length)

/-- The rules that `g` violates, by the names of the Alloy model; empty for a structurally valid function. If a loop has
several back edges, which violates a rule of its own, the constructs are those of one of them. -/
def violations (g : Fn ι) : List String :=
  let p := posOf g (positions g)
  if closed g p then
    let F := Facts.make g p
    (if wellFormed g p F then [] else ["WellFormed"]) ++
    ((F.verdicts p (p g.entry)).filter (!·.2)).map (·.1) ++
    (if F.acyclic then [] else ["StructurallyAcyclic"])
  else ["WellFormed"]

/-- **The validator of structured control flow.** -/
def checkStructuredCfgFast (g : Fn ι) : Bool :=
  let p := posOf g (positions g)
  closed g p && (let F := Facts.make g p
    wellFormed g p F && (F.verdicts p (p g.entry)).all (·.2) && F.acyclic)

end LeanSpv.Cfg
