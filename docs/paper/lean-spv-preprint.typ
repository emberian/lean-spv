// Mechanized SPIR-V in Lean 4. Build: typst compile --ignore-system-fonts lean-spv-preprint.typ
// verify_paper_claims.py checks this file against claims.toml and the repository.
#set document(title: "Mechanized SPIR-V 1.6, Vulkan Weak Memory, and SIMT-Step Subgroup Semantics in Lean 4, with a Verified sBPF-to-SPIR-V Shader Compiler", author: "Ember Arlynx", date: datetime(year: 2026, month: 12, day: 23))
#set page(paper: "us-letter", margin: (x: 0.75in, y: 0.9in), columns: 2, numbering: "1")
#set columns(gutter: 0.28in)
#set text(font: "Libertinus Serif", size: 9.6pt, lang: "en")
#set par(justify: true, leading: 0.55em, spacing: 0.75em, first-line-indent: 1em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.3em, below: 0.7em, text(size: 11.5pt, it))
#show heading.where(level: 2): it => block(above: 1em, below: 0.55em, text(size: 10pt, it))
#show raw: set text(font: "DejaVu Sans Mono", size: 7.4pt)
#show raw.where(block: true): it => block(width: 100%, breakable: false, inset: (x: 5pt, y: 5pt), stroke: (left: 1.2pt + luma(150)), fill: luma(248), it)
#show figure.caption: set text(size: 8.6pt)
#show figure.where(kind: table): set figure.caption(position: top)
#show figure: set block(breakable: false)
#let diagram = figure.with(kind: image, supplement: [Figure])
#set table(stroke: none, inset: (x: 4pt, y: 2.6pt))
#show table: set text(size: 8.2pt)
#show table: set par(justify: false, first-line-indent: 0em)
#show link: set text(fill: rgb("#1a4b8c"))
#show math.equation.where(block: true): set block(above: 0.8em, below: 0.8em)
#let decl(name) = raw(name.replace("_", "_\u{200B}").replace(".", ".\u{200B}"))

#let thm = decl // for names that a `litmus` command or a namespace declares

// Drawing. Nothing here is a claim: figures get their words from the body.
#let ink = luma(70)
#let bx(body, fill: white, w: auto) = box(inset: (x: 2pt, y: 4pt), radius: 2pt, stroke: 0.6pt + ink, fill: fill, width: w, height: 24pt, align(center + horizon, text(size: 7.6pt, { set par(leading: 0.35em); body })))
#let pale = rgb("#eef3fa")
#let warm = rgb("#fbf1e6")
#let cool = rgb("#eaf5ec")
#let arrow = box(height: 24pt, align(horizon, text(size: 9pt, fill: ink, sym.arrow.r)))
#let down = align(center, text(size: 9pt, fill: ink, sym.arrow.b))
#let lab(body) = text(size: 7pt, style: "italic", fill: ink, body)
// A row of boxes with arrows between them; each stage is (title, note).
#let pipeline(fill: pale, ..stages) = {
  let s = stages.pos()
  grid(columns: s.map(_ => 1fr).intersperse(auto), column-gutter: 2.5pt, row-gutter: 3pt, align: center + top,
    ..s.map(x => bx(x.at(0), fill: fill, w: 100%)).intersperse(arrow),
    ..s.map(x => lab(x.at(1))).intersperse([]))
}
// An inference rule.
#let rule(name, prems, concl) = block(width: 100%, breakable: false, above: 0.7em, below: 0.7em, align(center, {
  set text(size: 8.4pt)
  set par(first-line-indent: 0em, justify: false)
  let top = stack(dir: ttb, spacing: 4pt, ..prems.map(p => align(center, p)))
  grid(columns: (auto, auto), column-gutter: 5pt, align: (center, left + horizon),
    grid(columns: (auto,), row-gutter: 3.5pt, align: center, top, grid.hline(stroke: 0.5pt), grid.cell(inset: (top: 3.5pt), concl)),
    text(size: 7.4pt, smallcaps(name)))
}))
// Nodes at positions with arrows, for control-flow graphs and event graphs.
#let graph(w, h, nodes, edges) = box(width: w, height: h, {
  let pos = (:)
  for n in nodes { pos.insert(n.at(0), (n.at(1), n.at(2))) }
  for e in edges {
    let (a, b) = (pos.at(e.at(0)), pos.at(e.at(1)))
    let style = e.at(2, default: "solid")
    let col = e.at(3, default: ink)
    let bend = e.at(4, default: 0pt)
    let note = e.at(5, default: none)
    let (dx, dy) = (b.at(0) - a.at(0), b.at(1) - a.at(1))
    let len = calc.sqrt(calc.pow(dx.pt(), 2) + calc.pow(dy.pt(), 2))
    let (ux, uy) = (dx.pt() / len, dy.pt() / len)
    let gap = e.at(6, default: 9pt)
    let (p, q) = ((a.at(0) + gap * ux, a.at(1) + gap * uy), (b.at(0) - gap * ux, b.at(1) - gap * uy))
    let mid = ((p.at(0) + q.at(0)) / 2 - bend * uy, (p.at(1) + q.at(1)) / 2 + bend * ux)
    let (tx, ty) = ((q.at(0) - mid.at(0)).pt(), (q.at(1) - mid.at(1)).pt())
    let tl = calc.sqrt(tx * tx + ty * ty)
    let (tx, ty) = (tx / tl, ty / tl)
    place(top + left, curve(stroke: (paint: col, thickness: 0.7pt, dash: style), curve.move(p), curve.quad(mid, q)))
    place(top + left, polygon(fill: col, q, (q.at(0) - 4.2pt * tx - 1.9pt * ty, q.at(1) - 4.2pt * ty + 1.9pt * tx), (q.at(0) - 4.2pt * tx + 1.9pt * ty, q.at(1) - 4.2pt * ty - 1.9pt * tx)))
    if note != none { place(top + left, dx: mid.at(0) - 14pt, dy: mid.at(1) - 4pt, box(width: 28pt, align(center, box(fill: white, inset: 0.8pt, text(size: 6.6pt, fill: col, note))))) }
  }
  for n in nodes {
    let half = n.at(4, default: 26pt)
    place(top + left, dx: n.at(1) - half, dy: n.at(2) - 7pt, box(width: 2 * half, height: 14pt, align(center + horizon, box(fill: n.at(5, default: white), stroke: n.at(6, default: 0.6pt + ink), radius: 2pt, inset: (x: 3pt, y: 2.4pt), text(size: 6.9pt, n.at(3))))))
  }
})
#let red = rgb("#b03030")
#let blue = rgb("#2a5caa")

// The figures.
#let fig-dominance(h, b, c, m, note) = graph(200pt, 118pt,
  (("H", 100pt, 10pt, h), ("B", 48pt, 45pt, b), ("C", 48pt, 82pt, c), ("M", 130pt, 106pt, m)),
  (("H", "B"), ("B", "C"), ("C", "M"), ("H", "M", "dashed", red, -26pt, note), ("C", "H", "solid", ink, -52pt), ("H", "C", "dashed", red, -14pt)))
#let fig-dyn(e, a, b, m, l1, l2) = graph(220pt, 88pt,
  (("E", 110pt, 10pt, e, 60pt, pale), ("A", 50pt, 44pt, a, 50pt), ("B", 170pt, 44pt, b, 50pt), ("M", 110pt, 78pt, m, 60pt, pale)),
  (("E", "A", "solid", ink, 0pt, l1), ("E", "B", "solid", ink, 0pt, l2), ("A", "M"), ("B", "M")))
#let fig-barrier(w1, b1, b2, r2, ok, wsem, bsem, rsem) = {
  let col = if ok { blue } else { red }
  graph(150pt, 84pt,
    (("w", 36pt, 10pt, w1, 34pt), ("b1", 36pt, 44pt, b1, 34pt, pale), ("b2", 114pt, 44pt, b2, 34pt, pale), ("r", 114pt, 76pt, r2, 34pt)),
    (("w", "b1", "solid", ink, 0pt, "po"), ("b1", "b2", "solid", blue, 0pt, "sw", 24pt), ("b2", "r", "solid", ink, 0pt, "po"),
     ("w", "r", if ok { "solid" } else { "dashed" }, col, -34pt, if ok { "locord" } else { "race" }, 14pt)))
}
#let fig-stages(host1, epochs, bars, host2) = {
  let cell(x, f) = box(width: 100%, inset: (y: 4pt), fill: f, stroke: 0.5pt + ink, align(center, text(size: 7pt, x)))
  grid(columns: (1fr, 1fr, auto, 1fr, 1fr), rows: (16pt,) * 4, row-gutter: 2pt, column-gutter: 3pt, align: center + horizon,
    grid.cell(rowspan: 4, cell(host1, warm)),
    ..range(4).map(i => (cell(epochs.at(0).at(i), white), if i == 0 { grid.cell(rowspan: 4, box(width: 9pt, height: 68pt, fill: pale, stroke: 0.5pt + ink, align(center + horizon, rotate(-90deg, reflow: true, text(size: 6.6pt, bars))))) } else { none }, cell(epochs.at(1).at(i), white), if i == 0 { grid.cell(rowspan: 4, cell(host2, warm)) } else { none })).flatten().filter(x => x != none))
}

#place(top + center, scope: "parent", float: true, clearance: 1.6em)[
  #text(size: 17pt, weight: "bold")[Mechanized SPIR-V 1.6, Vulkan Weak Memory, and SIMT-Step\ Subgroup Semantics in Lean 4, with a Verified\ sBPF-to-SPIR-V Shader Compiler]
  #v(0.5em)
  #text(size: 11pt)[Ember Arlynx]
  #v(0.1em)
  #text(size: 9pt)[Preprint, December 2026 · #link("https://github.com/emberian/lean-spv")]
]
// BODY

#text(weight: "bold")[Abstract.]
SPIR-V is the binary language in which Vulkan drivers receive GPU programs. Its meaning is spread over a grammar, a set of structured control-flow rules, a subgroup model that the specification leaves open, and an axiomatic weak memory model. We present `lean-spv`, a Lean 4 library that puts these parts into one formal development and proves theorems about the words of `.spv` files. It has a binary codec with round-trip theorems over tables generated from the Khronos grammar; a decision procedure for structured control flow, proved equivalent to a specification by paths and fast enough to run inside the Lean kernel on shaders of several hundred blocks; a validator for compute modules whose acceptance is proved to imply structured control flow, SSA dominance and well-typedness; an operational semantics of subgroups after SIMT-Step, with its four synchronization policies; and the Vulkan memory model, stated per byte, with a sound and complete checker for finite executions. On top of these we prove eight kernels compiled by unverified compilers correct from their binaries: for all inputs, under every policy and in every execution the memory model allows, they have no undefined behaviour and no data race, and the host reads the specified result. Three of them are shaders of a production prover, taken as its build leaves them. That such executions exist is proved as well, for all inputs and policies. Six larger production shaders, of up to 38,215 words, are proved valid. We also give a compiler from flat sBPF bytecode, with arbitrary jumps, calls and byte-sized memory accesses, to SPIR-V. It checks its own output, and whenever it returns bytes, a theorem says that they are a valid module and compute what the bytecode computes. The proofs use only Lean's three standard axioms. We state what is assumed, what is only tested, and what the library refuses.

= Introduction <intro>

Here is a small compute shader. Two subgroups of a workgroup each add up half of an array, leave their partial sums in shared memory, and after a barrier one invocation adds the two.

```c
shared uint part[2];
void main() {
  uint s = subgroupAdd(x[gl_LocalInvocationIndex]);
  if (gl_SubgroupInvocationID == 0u)
    part[gl_SubgroupID] = s;
  barrier();
  if (gl_LocalInvocationIndex == 0u)
    sum[0] = part[0] + part[1];
}
```

It is ten lines long, and it can be wrong in at least four ways that have nothing to do with addition. Its binary has to be well formed, or a driver may do anything with it. Its branches have to follow SPIR-V's structured control-flow rules, or the invocations of a subgroup may not come together again where the author expects. Its subgroup operation has to be reached by the invocations that are meant to take part. And its barrier has to carry memory semantics that cover the shared array, or the last line may read a stale value. The first error is caught by a validator. The others are not: the faulty shaders of @kernels pass our validator and that of SPIRV-Tools, and one of them may never misbehave on the machine at hand.

Each of the four concerns is governed by a different document, and each has had its own formal model: the machine-readable grammar that Khronos publishes, an Alloy model of structured control flow @klimis23, a TLA+ model of subgroup execution @simtstep, and Alloy and Cat models of the memory model @khronosmm @tong24. A proof about a kernel needs all four, and it needs them to speak about the same program. It also needs that program to be the one the driver gets. A compute shader is written in GLSL or another high-level language, but what is shipped and what a driver consumes is a `.spv` file, an array of 32-bit words. Between the two stands an optimizing compiler that no one has verified.

This paper describes a library that starts at the words. @arch shows its parts. A decoder turns an array of 32-bit words into a module; a validator checks the module against the rules of the specification; a lifter turns the entry point into a program of a small operational semantics; the subgroups of a dispatch run this program, and the events of all of them together, with those of the host, have to form a consistent execution of the Vulkan memory model. What the host reads back is the result. Each arrow is a function or a relation in Lean, so a theorem can begin with an array literal and end in the contents of an output buffer.

#diagram(placement: top, scope: "parent", caption: [From words to results. The upper row consists of functions that the Lean kernel evaluates on a concrete binary. The lower row consists of relations: a dispatch has many executions, and theorems speak about all of them. The compiler of @compiler enters from the left and is checked by the same upper row.],
  stack(dir: ttb, spacing: 7pt,
    pipeline(fill: pale, ([`Array UInt32`], [the `.spv` file]), ([`decodeWords`], [@binary: grammar, codec]), ([`validateVulkan`\ `Complete`], [@cfg, @valid: SSA, types]), ([`lift`], [@valid: layouts, inlining]), ([`Simt.Prog`], [blocks, registers, bytes])),
    pipeline(fill: cool, ([subgroup runs], [@simt: CM, SM, SCF, SSO]), ([`SiteExec`], [traces and barrier sites]), ([`Memory.Exec`], [events, with the host's]), ([`VulkanConsistent`], [@memory: axioms per byte]), ([`R.out`], [@dispatch: what the host reads])))) <arch>

Our contributions are the following.

+ *One development from words to memory* (@binary to @dispatch). SPIR-V 1.6 binaries, their validation, subgroup semantics and the Vulkan memory model are defined in Lean 4 and connected, so that a theorem can start from an array of 32-bit words and end in what the host reads.
+ *A decision procedure for structured control flow* (@cfg) that is proved equivalent to a specification by paths, for all graphs and without side conditions, and that the Lean kernel can evaluate on compiled shaders as they come, including those in which macros produce loops around every few instructions.
+ *A memory model at the level of bytes* (@memory). Coherence is stated per byte, because overlap between accesses of different widths is not transitive. We prove when this agrees with the published formulation, and give a checker for finite executions that is sound and complete.
+ *Theorems about compiled kernels* (@kernels). Eight kernels are proved safe, race-free and functionally correct from their binaries, among them three shaders of a production prover, in dispatches of any subgroup size (@shipped). The proof rule reduces a whole dispatch to conditions on one invocation at a time, and a companion theorem shows that every dispatch it covers has an execution (@exist).
+ *Negative results as theorems.* Kernels without their barrier, with a barrier of the wrong semantics, or with a barrier in divergent control flow are shown to have the race or the undefined behaviour that the rules predict. So is a way of polling a shared word that we found in two production shaders.
+ *A compiler with a theorem about its bytes* (@compiler). Flat sBPF programs with irreducible loops, calls and accesses of one to eight bytes are compiled to SPIR-V. Inlining and structuring are proved for all programs. The last step to bytes is checked for each program by a checker that is proved sound.

We know of no earlier mechanization of SPIR-V in a proof assistant, and our searches in December 2026 found none. Neighbouring languages have been treated: PTX in Lean @koska26, and CUDA-like languages and MLIR in several systems (@related). The models we build on are not ours. Our contribution there is to port them, to join them, and to correct what did not fit when they met.

The development has 176 Lean files with about 59,000 lines outside the generated tables, some 6,900 of them the words of binaries, and 2,348 theorems and lemmas. It contains no `sorry`, no added axiom, and neither `native_decide` nor `bv_decide`, so every proof is checked by the Lean kernel. All statements in this paper refer to commit `57e0bb4`.

*How to read the theorems.* Names set in this type, such as #decl("kernel_sound"), are declarations in the repository, and @index says where each is. We use _invocation_ and _lane_ for the same thing, a single thread of a shader. A _subgroup_ (a warp or a wave in vendor terms) is a set of up to 128 lanes that can exchange values without memory; a _workgroup_ is a set of subgroups that share `Workgroup` memory and can meet at barriers; a _dispatch_ is a grid of workgroups. Code excerpts are abridged where they contain an ellipsis.

= Grammar and binary codec <binary>

== Tables from the grammar

Khronos publishes the SPIR-V instruction set as a JSON file: 899 instructions with their operands, and the enumerants with the capabilities and extensions they need. A script turns the file into Lean definitions. An opcode is a constructor of an inductive type, and tables give its word, its operand kinds, whether it has a result and a result type, and which capabilities enable it. The generated files are part of the repository, and the script can compare them with what it would produce now. Nothing in them is written by hand, and so nothing in them has to be reviewed against the specification line by line.

A few types that proofs handle constantly, storage classes, scopes, group operations and memory semantics, are written by hand, since a small inductive type is easier to reason about than a row of a table. Four theorems tie them to the generated enumerants by name and by value; #decl("memorySemantics_agrees") is the one for memory semantics. A slip such as exchanging `UniformMemory` with `WorkgroupMemory` would be a failing proof.

== Words

A module is a header of five words followed by instructions. The first word of an instruction holds its length in the upper half and its opcode in the lower half. A file may have either byte order, and the first word, the magic number, tells which. The decoder `decodeWords` returns the header and the list of instructions, each an opcode and an array of operand words, or an error that names the offending word. At this level nothing is interpreted, so that decoding loses nothing.

What the format can represent is stated once:

```lean
structure RawModuleWf (m : RawModule) : Prop where
  bound_pos : 0 < m.header.bound
  schema_eq : m.header.schema = 0
  inst_size : ∀ i ∈ m.insts,
    i.operands.size + 1 < 65536
```

The last field says that the length of an instruction has to fit into its half word. For such modules the codec is exact in both directions:

$ "RawModuleWf"(m) ==> "decode"("encode"(m)) = "ok"(m) \
  "decode"(w) = "ok"(m) ==> "encode"(m) = w and "RawModuleWf"(m) $

These are #decl("decodeWords_encodeWords") and #decl("decodeWords_sound"). The second is the one that matters for the rest of the paper: when we say that a theorem is about a file, the decoded module determines the file word for word. It follows that encoding is injective on well-formed modules (#decl("encodeWords_injective")), and that the accepted streams are exactly the encodings of well-formed modules (#decl("decodeWords_isOk_iff")). The same holds for bytes in either order (#decl("decodeBytes_encodeBytes")).

These theorems concern our decoder and our encoder. A pair of functions could be inverse to each other and still disagree with every other tool on what a binary means. That ours agree with SPIRV-Tools is therefore a matter of testing, and @eval reports it.

== Operands

A second step splits the operand words of an instruction by its grammar entry: which words are ids, which are literals, which are the words of a string, and which are parameters of an enumerant. This step deserves its own mention because everything that follows depends on it. If a literal were taken for an id, a check that ids are defined would refuse good modules. If an id were taken for a literal, the check would pass over it. `LeanSpv/Binary/Operands.lean` reads the shape off the generated tables, so there is no second list of operand positions that could disagree with the first. Literals whose width depends on another instruction, as the case labels of an `OpSwitch` over a 64-bit selector do, are kept as lists of words until the type is known.

The basic validator then checks the logical layout of the specification: the order of the sections, that ids are below the bound and defined once, that every capability an instruction needs is declared or implied, that every function has a body made of blocks and that every block ends in a terminator. Its soundness theorem includes that the structured view it returns, flattened again, is the original stream of instructions (#decl("validate_sound")). So a statement about a function of the view is a statement about words of the file.

= Structured control flow <cfg>

A GPU runs the lanes of a subgroup together where it can. When they branch apart, something has to say where they come together again. In SPIR-V the program says it: a block that ends in a branch can carry a merge instruction that names the block where the lanes meet, and a loop header names a merge block and a continue target. The rules about where such blocks may stand, and which branches may leave the region between header and merge block, are the rules of structured control flow. They are what a compiler relies on when it turns branches into operations on lane masks.

== The published model

Klimis et al. found that the prose rules were ambiguous and in places contradictory, and gave an Alloy model that the specification has since adopted @klimis23. Its central notion is _structural dominance_. The structural edges of a function are its branches together with an edge from each header to its merge block and to its continue target. A block $a$ structurally dominates $b$ if $b$ can be reached along structural edges and every such path from the entry goes through $a$.

`LeanSpv/Cfg/StructuredCfg.lean` ports the model. We keep its definitions by paths:

$ "Path"_("ok")(a, b) quad "along the edges" quad "structSucc", $

where every node on the path satisfies _ok_. With $"Reach"(b)$ for a path from the entry,

$ "SDom"(a, b) &= "Reach"(b) and not "Path"_(!= a)("entry", b) \
  "SPDom"(b, a) &= "Path"(a, b) and forall e in "Exit". not "Path"_(!= b)(a, e) $

There is no algorithm in these definitions. That is the point: a reader can compare them with the text of the specification, and an algorithm that computes them needs a proof.

From dominance come the _constructs_. A selection construct has a header $h$ with a merge block $m$ and consists of the blocks that $h$ structurally dominates and $m$ does not. A continue construct consists of the blocks that the continue target dominates and that the block with the back edge post-dominates. A loop construct is what its header dominates, without what the merge block dominates and without the continue construct. A case construct belongs to a target of an `OpSwitch`. The rules then restrict edges. #decl("StructurallyValid") collects them:

```lean
def StructurallyValid (g : Fn ι) : Prop :=
  WellFormed g ∧ ∃ d : DomRel, d.Correct g ∧
    Rules.All g d ∧ Rules.StructurallyAcyclic g d
```

Here `d.Correct g` says that three Boolean functions agree with the path definitions of reachability, dominance and post-dominance; they are unique (#decl("DomRel.Correct.unique")), so the existential hides no choice. `Rules.All` has one field for each rule of the Alloy model, under the same name. @rules groups them.

#figure(caption: [The rules of structured control flow, in groups. Each is a definition of its own in Lean and keeps its name from the Alloy model.], table(
  columns: (auto, 1fr), align: (left, left),
  table.hline(), [*Group*], [*What it asks*], table.hline(stroke: 0.5pt),
  [headers], [each merge block belongs to one header, and the header strictly dominates it],
  [back edges], [a back edge goes to a loop header, each loop has exactly one, and removing them leaves no cycle],
  [continue], [the header dominates the continue target, which dominates the back edge, which post-dominates the target],
  [nesting], [a construct that contains another header contains that header's merge block],
  [entries], [a branch into a construct from outside goes to its header],
  [exits], [a branch out of the innermost construct goes to its merge block, to the merge block or continue target of the innermost loop, to the merge block of the innermost switch, or falls through to the next case],
  [switch], [the switch dominates its cases; a case branches to at most one other, and is entered from at most one other; the operands are listed in the order in which cases fall through],
  [terminators], [a merge instruction precedes a branch of the right kind; a block without one that has two successors leaves a construct through one of them],
  table.hline())) <rules>

Porting forced two decisions. Alloy applies a function such as `caseConstruct` to a set of headers although its parameter is written for one. Taken literally, the case construct of a set of two or more targets would be the blocks that all of them dominate, which is the empty set, and the rule would say nothing. In Lean every construct belongs to one header and the quantifier over headers is explicit. With that reading the rule against branches between case constructs has to be stated as a branch from one construct _to_ another, or entering a nested switch would violate it.

A further field, `WellFormed`, holds what Alloy's signatures give for free, such as that labels are distinct and that no edge dangles, together with one rule on `OpPhi`: it lists each predecessor of its block exactly once and nothing else.

== Two notions of dominance

SPIR-V uses the word _dominate_ in a second place. A definition has to dominate its uses, as in every language in static single assignment form. It is tempting to use one relation for both. Our first version did, and it was wrong: comparison with `spirv-val` turned up valid modules that we refused.

@domfig shows why. In a loop whose body always runs, the value computed in the body may be used after the loop. Along branches, every path to the merge block goes through the body. Along structural edges, the header has an edge to the merge block that bypasses it. So the body dominates the merge block, and does not _structurally_ dominate it.

#diagram(caption: [A loop that runs once, as `do { … } while (false)` compiles to. Solid edges are branches; dashed ones are the merge and continue edges of the header. The body dominates the merge block along branches but not along structural edges, so a value `x` defined in the body may be used after the loop.],
  fig-dominance([header], [body: `x = …`], [continue], [merge: uses `x`], [merge])) <domfig>

SSA dominance therefore has its own definition over branch edges, and structural dominance implies it for blocks that branches reach (#decl("Dominates.of_sdom")), never the reverse. The distinction is not a corner case. The idiom `do { … } while (false)` around a macro body, which C programmers use to make a macro behave as a statement, puts a loop of this shape around every use of the macro, and everything the macro computes is used after it.

== The decision procedure <solver>

A definition by paths does not run. An earlier version of the library decided validity by closing the relations over tables of blocks, in time cubic in the number of blocks. For the shaders at hand that was tolerable when compiled and hopeless inside the Lean kernel, where a proof by evaluation has to run. A shader with a few dozen macro uses was out of reach.

The present checker, `checkStructuredCfgFast`, rests on one observation. All the facts it needs have the same form. Give each node $x$ a set $S(x)$, and ask for the greatest solution of

$ S(x) = "keep"(x) inter ("hold"(x) union inter.big_(y in "nbrs"(x)) S(y)). $

An element stays in the set of $x$ if $x$ keeps it, and if in addition $x$ holds it or all neighbours have it. With the structural predecessors as neighbours, $"hold"(x) = {x}$, and $"keep"$ everything except at the entry, this is dominance. With successors as neighbours it is post-dominance. With $"keep"(x)$ everything but $x$ itself and nothing held, it is _not reaching_ a block, which gives acyclicity once back edges are removed.

What it means for the equations to be solved correctly is stated by an inductive predicate that says how an element is lost.

#rule("drop", ($e in "es" quad i in.not "keep"(e)$,), $"Leaves"_"es" (i, "key"(e))$)
#rule("step", ($e in "es" quad i in.not "hold"(e)$, $y in "nbrs"(e) quad "Leaves"_"es" (i, y)$), $"Leaves"_"es" (i, "key"(e))$)

#decl("solve_spec") then says that an element is in the computed set of a node if and only if it does not leave it. The proof has two halves. Elements that do not leave are never removed, which is an invariant of each round. And when a round changes nothing, the table satisfies the equations, so everything that leaves is gone. That the iteration stops is shown by a measure, the sum of all sets read as numbers, which each round that changes something makes smaller. A derivation of `Leaves` is a path read backwards, and so the bridge from `solve_spec` to the path definitions is short.

Sets are natural numbers: bit $i$ says whether block $i$ is a member. The Lean kernel computes with large natural numbers by a library for arbitrary precision, so an intersection of two sets of a hundred blocks costs about as much as an addition. This representation is what makes the procedure usable in proofs. Two details matter as well. Blocks are numbered in the order of the module, in which dominators come first, so that two or three rounds suffice in practice. And one run answers three questions: the number of a block has three parts, for its dominators, for the headers whose merge block dominates it, and for the headers whose continue target does.

Constructs come from these numbers by a few operations on sets. The selection constructs around a block, for instance, are the headers that dominate it, minus those whose merge block does. One pass over the blocks then gives, for each construct, the constructs that include it, as the intersection over its members. After that every rule is a test on one block, one edge or one switch. With $B$ blocks and $E$ edges, the work is about $B + E$ operations on sets times the depth of nesting.

#decl("checkStructuredCfgFast_iff") is the theorem that all of this serves:

```lean
theorem checkStructuredCfgFast_iff (g : Fn ι) :
  checkStructuredCfgFast g = true ↔
    StructurallyValid g
```

It holds for every graph and has no premise. Its predecessor had one, a computed condition that the tables were closed, and where that failed a refusal proved nothing. Now a refusal is a proof of invalidity. The checker can also name the rules a graph violates, and the list is empty exactly for valid graphs (#decl("violations_eq_nil_iff")).

The proof goes rule by rule. For each table there is a statement of what it represents, in terms of the path relations; for each rule, a lemma that the test on numbers is equivalent to the rule in the specification. This took about 2,700 lines, more than three times the length of the checker and its specification put together, and we think it was well spent: the rules a reader has to trust stayed as they were when the algorithm changed.

== What is accepted and refused

`LeanSpv/Cfg/Teeth.lean` decides the examples of the POPL paper in the kernel. For the refused ones it also proves which rules fire. An irreducible graph violates exactly acyclicity (#decl("irreducible_violations")), and a branch that bypasses a merge block violates exactly the rule on entries (#decl("bypassMerge_violations")). Such theorems guard the rules themselves. A rule that had become vacuous by a mistake in its definition would break them.

The BLAKE3 compression shader of @kernels has 134 blocks: seven rounds, each a loop around eight loops, all of them from the `do { … } while (false)` of two nested macros. Under the earlier checker we had to rewrite the source without the idiom before its validity could be evaluated in the kernel. Now the macros stand as they do in the production shader, and the kernel evaluates the check on the binary they compile to. The largest shader it has decided so far is the BLAKE3 lattice hash of a production validator, with 662 blocks in 13 functions (@shipped).

= Validating and lifting a module <valid>

Structured control flow is one condition among many. This section describes the validator that a binary has to pass before the library says anything about its behaviour, and the lifter that turns a module into a program with a semantics.

== What acceptance means

#decl("validateVulkanComplete_sound") states what it means for a compute module `m` to be accepted, with a view `v` of its sections and functions. The conclusion, #decl("ValidVulkanComplete"), does not mention the checker. It is a structure whose fields are the rules:

```lean
structure ValidVulkanComplete (m : RawModule)
    (v : ModuleView) : Prop where
  vulkan     : ValidVulkanView m v
  ordered    : GlobalsOrdered v
  structured : ∀ f ∈ v.functions, f.blocks ≠ [] →
    StructurallyValid (ofFunction f)
  ssa        : ∀ f ∈ v.functions, f.blocks ≠ [] →
    SsaValid v f
  phis       : ∀ f ∈ v.functions, f.blocks ≠ [] →
    phisComplete (ofFunction f)
  typed      : ∀ f ∈ v.functions, ∀ b ∈ f.blocks,
    ∀ i ∈ b.body ++ [b.terminator],
      InstTyped (.ofView v) … i
  …
  recursion  : NoRecursion v
```

@clauses paraphrases them all. Where a rule is about paths, it is stated about paths: `SsaValid` says that every operand in a reachable block is a module-level id, a parameter, an earlier result of the block, or a result of a block that strictly dominates it, and that each value of an `OpPhi` is available at the end of its parent; `NoRecursion` says that no function is reachable from itself in the call graph.

#figure(caption: [What #decl("ValidVulkanComplete") says of an accepted module.], table(
  columns: (auto, 1fr), align: (left, left),
  table.hline(), [*Field*], [*Content*], table.hline(stroke: 0.5pt),
  [`vulkan`], [layout, ids, capabilities, blocks; an addressing model and a memory model that Vulkan allows, a workgroup size],
  [`ordered`], [module-level definitions precede their uses],
  [`structured`], [@cfg, for each function],
  [`ssa`, `phis`], [definitions dominate uses; each `OpPhi` lists each predecessor once],
  [`typed`], [each instruction has a typing rule and satisfies it],
  [`globals`], [types, constants and variables are well formed],
  [`decorations`], [decorated members exist],
  [`capabilities`], [none that only OpenCL or linking knows],
  [`uniqueTypes`], [no type but arrays, structures and pointers is declared twice],
  [`functions`], [each function has the type it names],
  [`locals`], [local variables are declared in the entry block],
  [`variables`], [storage classes, descriptors, blocks with offsets and strides, built-in inputs],
  [`entries`], [there is a compute entry point; it lists the variables that it and its callees use],
  [`recursion`], [no function calls itself, directly or not],
  table.hline())) <clauses>

The theorem is one of soundness. We do not claim that every valid module is accepted. Some rules are not checked: the alignment and overlap of block members, and the limits of a device, but also smaller ones that fuzzing brought up (@eval), among them repeated decorations, what some decorations may be applied to, and that variables precede the other instructions of the entry block.

== Nominal types

The types of SPIR-V are nominal. Two pointer types with different ids are different types, even if they are declared alike, and a load through a pointer has to have exactly the pointee type of that pointer as its result type. The validator follows this. A type is an id, and `TypeEnv` records what the module says about each: the declarations of types, the type of each result, the values of integer constants.

`ruleOf` assigns each opcode one of some sixty rules, and `Rule.Holds` says what a rule asks. For an access chain, for example, the indices have to lead from the pointee type of the base, through structures by constant indices and through arrays and vectors by any, to a type $t$, and the result type has to be a pointer to $t$ in the storage class of the base. For an atomic operation, the pointer has to be in a storage class that has atomics in Vulkan, the scalar has to have a width that the declared capabilities allow, and scope and semantics have to be constants of permitted values.

An opcode without a rule is refused, and not skipped. That excludes images, matrices, ray queries and cooperative matrices. We prefer this to the opposite default. A validator that ignores what it does not know has a soundness theorem with a silent exception.

*Barriers.* The rule for the semantics operand of a barrier may serve as a sample of the detail involved. It has to be a constant with at most one ordering among acquire, release and both, not the sequentially consistent one, which Vulkan does not have. An ordering has to come with at least one storage class that Vulkan knows. `MakeAvailable` needs a release, and `MakeVisible` an acquire. The memory scope has to be one that synchronizes, so `Invocation` is refused.

These conditions are not pedantry. The memory model has the same ones as part of the well-formedness of an execution (@memory). If the validator let through a barrier or an atomic that breaks them, the binary would pass, and it would have _no_ consistent execution. Every theorem about all its executions would hold, and would say nothing. An earlier version had such gaps. #decl("barrier_semantics_ok") and #decl("atomic_semantics_ok") now prove that what the typing rules accept gives well-formed events.

An atomic compare-exchange shows how easily this goes wrong. The instruction has two semantics operands, one for the case that the comparison succeeds and one for the case that it fails. A failed exchange only reads. If it kept the semantics of the successful one, a release would stand on a read, and the event would be malformed. The lifter keeps both operands, and a failed exchange with a release on the other operand has an execution under every policy (#decl("failed_cas_exec")). With the wrong operand it has none (#decl("failed_cas_release")).

== Malformed binaries

To show that the additional rules matter, `LeanSpv/Binary/ValidateTeeth.lean` gives eight malformed binaries and proves of each that a weaker validator, which checks the layout, ids and environment but neither control flow nor types, accepts it and the complete one refuses it. All are small changes to one valid shader with a branch, a loop and a function call:

- a subgroup operation uses a value that is defined in one arm of the branch before it (#decl("useNotDominated_refused"));
- an `OpPhi` leaves out one of the two predecessors of its block (#decl("phiMissingPredecessor_refused"));
- an `OpPhi` of 32-bit integers takes a 64-bit one (#decl("phiType_refused"));
- a branch leads into the continue construct of a loop from outside (#decl("crossBranch_refused"));
- an access chain into a storage buffer has the type of a pointer to `Workgroup` memory (#decl("wrongStorageClass_refused"));
- an atomic addition has memory scope `Invocation` (#decl("atomicInvocationScope_refused"));
- a barrier with acquire semantics asks for `MakeAvailable` (#decl("acquireMakeAvailable_refused"));
- a local variable is declared inside a loop (#decl("variableInLoop_refused")).

The theorems state the complaint as well as the refusal: the function, the instruction and the rule. The one about the access chain is instructive. A driver that trusted the type would address the wrong memory, and no rule about layout or ids is violated.

== Lifting

The semantics of @simt runs programs of a small language whose registers hold scalars or flat lists of scalars and whose memory is bytes. `lift` translates an entry point to it. Most instructions map one to one. Four things do not.

_Composites._ A value of a structure or array type becomes the list of its leaves, and an extraction or insertion of a nested member becomes one at a computed position. Loads and stores of composites carry the byte offsets that the module's own `Offset` and `ArrayStride` decorations give, so a buffer has the layout the shader declares and not one that the lifter assumes.

_Access chains._ A chain of indices becomes a constant offset and a list of dynamic indices, each with its stride, its bound and whether its type is signed. An index into an array of known length is checked against that length, so that an access that leaves an inner array but stays inside the buffer is undefined behaviour here, as it is in SPIR-V.

_Calls._ Functions are inlined. The call becomes a construct whose merge block is the point of return, so that lanes that return from different places meet there. Since recursion is excluded, this ends. It also gives lanes that return early the reconvergence that a call has in SPIR-V. The step relation has a call instruction of its own too, with stack frames, for programs that are not lifted from a binary.

_Built-ins and constants._ An input such as `LocalInvocationIndex` becomes a private variable that the first block fills from registers. The constants of the module are registers that are set at the start, with specialization constants at their default or at a given value.

What the lifter cannot translate it refuses. It is a definition and not a verified translation: there is no other formal semantics of SPIR-V modules that one could prove it correct against. It _is_ the semantics that this library gives to a module, together with the step relation. That makes it part of what has to be read and believed (@trust), and we test it by running lifted production shaders, among them a Reed-Solomon coder, a BLAKE3 lattice hash and Keccak-256 Merkle trees, against independent implementations. The executor used for this is itself proved to follow the step relation (#decl("run_sound")).

== Where availability comes from <avail>

One part of lifting is subtle enough to be told separately, because it concerns the barrier of the first example. The word that `glslc` emits for the semantics of `barrier()` is

$ "264" = "0x108" = underbrace("0x8", "AcquireRelease") + underbrace("0x100", "WorkgroupMemory"). $

In the Vulkan memory model, an ordering is not enough for one invocation to see what another wrote. The write also has to be made _available_, and then made _visible_ to the reader. An instruction can ask for that with the bits `MakeAvailable` (`0x2000`) and `MakeVisible` (`0x4000`), and neither is set here. Taken at face value under the Vulkan memory model, the shader has a data race.

It does not, because it does not declare that memory model. Its header says `OpMemoryModel Logical GLSL450`. Under this older declaration, coherence is a property of variables. GLSL makes `shared` variables coherent implicitly, and buffers when they are declared `coherent`. Every access to a coherent variable makes its write available or its read visible by itself, at the scope of the variable, and a barrier only has to order. A module that declares `OpMemoryModel Logical Vulkan` gives up this default. There each access says what it wants, by `MakePointerAvailable` and `MakePointerVisible` with a scope, or it says nothing, and then a barrier or an atomic has to do it.

The memory model of @memory knows only the second style. The lifter translates the first into it. For a plain access, `accessOf` gives:

#figure(caption: [The attributes the lifter gives to a plain load or store. Accesses of `GLSL450` modules are non-private.], table(
  columns: (auto, 1fr, 1.25fr), align: (left, left, left),
  table.hline(), [*Module*], [*Access to*], [*Attributes*], table.hline(stroke: 0.5pt),
  [`GLSL450`], [`Workgroup` variable], [available or visible at workgroup scope],
  [`GLSL450`], [buffer declared `Coherent`], [available or visible at queue-family scope],
  [`GLSL450`], [any other buffer], [none],
  [`Vulkan`], [any shared memory], [what its memory operands say; private unless they say otherwise],
  table.hline())) <attributes>

So the three verified shaders that use a barrier are race-free with the semantics word 264, and the proof uses that their shared variables are coherent. Three theorems about small executions show each side of this (@barrierfig). If neither the accesses nor the barrier carry availability and visibility, every consistent execution in which the message arrives has a data race (#thm("shared_barrier_unavailable")). If the barrier carries both bits, it is allowed and race-free (#thm("shared_barrier_avvis")). If the barrier only makes available, the race is back (#thm("shared_barrier_avOnly")).

#diagram(placement: auto, scope: "parent", caption: [One message through shared memory, three ways. In each, the left invocation writes and the right one reads after the same barrier. Left: a `GLSL450` module, as lifted; the accesses carry availability and visibility, and the barrier with semantics `0x108` only orders. Middle: the same words under the Vulkan memory model without memory operands; the barrier synchronizes, and still the pair races. Right: the barrier carries `MakeAvailable` and `MakeVisible`.],
  grid(columns: (1fr, 1fr, 1fr), align: center,
    fig-barrier([W, av], [`0x108`], [`0x108`], [R, vis], true, none, none, none),
    fig-barrier([W], [`0x108`], [`0x108`], [R], false, none, none, none),
    fig-barrier([W], [`0x6108`], [`0x6108`], [R], true, none, none, none))) <barrierfig>

The third row of @attributes has a consequence that surprises GLSL programmers. A buffer that is not declared `coherent` is not made so by `barrier()`, whatever storage classes the barrier names. Two invocations that hand over a word of such a buffer across a barrier race in this model. In all kernels of @kernels, what passes from one invocation to another passes through `shared` variables. The buffers are read by invocations and written by invocations, but no invocation reads what another wrote there. The host does, and its accesses are covered by the operations of queue submission (@dispatch).

= Subgroups: SIMT-Step in Lean <simt>

Hardware runs the lanes of a subgroup together, but a compiler may move code between them, and implementations differ. Chen et al. observe that no GPU language gave subgroups a rigorous semantics, and propose SIMT-Step, in which each class of instruction can be collective, synchronous or independent @simtstep. They specify it in TLA+ and explore it with a model checker. We define it in Lean for programs lifted from SPIR-V and prove its general properties.

== Dynamic blocks

Which lanes take part in a subgroup operation? Those that execute "the same dynamic instance" of it. SIMT-Step makes this precise with _dynamic basic blocks_. A dynamic block is one visit of a block by a group of lanes that got there together. The TLA+ model creates dynamic blocks with a counter and keeps two sets for each, the lanes that are in it and those that still might come.

We name a dynamic block by how it was reached:

```lean
inductive Dyn where
  | entry (label : Id)
  | step (parent : Dyn) (label : Id)
  | merge (header : Dyn) (label : Id)
  | cont (iter : Dyn) (label : Id)
  | call (caller : Dyn) (pc : Nat) (label : Id)
```

Two lanes that take the same branch out of the same dynamic block compute the same name, so nothing has to be allocated and nothing shared. The merge block of a construct is named after the _header instance_ and not after the path taken, and so lanes that went different ways meet in it (@dynfig). Each iteration of a loop has its own continue instance, while all iterations share one merge instance: lanes that leave a loop in different iterations are together again after it.

#diagram(caption: [Dynamic blocks of a conditional. The header H branches to T or F, and M is its merge block. Lanes in the two arms are in different dynamic blocks. The merge instance is named after the header, so all lanes meet in it.],
  fig-dyn([`entry H`: lanes 0–3], [`step (entry H) T`: 0, 1], [`step (entry H) F`: 2, 3], [`merge (entry H) M`: 0–3], [true], [false])) <dynfig>

Each lane carries a stack of frames, one for each open construct, with the header instance, the label of the merge block, in a loop the continue target of the current iteration, and for a switch the case constructs that are still ahead. A branch to a label first looks for it on the stack:

$ "goto"(d, s, l) = cases(
  ("merge" h space l, s') &"if" l "is the merge label of" h,
  ("cont" i space l, s') &"if" l "is the continue label of" i,
  ("step" h space l, s') &"if" l "is a case ahead in" h,
  ("step" d space l, s) &"otherwise") $

where the first two look for the innermost frame that matches and the third only at the top one. In the first two $s'$ is the stack without the frames above the match and, for a merge, without the match itself. In the third it is the stack with the cases up to $l$ struck out. This is how a `break` out of nested constructs finds its way.

The third line is about `OpSwitch`, where one case may fall through to the next. Lanes that fall from case 0 into case 1 come from another block than those that the switch sent to case 1 directly, and still have to meet them there. So the dynamic block of a case is named after the switch and not after the block the lane came from. The list of cases ahead is ordered and shrinks as a lane passes them. The order matters: with an unordered set, lanes in case 0 and lanes in case 1 would each wait for the others. The rules of @cfg guarantee an order in which cases only fall forward. #decl("fallThrough_reconverges") checks on two programs, one of which falls into the default case, that a subgroup operation in the later case counts the lanes from both ways in, in every execution under SSO.

Which lanes might still come to a dynamic block is then a function of their states. #decl("mayReach") reads it off the name: a lane may still enter $"merge" h space l$ if it is in $h$, may still reach $h$, or has the frame of $h$ on its stack; it may still enter a case if the case is ahead of it. No set has to be kept up to date. That the estimate is right is a theorem: once the lanes of a dynamic block are aligned at an instruction, no other lane ever arrives there later, under any policy (#decl("participants_stable")).

== Modes and policies

An instruction is in one of four classes: control (labels, branches, calls), memory, subgroup and local. A policy gives each class one of three modes. In _collective_ mode the lanes of a dynamic block wait for each other and execute the instruction as one step. In _synchronous_ mode they wait for each other, and then each executes on its own. In _independent_ mode nobody waits. Subgroup operations, including control barriers, are collective in every policy.

#figure(caption: [Policies, from the most to the least synchronized.], table(
  columns: (auto, auto, auto), align: left,
  table.hline(), [*Policy*], [*Control flow*], [*Memory*], table.hline(stroke: 0.5pt),
  [CM, collective memory], [collective], [collective],
  [SM, synchronous memory], [collective], [synchronous],
  [SCF, synchronous control flow], [collective], [independent],
  [SSO, synchronous subgroup operations], [independent], [independent],
  table.hline())) <policies>

@policies lists the four policies of the SIMT-Step paper. In all of them local instructions are independent. A policy in Lean is any choice of a mode for each of the three other classes, and theorems that begin with `∀ pol` range over all of them. The strongest makes everything collective. We call it `Lockstep`, and it is useful for the opposite purpose: an execution under it is one under every policy.

== The step relation

A state has the threads of the lanes, a byte-addressed memory, a count of barriers and possibly a record of undefined behaviour. A lane is at a _site_ $(d, k)$, a dynamic block and a position in it. A dynamic block is _aligned_ at $k$ when all of its lanes are at $k$ and nobody else can come:

$ "aligned"(d, k) = forall u. cases(
  "pc"_u = k &"if" "dyn"_u = d,
  not "mayReach"_u (d) &"otherwise") $

where $u$ ranges over the running lanes.

There are four kinds of step. Let $m(d, k)$ be the mode of the class of the instruction at the site, and let $A$ be the set of lanes there. Every rule has the additional premise that no undefined behaviour has occurred.

#rule("lane", ($m(d, k) = "independent" quad "or"$, $m(d, k) = "synchronous" and (d, k) in "synced"$, $t in A quad "exec"_t (sigma) = sigma'$), $sigma ->_t sigma'$)
#rule("arrive", ($m(d, k) = "synchronous" quad "aligned"(d, k)$,), $sigma -> sigma["synced" := "synced" union {(d, k)}]$)
#rule("collective", ($m(d, k) = "collective" quad "aligned"(d, k)$, $pi "an order of" A quad "exec"_(pi_1); dots; "exec"_(pi_n) (sigma) = sigma'$), $sigma -> sigma'$)
#rule("group", ($"the instruction is a subgroup operation" quad "aligned"(d, k)$, $"result"_t = "groupEval"("op", A, "args")(t) "for" t in A$), $sigma -> sigma["reg"_t := "result"_t]$)

In Lean, `step` is a function of the state and a `Choice` that names the rule, the lanes and the order, and an execution is a list of choices (#decl("Exec")). It emits a trace of memory and barrier events. A choice also contains the values that loads return. In one mode of the semantics loads read the interleaved memory, which is right for a subgroup on its own. In the other, `MemMode.free`, a load returns whatever the choice says, except that memory no shader can write, such as push constants, returns its contents. It is left to the memory model to decide which values were possible. Whole dispatches use the second.

== Undefined behaviour

Undefined behaviour is recorded in the state, with a reason, and nothing runs after it. @ub lists the reasons. #decl("Safe") means that no execution the policy admits, from the given state, reaches such a record.

#figure(caption: [Reasons for undefined behaviour in the semantics.], table(
  columns: (auto, 1fr), align: (left, left),
  table.hline(), [*Reason*], [*Occurs when*], table.hline(stroke: 0.5pt),
  [`divByZero`], [an integer divisor is zero],
  [`signedOverflow`], [the least integer is divided by minus one],
  [`shiftOutOfRange`], [a shift is at least as wide as the operand],
  [`outOfBoundsAccess`], [an access leaves its buffer, or an index its array or vector],
  [`misalignedAccess`], [an address is not a multiple of the width],
  [`uninitializedRead`], [a byte that nobody has written is read],
  [`taintedPoison`], [an undefined value is used],
  [`divergentBarrier`], [a control barrier is not reached by all invocations it needs],
  [`nonUniformOperand`], [an operand that has to agree across lanes does not],
  [`unreachable`], [`OpUnreachable` is executed],
  [`illTyped`], [an operand has the wrong kind; excluded by validation],
  table.hline())) <ub>

Whether an index is out of bounds depends on its type. SPIR-V reads an index of a signed type as signed. The byte `0xFF` is element 255 of an array if the index is an unsigned 8-bit integer, and is out of bounds, whatever the length of the array, if it is a signed one (#decl("signed_index_teeth")). The type is part of the access chain for this reason.

Two of the reasons are often misunderstood. A shuffle that reads from a lane that does not take part does not fault. SPIR-V says that the resulting _value_ is undefined, so the lane gets a value `poison`, or a vector of them, may copy it and may even discard it. Behaviour becomes undefined when the value is used: in arithmetic, as an address, as a condition, or in a store. Shaders often shuffle first and select the valid lanes afterwards, and a semantics that faulted at the shuffle would condemn them.

A control barrier of execution scope `Workgroup` is different. If only some of the lanes reach it, that is undefined at once, whatever they do later. The check looks at lanes that were launched and are missing, so that a lane which has already returned counts as missing, and one that never existed because the workgroup is not a multiple of the subgroup size does not.

== Subgroup operations

`groupEval` gives the result of an operation for each participating lane, for reductions and scans, clustered reductions, votes, ballots, broadcasts, shuffles and quad operations, over any set of active lanes and with the operands of the active lanes only. Reductions fold in ascending order of lanes, and an exclusive scan gives the first active lane the identity of the operation at the right width. Ballots are four words of 32 bits, which is why subgroups of up to 128 lanes are covered. A broadcast demands that the lane index agree across the participants, and records `nonUniformOperand` if it does not.

Partial masks are where hand-written models tend to go wrong, so the file ends in theorems that evaluate every operation on a subgroup of 32 lanes of which only lanes 1, 3 and 4 are active.

== The hierarchy

A policy is weaker than another if in each class it synchronizes at most as much. #decl("exec_mono") proves what the order is for:

```lean
theorem exec_mono (h : p.weakensTo q = true)
    (he : Exec p env prog s tr s') :
  ∃ s'', Exec q env prog s tr s'' ∧
    s''.core = s'.core
```

Each execution under a policy is one under every weaker policy, with the same trace and the same final threads and memory. The two states can only differ in the bookkeeping of synchronous steps. A collective step of $n$ lanes is simulated by $n$ steps of one lane each, in the same order. It follows that a program that is safe under SSO is safe under all four policies (#decl("safe_of_safe_sso")), and this is how the theorems below cover every policy at once: they are proved for the weakest.

The inclusions are strict. #decl("hierarchy_strict") gives three programs, each with an outcome that one policy allows and the next stronger one does not.

_SM is weaker than CM._ One lane stores to a word while two others, in the other arm of a branch, load it. Under CM the two loads are one step and return the same value. Under SM the store may fall between them.

_SCF is weaker than SM._ Each of two lanes stores 0 to its own word and then 1 to the other's. Under SM both first stores come before both second ones, and memory ends as (1, 1). Under SCF one lane may run to its end first, and it ends as (0, 1).

_SSO is weaker than SCF._ The same, with the second store inside a conditional. Under SCF both lanes finish the first block before either leaves it. Under SSO they do not.

The positive halves are schedules that the kernel replays. The negative halves are statements about all executions. They are proved by exploring all reachable states inside the kernel, with a function whose soundness theorem says that a property found to hold of every explored state holds of every execution. This is what a model checker does for the TLA+ version, except that the result is a theorem.

The same method decides the first figure of the SIMT-Step paper. A subgroup sum of ones before a branch on two lanes gives 2, inside each arm gives 1, and after the merge gives 2, in every execution under SSO (#decl("fig1_all")). If a compiler flattens the two identical arms into straight-line code, the result inside is 2 (#decl("fig1Flat_all")). The two arms are the same code, and it is still not correct to merge them.

= The Vulkan memory model, per byte <memory>

`LeanSpv/Memory/VulkanModel.lean` ports the Khronos Alloy model @khronosmm, and was compared with the Cat version that Dat3M uses @tong24. This section gives the parts that the theorems need, and says where we departed from the original and why.

== Events and scopes

An execution is a list of events: reads, writes, atomic read-modify-writes, control barriers, memory barriers, and availability and visibility operations of the whole device. Each has a thread, a position in it, a memory scope and a set of memory semantics. A thread has coordinates: a queue family, a workgroup, a subgroup and a lane. Two threads are in the same instance of a scope if the coordinates down to that scope agree. An event with memory scope `Workgroup` means something only to threads of its own workgroup, and two events are _in each other's scope_ if each lies in the scope instance of the other.

Which memory a barrier or an atomic orders is given by _storage-class semantics_. An acquire barrier with `WorkgroupMemory` orders shared variables and says nothing about storage buffers, which need `UniformMemory`. The Alloy model has two abstract classes. We have one for each bit of SPIR-V.

An execution further has a reads-from map `rf`, which says for each byte of each read which write it came from, or that it came from initial memory, and a coherence order `co` on writes. These two are the witness: the events are what the program did, and `rf` and `co` are how memory explains it.

== Order

A release and an acquire _synchronize_ (`sw`) if the acquire reads, through atomics, what the release or something after it in its release sequence wrote, or if both are fences around such atomics, or if both belong to one dynamic instance of a control barrier. From this comes _happens-before_. It is not simply the closure of program order and synchronization. A step from an access to a barrier counts only if the barrier's semantics cover the storage class of the access, and a chain of steps has to agree on the classes from one end to the other. For a non-empty set $M$ of classes,

$ T_M = & "ssw" union ["S"_M]; "sw"; ["S"_M] \
  & union ["A"_M union "S"_M]; "po"; ["Rel" inter "S"_M] \
  & union ["Acq" inter "S"_M]; "po"; ["A"_M union "S"_M] \
  "hb" = & "po" union union.big_(M != emptyset) T_M^+ $

where $"A"_M$ are the accesses to memory of some class in $M$ and $"S"_M$ the acquire and release events that name all of $M$, brackets restrict to a set, and `ssw` is the order that the host's queue operations give.

== Availability and visibility

On most machines a write goes into a cache first. The model reflects this without speaking of caches. A write is made available to a _domain_, such as the workgroup's or the device's, by itself if it carries `MakePointerAvailable` or is atomic, or by a later release that carries `MakeAvailable`. A read is made visible from a domain by itself or by an earlier acquire. Chains of such operations can move a value from a narrow domain to a wider one and back.

A write $w$ is then _location-ordered_ before a read $r$ of an overlapping location if they are in one thread and `hb`-ordered, or if along a `hb` path there is an availability operation that includes $w$, in a domain that both share, followed by a visibility operation that includes $r$. Between two writes, availability of the first suffices. After a read, order alone suffices. These are the cases of `locord`, one for each domain.

A _data race_ is a pair of overlapping accesses, not both reads, that are neither mutually ordered atomics nor location-ordered either way. It is worth spelling out that happens-before does not exclude a race. The middle graph of @barrierfig has the two accesses ordered by happens-before and racing.

== Coherence for bytes

The Alloy model relates whole events. Its relation `sloc`, "same location", is declared to be an equivalence, and this is harmless as long as all accesses have the same width. Shaders with 8-bit and 16-bit storage do not oblige. A four-byte load overlaps two two-byte stores that do not overlap each other, and so overlap is not transitive. If one insists on relating whole events, one has to say from which of the two stores the load reads, and the answer is from both.

We therefore state everything that concerns values for each byte, or _cell_. A cell is a byte address in an allocation, together with the instance of storage it lives in: `Workgroup` memory is a different memory in each workgroup. Writing $r|_c$ for a relation restricted to events that touch cell $c$, consistency has three axioms besides the well-formedness of the execution. For all $c$,

$ & "acyclic"("locord"|_c union "rf"_c union "fr"_c union "asmo"|_c) & "(coherence)" \
  & "rf"_c; ["R" without "A"] inter (["W"]; "locord"|_c)^(>= 2) = emptyset & "(no shadow)" $

and an atomic read that takes one byte from an atomic write of the same footprint takes all of them from it (single copy). Here `asmo` is the coherence order on mutually ordered atomics, and `fr` relates a read to the writes that are later than its source. Coherence says that the order of accesses, what is read, and what is overwritten do not contradict each other at any byte. The second axiom says that a plain read does not see a write that another write, ordered after it, has already hidden. The third holds by construction in the original, where reads take whole values. It has to be said here: without it, a 32-bit atomic load could return half of one atomic store and half of another.

One should ask whether this is still the same model. #decl("coherence_iff_eventLevel") answers for the case the original covers. If accesses that overlap have the same footprint and each read takes all bytes from one source, then coherence at every byte is equivalent to the event-level axiom. The direction from bytes to events carries the weight, since a cycle of events has to be shown to stay at one byte.

Two litmus tests show what the generalization is for. Two threads write neighbouring bytes, all meet at a barrier, and a third loads the 32-bit word. The execution in which its bytes come from both writes and from initial memory is allowed (#thm("mixed_size_read")). And two overlapping atomics of different widths are not mutually ordered, and race (#thm("mixed_size_atomics")).

_Aliasing._ Location, reference and storage class are independent, as in the original. A layout says which bytes of which allocation a binding names, so that two descriptors, or a descriptor and a buffer device address, can reach the same bytes. Availability and visibility within the shader are per reference. A full barrier between a write through a descriptor and a read of the same bytes through a device address does not prevent a race, and #decl("aliased_read_races") proves this in general, for every write that is read through another reference and not made available to the device.

== A checker that is the model

#decl("checkVulkanExec_iff") is the theorem behind all claims about concrete executions:

```lean
theorem checkVulkanExec_iff (ex : Exec) :
  checkVulkanExec ex = true ↔
    VulkanConsistent ex ∧ VulkanRaceFree ex
```

The checker is not a second implementation of the model. A relation on $n$ events is represented by a number with $n^2$ bits. There is one type-class instance for each operator of the relational algebra, union, composition, closure and so on, and each is a pair of a function on numbers and a proof that it represents the operator. Lean then derives the checker from the definitions of the model by instance search. If someone changes the definition of `locord`, the checker changes with it, and there is no proof to repair.

The library contains 157 checked litmus verdicts, drawn from the Khronos and Dat3M suites and from our own cases. @litmus lists them by file. A verdict that something is _allowed_ exhibits a witness. A verdict that an outcome is _forbidden_, or that it always races, quantifies over all witnesses, and is proved by a search over `rf` and `co` that is itself proved complete.

#figure(caption: [Litmus verdicts proved in the kernel. "Teeth" are verdicts that something is forbidden, racy or ill-formed.], table(
  columns: (auto, auto, auto, 1fr), align: (left, right, right, left),
  table.hline(), [*File*], [*Allowed*], [*Teeth*], [*Subject*], table.hline(stroke: 0.5pt),
  [`Khronos`], [15], [23], [message passing, fences, scopes, chains],
  [`Compute`], [17], [28], [barriers, storage classes, counters, polling, footprints],
  [`Dat3MAtomic`], [17], [16], [spin loops on one word],
  [`Dat3MBarrier`], [9], [13], [barriers of several threads],
  [`Aliasing`], [6], [11], [descriptors and device addresses],
  [`Instances`], [2], [0], [general theorems on concrete kernels],
  table.hline())) <litmus>

== Theorems about all executions

Litmus tests are finite. The following hold for executions of any size.

_Barriers._ #decl("controlBarrier_synchronizes_workgroup") says that an access before a control barrier of the workgroup, with acquire and release semantics that cover its storage class, happens before every access of such a class after the same dynamic barrier in another thread. #decl("controlBarrier_noRace") adds what is needed to exclude a race. Its premises are those of @avail: if the first access writes, it is made available _by itself or by the barrier_, and if the second reads, it is made visible by itself or by the barrier.

_Reads._ If a write is location-ordered before a read, and every other write to the byte is ordered before that write or after the read, then every consistent execution reads the byte from it (#decl("read_from_last_write")). Together with the previous theorem this makes barrier-separated programs deterministic.

_Atomic counters._ Let $S$ be a set of mutually ordered read-modify-writes of the same bytes, such that every other write to those bytes is location-ordered before all of them. #decl("atomic_rmw_chain_total_unique") says that they form one chain. The first reads initial memory or one of the earlier writes, and each other one reads what the one before it wrote. No order is assumed between the threads. That such a chain exists is atomicity (#decl("rmw_atomicity")): no mutually ordered write comes between a read-modify-write and its source. It follows that $n$ concurrent additions of one return $n$ different consecutive values (#decl("atomicAdd_tickets")), which is what a shader that allocates slots with `atomicAdd` relies on.

The condition on other writes has to be put this way. A counter in a buffer is initialized by the host, which is a write like any other. A definition that excluded all other writes would exclude every counter in a real dispatch. #decl("tickets") applies the theorem to a dispatch in which the host sets a counter to 5 and three invocations each take a number.

_Interleavings._ #decl("timed_consistent") goes the other way and shows that an execution _is_ consistent. Give each event of an execution without atomics a time, such that program order and queue operations go forward, all participants of a barrier share an instant, and each read returns the latest write before it. Then the execution satisfies the axioms. So whatever an interleaving of the invocations can do, the model allows. For showing that executions exist this is far cheaper than the general checker, since it compares pairs of events where the checker computes closures.

= Whole dispatches <dispatch>

The two halves meet in one definition. On the operational side, each subgroup is a state machine that knows nothing of the others. On the axiomatic side, an execution is a graph of events that knows nothing of programs. A dispatch is a set of runs of the first kind whose events form a graph of the second kind.

== The relation

#decl("VulkanDispatchExec") holds of a policy, a dispatch `D`, a family of runs `R` and an execution `ex`:

```lean
structure VulkanDispatchExec (pol) (D : Dispatch)
    (R : D.Runs) (ex : Memory.Exec) : Prop where
  run      : ∀ w g, SiteExec pol (D.env w g) D.prog
    (D.start w g) (R.trace w g) (R.sites w g)
    (R.final w g)
  done     : ∀ w g, (R.final w g).core.done ∧
    (R.final w g).core.ub = none
  aligned  : ∀ w g g', R.sites w g = R.sites w g'
  together : …
  events   : ex.events = toGraph (D.graph R)
  layout   : ex.layout = .distinct
  …
  consistent : VulkanConsistent ex
```

`run` says that each subgroup `g` of each workgroup `w` runs the program to its end under the policy, with loads that return anything. `SiteExec` is the step relation of @simt with a record of the dynamic instances of workgroup barriers that were executed. `aligned` says that the subgroups of a workgroup have passed the same instances in the same order, and `together` that every invocation took part in each. `events` says that the events of the execution are those of the runs, plus those of the host. `consistent` finally cuts down the values: of all the runs in which loads return anything, only those remain in which the memory model can explain every value. That each value is explained, byte by byte, by a write or by initial memory is #decl("read_justified").

There is no interleaving of subgroups in this definition and no shared state between them. That is on purpose. A definition that ran the subgroups against one memory would be simpler and stronger than what the hardware promises.

*The host.* Before the dispatch the host writes the contents of the buffers and performs an availability and a visibility operation for the whole device; submission orders them before every event of the shaders. After it, the same happens in the other direction, and the host reads all buffers. This is what a queue submission and a fence do in Vulkan. The values of these last reads are `R.out`, and all results below are statements about them. `Workgroup` memory has no initial contents, so a shader that reads a shared variable before anything is written to it gets an arbitrary value.

*Assumptions.* Bindings are assumed not to alias. The program is assumed to terminate only in the sense that the relation speaks about executions in which it does; that ours always do is proved separately. The policies inherit their order: an execution of a dispatch under a policy is one under each weaker policy, with the same graph (#decl("vulkanDispatch_mono")).

== Epochs

Barriers divide the events of each invocation into _epochs_ (@stagesfig). Since every invocation of a workgroup takes part in every barrier, epochs of different invocations with the same number belong together. We number the stages of a dispatch: 0 for the host before it, then one for each epoch, then a last one for the host after it.

#diagram(caption: [Stages of a dispatch with one barrier and four invocations. Accesses in one stage are not ordered between invocations. Accesses in different stages are, if the barrier has the semantics for it.],
  fig-stages([host writes], (([I#sub[0]], [I#sub[1]], [I#sub[2]], [I#sub[3]]), ([I#sub[0]], [I#sub[1]], [I#sub[2]], [I#sub[3]])), [barrier], [host reads])) <stagesfig>

#decl("epoch_disjoint_dispatch_raceFree_and_deterministic") gives the usual discipline of such programs. It assumes that every workgroup barrier has acquire and release semantics at workgroup scope, and that whenever two invocations conflict on a location, their accesses are in different stages and are made available and visible. It concludes that the execution has no data race, and that a read returns the value of the last write of an earlier stage, if there is a last one and nothing later interferes.

This is a theorem about the axiomatic model. The intuition that a barrier acts as if all memory were settled is what programmers use every day. Here it is derived from the definitions of `locord` and coherence.

== One invocation at a time <proofrule>

A dispatch of 128 invocations has too many executions to look at, and too many invocations to look at together. The proof rule for kernels reduces everything to conditions on one invocation at a time.

The key is that in the mode where loads return anything, a lane depends on other lanes only where it meets them: at subgroup operations and barriers. If the results of those are taken from an oracle too, a lane is a function of its oracle, and everything it can do is one symbolic evaluation. `laneN` is that function. #decl("Certified") collects what is to be shown:

- _It finishes._ For every oracle the run of each lane ends without undefined behaviour.
- _It meets the others_ (#decl("Meets")). Given a set of meeting points and, for each, the lanes that come to it, each lane passes exactly its points, each once; a barrier that needs all lanes has all of them; and the subgroup operations are defined on what the lanes bring.
- _It keeps to its words_ (#decl("Ownership")). An ownership names, for each word of shared memory and each epoch, at most one invocation that may write it. Others may access the word in that epoch only if it has no owner. Accesses to `Workgroup` memory also have to carry availability or visibility.

#decl("kernel_sound") then gives the conclusion for the binary:

```lean
theorem kernel_sound (hc : CompilesTo ws en)
  (hp : D.prog = en.prog)
  (h : Certified D M dec part O) :
  (∃ m v, decodeWords ws = .ok m ∧
    ValidVulkanComplete m v ∧ …) ∧
  (∀ pol w g, Safe pol (D.env w g) D.prog
    (D.start w g)) ∧
  ∀ {pol R ex}, VulkanDispatchExec pol D R ex →
    VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧ …
```

Every subgroup is safe under every policy, no consistent execution of the dispatch has a data race, and reads return the last write of an earlier epoch. The statement holds in this generality because of how its parts were set up: safety is proved for SSO with unrestricted loads, and so holds for each stronger policy and for whatever values the memory model lets through.

The first premise deserves attention. `CompilesTo ws en` says that decoding, validating with the complete validator, and lifting the words `ws` succeeds and yields the program and interface `en`. It is proved by evaluation in the Lean kernel, for a literal array of words. The program that the rest of the proof speaks about is thereby known to be that of the binary. Neither the GLSL source nor the compiler that made the file appears anywhere, and so neither has to be trusted.

For kernels whose invocations never touch each other's words there is a shorter rule. #decl("Separate") asks that each invocation, whatever it loads, stays within words that only it uses, and that when run _alone_ on the initial buffer it leaves the buffer in some final state. Then in every consistent execution of the whole dispatch the host reads what the solo runs left (#thm("Separate.sound")). This is the rule behind the compiler of @compiler. The step from solo runs to consistent executions is that a read of a word which nobody else writes returns the invocation's own last write, or the host's.

*Long runs.* An invocation of the BLAKE3 kernel makes 1,653 steps. Evaluated in one piece, every value would be written out in terms of the inputs, and the terms would explode. `LeanSpv/Verify/Segments.lean` cuts a run into segments. A segment starts from a thread whose registers are variables, so that it is evaluated once for all lanes and all values, and a theorem composes the segments. Rounds that differ only in their register numbers and message schedule are one lemma used seven times.

== Such executions exist <exist>

A theorem about all consistent executions of a dispatch is empty if there are none. This is a real danger and not a scruple. The relation `VulkanDispatchExec` has eleven conditions that come from two models and a definition of ours, and a contradiction among them would make every kernel "correct". It can also happen to a single binary: some that an earlier version of the validator accepted had no execution at all (@valid).

A single example, checked by the kernel, shows that the definitions are not contradictory as such. The library has one for a reduction over two subgroups with specific inputs (#decl("allReduce_exec")). It says nothing about other inputs or other kernels. #decl("Certified.inhabited") does:

```lean
theorem Certified.inhabited …
  (h : Certified D M dec part O) …
  (hs : Scheduled D M dec σ)
  (pol : SimtStepPolicy) :
  ∃ R ex, VulkanDispatchExec pol D R ex
```

Besides certification it asks for one more condition, `Scheduled`: the program is _steady_, all memory is shared or read-only, bindings are distinct, and every invocation of a workgroup comes to the same barriers.

The proof runs the dispatch. It keeps a state of all subgroups and a log of the events so far, each with a time. In each step, either one subgroup executes one instruction in lockstep, or all subgroups of a workgroup, having arrived at the same barrier, pass it at one instant. A load returns the latest bytes in the log. Three things have to be shown. There is always a next step: among the dynamic blocks of a subgroup there is one that waits for nobody (#decl("Lock.progress")), which is found by an order on their names. The run ends, since each invocation ends whatever it loads. And the log is a consistent execution of the axiomatic model, by the theorem about time orders at the end of @memory.

The run uses the policy `Lockstep`, and so exists under every policy. If it had been made under the weakest, it would say nothing about the stronger ones.

A steady program has no atomics, no accesses to whole composites, no memory barriers apart from control barriers, and no control barriers of subgroup scope. The kernels of @kernels and all output of the compiler are steady. Memory that no shader can write, such as push constants, may be used. The other restrictions are limits of the proof, and we know of no reason why such programs should lack executions.

= Kernels verified from their binaries <kernels>

== Results

#figure(caption: [Kernels proved from their binaries, for all inputs.], placement: auto, scope: "parent", table(
  columns: (auto, auto, 1fr), align: (left, left, left),
  table.hline(), [*Theorem*], [*Dispatch*], [*What the host reads*], table.hline(stroke: 0.5pt),
  [#decl("subgroupReduce_verified")], [2 subgroups of 32], [the sum of 64 words, through `subgroupAdd`, shared memory and a barrier],
  [#decl("lthashReduce_verified")], [4 subgroups of 32], [the sum of four partial lattice hashes, as vectors of 16-bit integers],
  [#decl("fissionScan_verified")], [4 subgroups of 32], [for each of 128 transactions, the start value plus all earlier fees, clamped at a cap; equal to processing the fees in order if the sum fits in 32 bits],
  [#decl("gf2_64Butterfly_verified")], [32 lanes], [32 butterflies of an additive FFT over GF(2)[X]/(X#super[64]+X#super[4]+X#super[3]+X+1)],
  [#decl("blake3Compress_verified")], [32 lanes], [the BLAKE3 compression function, seven rounds],
  table.hline())) <kerneltable>

@kerneltable lists five kernels that we wrote or adapted for these proofs. Each was compiled by `glslc -O`. Each theorem has the same four parts: the words pass the complete validator and lift to a program; that program is the one the dispatch runs; it is safe under every policy, in every subgroup; and in every consistent execution there is no data race and the host reads the stated result. The inputs are universally quantified. For each kernel a second theorem says that a consistent execution exists, for all inputs and under every policy: #decl("subgroupReduce_inhabited"), #decl("lthashReduce_inhabited"), #decl("fissionScan_inhabited"), #decl("gf2_64Butterfly_inhabited") and #decl("blake3Compress_inhabited").

== A reduction in full

The shader of the introduction is the first of them. Its theorem reads:

```lean
theorem subgroupReduce_verified
    (x : Fin 64 → UInt32) :
  CompilesTo SubgroupReduce.words
    SubgroupReduce.entry ∧ … ∧
  (∀ pol w g, Safe pol …) ∧
  ∀ {pol R ex}, VulkanDispatchExec pol
      (SubgroupReduce.dispatch x) R ex →
    VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
    R.out SubgroupReduce.sumAt =
      ((List.finRange 64).map x).sum.toUInt64
```

The proof follows the shader. Each lane's run is evaluated with its input and the result of the reduction as unknowns. There are three kinds of lane: invocation 0, which stores a partial sum and later adds both; lane 0 of the second subgroup, which stores a partial sum; and all others, which store nothing. All lanes meet at the reduction and at the barrier, whatever they load, since their branches depend only on built-in values. The ownership gives each of the two shared words to lane 0 of its subgroup before the barrier and to nobody after it. That is all `kernel_sound` needs for safety and race freedom.

The value takes one more step. The host reads what invocation 0 stored. That is the sum of two loads after the barrier, which return what was stored before it. Those stores hold results of the reduction, which are sums over the operands of all lanes, and the operands are loads from the input buffer, which return what the host wrote. At each point it is a theorem about consistent executions, and not the program text, that connects a load with a store.

== Two integers in a word

An LtHash sums many vectors of 16-bit integers. `lthashReduce_verified` is about its last stage, in which four subgroups hold a partial sum each. Two integers are packed into each 32-bit word, and the shader adds them with one 32-bit addition and masks that keep the carry of the lower from running into the upper. The theorem is stated for the halves: each of the two halves of each output word is the sum, modulo 2#super[16], of the corresponding halves of the inputs. The masks do not occur in it.

== A scan that saturates

`fissionScan_verified` is about the part of a parallel transaction processor that depends on order. Transaction $i$ needs to know the value of a fee accumulator after all earlier transactions, and the accumulator stops at a cap. Each subgroup computes an exclusive scan of its fees, its last lane leaves the total in shared memory, and after a barrier each subgroup adds the totals of those before it. Clamping happens once, at the end. The host reads

```lean
∀ i : Fin 128, R.out (FissionScan.outAt i) =
    word (FissionScan.umin (start.toBitVec +
      FissionScan.feesBefore fee i) cap.toBitVec) ∧
  (start.toNat + (FissionScan.feeList fee i).sum
      < 2 ^ 32 → … )
```

where the elided conclusion is that the output equals the result of processing the fees one after another, clamping at each step. The premise is needed. The sum is of 32-bit words, and if it wraps, clamping once at the end differs from clamping at every step.

The same trap waits in a kernel among the examples that finds where a reserve runs out by summing amounts. #decl("u32_scan_misses_depletion") gives inputs for which a 32-bit scan wraps around and overlooks a depleted reserve, and that kernel therefore scans in 64 bits.

== A product without an instruction for it

A GPU has no instruction for carry-less multiplication. The shader of `gf2_64Butterfly_verified` multiplies in GF(2#super[64]) four bits at a time, in a loop, and reduces the 128-bit product by folding the high word back twice. A branch in it avoids a shift by 64, which would be undefined.

What should the specification of such a product be? A second implementation in Lean would only move the question. The product is therefore characterized. A word $r$ is a product of $a$ and $b$ if $a dot b = q dot (X^64 + X^4 + X^3 + X + 1) + r$ for some polynomial $q$, where multiplication is defined coefficient by coefficient. #decl("gfMul_unique") says that there is only one such word. A reader who accepts this needs to know nothing of tables, digits or folding.

== BLAKE3

`blake3Compress_verified` says that 32 invocations each compute the BLAKE3 compression function: all sixteen words of its output, for any chaining value, message block, counter, length and flags. The reference is a Lean definition of about eighty lines that follows the specification, and is checked in the kernel on the hash of the empty string (#decl("empty_hash")). The shader has the macros for the quarter-round and the round copied from a production shader. It loads its input, runs seven rounds and stores the result, and the message schedule, which the reference computes by a permutation between rounds, is written out in it by hand. Its binary has 134 blocks.

== Shaders as they are shipped <shipped>

We wrote the shaders above for these proofs. The arithmetic of the last two is copied from production shaders and the rest follows production patterns, but nobody ships their binaries. Each dispatch has one workgroup, fixed sizes and full subgroups.

The three theorems of @shippedtable are about shaders that we did not touch. They belong to `dsig-vulkan`, the Vulkan backend of a prover that works with sumchecks and Merkle trees over binary fields, and the words are those that its build produces. It uses `glslang` without an optimizer, so each local variable is memory and each call a construct of its own.

#figure(caption: [Production shaders proved from their binaries, for any subgroup size and any contents of the buffers.], placement: auto, scope: "parent", table(
  columns: (auto, auto, 1fr), align: (left, left, left),
  table.hline(), [*Theorem*], [*Dispatch*], [*What the host reads*], table.hline(stroke: 0.5pt),
  [#decl("keccakGkrLut192_verified")], [768 workgroups of 64], [32 tables of 256 elements of GF(2#super[192]), in which entry $v$ of table $d$ is the sum of the coefficients $8d + t$ over the bits $t$ that are set in $v$],
  [#decl("keccakGkrLut320_verified")], [1,280 workgroups of 64], [the same over GF(2#super[320])],
  [#decl("keccakGkrReduce_verified")], [any number of workgroups of 64], [the sum of `ranges` rows of `n` words each, for all values of these two push constants],
  table.hline())) <shippedtable>

The first two are the dispatches that the prover makes. Such a table lets the next shader contract a layer of Keccak circuits against 256 coefficients one byte at a time. The third adds up the partial sums that the workgroups of a sumcheck round leave behind.

Evaluation alone does not prove these. A run whose loop is bounded by a push constant cannot be evaluated for every bound, and 81,920 invocations are too many to evaluate one after the other. `LeanSpv/Verify/LaneWp.lean` has a small program logic for them. #decl("Wp") says of a lane at some point of the program that, whatever its loads return, it stops after a given number of steps, has met no other lane, and its events satisfy a postcondition. Each kind of instruction has a rule, and a loop is an induction. A lane with a symbolic number is thus treated once for all lanes.

What the three shaders have in common is a theorem too. In a #decl("WordMap"), invocation $i$ reads words of an input buffer and push constants, and stores at most word $i$ of an output buffer. Given the run of one invocation, #thm("WordMap.verified") gives safety, race freedom and the result for every number of workgroups, every subgroup size, also one that does not divide the workgroup, and every policy, and #thm("WordMap.inhabited") gives the executions. For the last row of the table this leaves:

```lean
theorem keccakGkrReduce_verified …
    (h : Ready numWg m ranges p x y) (n : Nat) :
  let D := entry.dispatch numWg n (mapMem p x y)
  CompilesTo words entry ∧ … ∧
  ∀ {pol R ex}, VulkanDispatchExec pol D R ex →
    VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
    (0 < n → ∀ i < m.toNat, i < numWg * 64 →
      R.out (outAt i) =
        word (rows x m.toNat i ranges.toNat))
```

`Ready` is what the host has to provide: buffers that are long enough, and indices and invocation numbers below 2#super[32]. The executions exist by #decl("keccakGkrLut192_inhabited"), #decl("keccakGkrLut320_inhabited") and #decl("keccakGkrReduce_inhabited"). The two table shaders lift to one program with different constants (#thm("kernel_192"), #thm("kernel_320")), so one proof serves both fields.

These binaries have 463 to 565 words. For larger ones we stop at a weaker statement. Each row of @validtable is a theorem `valid` that the binary satisfies every rule of the complete validator, evaluated in the kernel from its words. What these shaders compute is not proved. The library's tests run the Merkle, Möbius and lattice hash shaders after lifting and compare the results with independent implementations.

#figure(caption: [Production shaders proved valid in the kernel. The files are in `LeanSpv/Verify`.], table(
  columns: (auto, 1fr, auto, auto), align: (left, left, right, right),
  table.hline(), [*File*], [*Shader*], [*Words*], [*Blocks*], table.hline(stroke: 0.5pt),
  [`LtHashShader`], [BLAKE3 lattice hash], [38,215], [662],
  [`BinPcsSumcheckShader`], [sumcheck, GF(2#super[192])], [28,663], [493],
  [`KeccakGkrGridShader`], [sums of a GKR round], [5,565], [130],
  [`BinMerkleNodeShader`], [Merkle nodes, Keccak-256], [5,475], [176],
  [`BinMerkleLeafShader`], [Merkle leaves, Keccak-256], [5,303], [159],
  [`BinPcsMobiusShader`], [Möbius transform], [3,007], [88],
  table.hline())) <validtable>

For the largest of them lifting is the obstacle. It inlines every call, and the lattice hash, which calls one BLAKE3 function from many places, grows from 662 to 8,561 blocks. Evaluating that in the kernel took more than 36 GB before we stopped it. Lifting each function once, with a theorem that a call is that result with its registers renamed, would remove it. None of the kernels uses floating point.

== Kernels that are wrong <wrong>

A framework in which everything can be proved correct is suspect. The same definitions convict faulty kernels, again from their binaries.

_No barrier._ #decl("noBarrier_races") takes the scan compiled without `barrier()`. The binary passes the complete validator and lifts. The theorem gives a consistent execution with a data race in which the second subgroup reads a total before it is written, so that a transaction starts from 0 where it should start from 1.

_The wrong barrier._ #decl("bufferBarrier_races") takes the same source with a barrier that names buffer memory in place of workgroup memory. All invocations arrive at it, and none passes it before the others have come. Still the shared array is not among what it orders, and the same race is there. SPIRV-Tools accepts this shader too. Testing need not reveal the mistake, since a device may order more than the model demands, and the error then waits for another device.

_A barrier that not everyone reaches._ #thm("DivergentBarrier.undefined") is about a shader in which only the first lane of each subgroup executes `barrier()`. It is undefined under all four policies. #thm("InactiveShuffle.undefined") is about one that stores what a shuffle read from a lane that does not take part.

_A plain load that polls._ The sources of the prover of @shipped have a mistake that no validator reports. In a search for a proof of work, each workgroup lowers a shared word with `atomicMin`, and reads it before each step to see whether to go on. The read is a plain load. The buffer is declared `coherent`, which makes the load see a value that has been made visible but does not order it with the updates, and so every consistent execution has a data race, whether the load returns the old value or the new one (#thm("poll_coherent"), #thm("poll_coherent_new")). Such executions exist (#thm("poll_coherent_racy")). Another shader tests a word with a plain load before it sets a bit in it atomically. An atomic load without any memory semantics is enough to repair both (#thm("poll_atomic")). These theorems are litmus tests of the pattern and not about the two binaries. On hardware that writes 32-bit words whole, the harm is likely none. The model promises nothing.

For undefined behaviour it is enough to find it under the most synchronized policy, since each execution of CM is one of the other three. For races, an execution has to be exhibited with all its events, and the checker of @memory confirms it in the kernel.

= From flat bytecode to SPIR-V <compiler>

The kernels of the last section were proved one by one. A compiler gives theorems for free, if it is correct itself. This section describes one for a language that is as far from SPIR-V in its control flow as a language can be.

== The source machine

sBPF is the bytecode of Solana programs. It has eleven 64-bit registers, a budget of compute units, one of which every instruction costs, and jumps to arbitrary instructions. #decl("FlatSbpfProg") models a program as an array of instructions with

- arithmetic at 64 and 32 bits with the conventions of the `solana-sbpf` interpreter for versions 0 and 1: masked shifts, a fault on division by zero, sign extension for some 32-bit results and zero extension for others;
- loads and stores of 1, 2, 4 and 8 bytes, little endian, in one window of memory;
- calls, which keep `r6` to `r10` in a frame and move `r10`; at most `maxCalls` may be open.

A run ends with a status: a clean exit, no units left, division by zero, access violation, or too many open calls. The final state consists of status, registers, units left and memory.

Two simplifications have to be stated here and not in a footnote. An access has to lie within one aligned eight-byte word. All aligned accesses do; other unaligned ones, which Solana allows, fault in our machine. And there are no system calls and no loader for the ELF files in which programs are deployed. So deployed programs do not compile. The compiler shows how far the method reaches for irreducible control flow and memory. It is not a replacement for a production toolchain.

#diagram(placement: auto, scope: "parent", caption: [The compiler. The first three arrows are proved correct for all programs. The fourth is not proved; its result is read back by the functions of @arch and compared.],
  pipeline(fill: warm, ([`FlatSbpfProg`], [jumps, calls]), ([`JumpProg`], [`inline`: one copy per call path]), ([`SbpfCfgProg`], [`structurize`: conditionals, loops, dispatch]), ([`Simt.Prog`], [`compileSbpfWave32`: 32 lanes]), ([bytes], [`emitSimtBytes`: emit, read back, compare]))) <compilerfig>

@compilerfig shows the passes. Each lane of a workgroup of 32 runs its own copy of the program on its own record of registers, units, status and memory. The records are interleaved in one storage buffer.

== Calls by inlining

SPIR-V has functions, but not recursion, and sBPF programs may recurse, up to the limit on open calls. `inline` makes a copy of the program for each way in which calls can be nested. A copy knows where it returns to, so `exit` becomes a jump to a fixed place. The registers that a call keeps go to words behind the memory window, which no address of the program reaches. A call beyond the limit becomes an instruction that stops with the same status as in the machine.

#decl("inline_refines") says that the program without calls ends exactly as the one with calls does: same status, registers, units and window. A call and an exit still cost one unit each, because a jump can carry moves at no charge.

The number of copies can be exponential in the nesting depth. #decl("Fits") bounds it: all copies together have at most 2#super[20] instructions, and the memory at most 2#super[26] words. The compiler checks this and answers `tooLarge` otherwise. For a program without calls there is one copy, and the condition is only one on lengths (#decl("fits_of_bounds")).

== Structuring <structurize>

SPIR-V has no arbitrary jumps. A compiler has to find structure or to make it. `structurize` tries the first and falls back to the second.

Reading from an index, it recognizes straight code, conditionals whose arms meet again, and loops with the test at the top or the bottom. Where that covers the whole program, the result consists of conditionals and loops, and nothing is dispatched. Otherwise the pieces become the cases of one loop:

```c
r11 = 0;
while (r11 != end)
  if (r11 < 7)
    if (r11 < 3) { case 0 } else { case 3 }
  else
    if (r11 < 9) { case 7 } else { case 9 }
```

Each case runs a piece of the program and ends by putting the index at which the program goes on into `r11`, a register that sBPF does not have. The case is found by a balanced tree of comparisons. A loop with two entries, or jumps that cross, need nothing more. If even the pieces do not fit together, every instruction becomes a case.

#decl("structurize_refines") is about all of this at once:

```lean
theorem structurize_refines
  (hu : ∀ i ∈ p.code.toList, i.user = true)
  (hs : p.code.size < 2 ^ 31) … (s : SbpfInit) :
  Agree (p.eval s) (eval (structurizeSbpf p) s)
```

It says that the structured program ends as the program with jumps does: with the same status and, unless the lane ran out of units, with the same registers, memory and units left. The premises are that the program does not use `r11`, that indices fit, and two bounds on sizes that the compiler's own limit implies.

*Heuristics without proofs.* What to recognize, in what order, and when to give up is a matter of heuristics, and they play no part in the proof. Each step of the search is an instance of a lemma of the form "_this_ statement does what the code from index $e$ to one of these exits does", and lemmas compose as statements do. A wrong guess costs speed. The search has a budget, so that nested loops cannot make it exponential. A result larger than one case per instruction is discarded, and hence the size of the output is linear in that of the input: at most $1740 n + 2000$ ids for $n$ instructions (#decl("structurizeSbpf_ids")).

*Paying for blocks.* The machine charges one unit per instruction. A shader that did so would count as often as it computes. The compiled program charges a block when it is entered, for all its instructions. This is only correct with care. If an instruction in the middle of a block faults, the machine has paid for those before it and not for those after it, and the units left are part of the final state. A block therefore ends after each instruction that can fault. What remains is one difference that is inherent: a lane that cannot pay for a whole block stops at its start, while the machine would run on to the instruction at which the units end. In that case only the status is promised, and the theorem says so.

== Lanes that have stopped

In the machine, a fault ends the program. In a shader, a lane deep inside nested constructs cannot jump to a common exit, since the rules of @cfg allow only one step outward at a time. A lane that has stopped keeps following branches with all its effects suppressed, along a path on which the distance to an exit decreases at every block. That such a path always exists is part of what is proved about the output of the structuring pass.

Undefined behaviour of SPIR-V is avoided in the same spirit. Shift amounts are masked, a zero divisor is replaced by one and the fault recorded, and the index of a refused memory access is replaced by one inside the lane's own record. Narrow loads shift and mask the word they lie in. Narrow stores read the word, replace some bits and write it back. This is not atomic, and does not have to be, because no other lane touches that word.

The compiled program is proved safe under all four policies, race-free, and correct with respect to the structured source, at the level of the step relation (#decl("compileSbpf_refines_sbpf")). The proof works by `Separate`: each lane alone runs its program, and whatever it loads, it ends.

That last clause hides a small difficulty. In the semantics for whole dispatches a load may return any value, until the memory model says otherwise. So a lane that stores a word and loads it again may, for all the first half of the proof knows, get something else. It has to be shown that it still ends without fault. At each point the lane represents _some_ state of the source machine, and a load that returns an unexpected value moves it to another. That costs no units and starts no stopped lane.

== Down to the bytes

The step to bytes gives every id a new number, reorders blocks into an order SPIR-V allows, declares types and constants, and turns address arithmetic into access chains. We do not prove this step once and for all. Before the compiler returns anything, it encodes the module, decodes it, validates it with the complete validator, lifts it, and compares the result with the program it meant to emit. The comparison is up to a renaming of ids and labels and a prologue that is run symbolically.

This is translation validation @pnueli98 with a validator that is proved. If the comparison succeeds, a lane of the lifted binary does what a lane of the program does, with the same accesses to memory whatever these return (#decl("welded_finishes"), #decl("welded_ends")). #decl("emitSimtBytes_sound") says what is known of the bytes: they decode to a module that satisfies `ValidVulkanComplete`, whose lifted entry point corresponds to the program. The emitter itself is not trusted, and no theorem mentions it.

The main theorem is about the bytes and the machine, and nothing in between:

```lean
theorem compileFlatSbpfBytes_vulkan_refines_flat
  (hv : p.Verified)
  (h : compileFlatSbpfBytes p opts = .ok bs) :
  ∃ m v k, decodeBytes bs = .ok (.little, m) ∧
    validateVulkanComplete m =
      .ok ⟨m, v, .ofView v⟩ ∧
    ValidVulkanComplete m v ∧
    Lift.lift v = .ok k ∧
    ∀ (numWg n : Nat) … , 0 < n → … →
      (∀ pol w g, Safe pol …) ∧
      (∀ pol, ∃ R ex,
        VulkanDispatchExec pol D R ex) ∧
      ∀ {pol R ex}, VulkanDispatchExec pol D R ex →
        VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
        ∀ w, w < numWg → ∀ u, u < 32 →
          FinalRecord … (p.eval (inputs w u))
```

#decl("compileFlatSbpfBytes_vulkan_refines_flat") has one premise about the program, that it satisfies what the sBPF verifier demands: registers in range, targets inside the program, no running over the end. For any number of workgroups, any subgroup size, every policy and every consistent execution, of which there always is one, the shader has no undefined behaviour and no data race, and the record of each lane holds the final state of the machine (#decl("FinalRecord")). The subgroup size is arbitrary because the compiled code uses no subgroup operations. If it does not divide 32, the last subgroup is not full, and the theorem covers that.

*Not proved.* That the comparison accepts every compiled program. If it refuses, there are no bytes. It cannot accept every program that fits: SPIR-V allows 4,194,303 ids in a module, and a single instruction can take 34, so a program of some hundred thousand instructions may be refused for its size. Within that limit it refused none in our tests, but that is a test and not a theorem. In particular we have not proved that every output of the structuring pass obeys the structured control-flow rules. What is proved is that no output that breaks them is ever returned.

= Evaluation <eval>

Theorems relate definitions to each other. Whether the definitions describe SPIR-V as others understand it is an empirical question, and this section collects what we did about it. Unless stated otherwise, the measurements were made with the code of the commit this paper refers to. Some older ones were made once while the library was developed; the repository records the commit for each.

== The test suite

The test suite makes 5,414 checks, all of which pass. They compare decoding, validation and lifting with SPIRV-Tools on 27 modules, run rule cases and malformed variants, and check the output of lifted kernels against independent Python implementations. A second suite is about the module builder and the compiler. It emits 437 modules, most of them from random programs, gives each to `spirv-val`, compares the structured programs with the flat machine, and runs shaders on Vulkan drivers.

== Mutated binaries

We mutated valid modules at random and compared the complete validator with `spirv-val` in its Vulkan mode. A mutation flips a bit, replaces a word or an id, deletes, duplicates, swaps or moves an instruction, or changes a capability. @fuzz gives the verdicts on 7,500 mutants.

#figure(caption: [Verdicts on 7,500 random mutants of valid modules.], table(
  columns: (auto, auto, auto), align: (left, right, right),
  table.hline(), [], [*`spirv-val` accepts*], [*`spirv-val` refuses*], table.hline(stroke: 0.5pt),
  [*accepted here*], [1,011], [44],
  [*refused here*], [12], [6,433],
  table.hline())) <fuzz>

Twelve mutants are refused only here. In all but one an input variable had lost its built-in decoration. We refuse this on purpose, since Vulkan has no such inputs in a compute shader. In the last one a function calls itself that the entry point does not reach. SPIR-V forbids cycles only in the call graph of an entry point, and we refuse them everywhere.

The other 44 are accepted only here, and are the more interesting ones. They break rules that we do not check. The most frequent complaints of `spirv-val` were that a decoration or member offset is given twice, that a local variable is not declared at the start of its function, that a debug name refers to a member that does not exist, and that a block member or array stride is misaligned. None of the reasons in the log concerns structured control flow, SSA form or the types of instructions. The rules are listed as unchecked in @valid because this experiment found them. A user of the library should read the soundness theorem as saying what it says, and run `spirv-val` as well.

== Control-flow graphs

In an earlier comparison of the control-flow specification with `spirv-val` on 10,000 random and mutated graphs, 9,984 verdicts agreed. Of the 16 others, 14 concern structurally unreachable blocks, which the published model leaves free and `spirv-val` constrains, and in two our rules are stricter. That run was made with the predecessor of the present checker. Since both decide the same specification, and the present one is proved to, it remains evidence for the specification.

== Production shaders

On 187 modules, 168 compiled from production shaders and 19 fixtures, the complete validator accepts 182 and refuses 5. Four of these use cooperative matrices, and the fifth is a fixture that is invalid on purpose. All runs finish, in 26 seconds of processor time together. With the earlier, cubic checker, 17 of 210 such modules had not finished within eight seconds each. A shader with a function of 6,127 blocks now takes 10 seconds, and one with a function of 11,917 takes 3.

The prover of @shipped builds 103 modules. The validator accepts 102 of them and refuses the one that uses cooperative matrices, in 1.4 seconds of processor time.

== Memory model

The verdicts of all 173 Khronos Alloy tests agree with those of our checker. That comparison was made once, outside the repository. The Dat3M tests of barriers and spin loops are among the verdicts proved in the library (@litmus).

== On hardware

Theorems about a memory model do not test a driver. We ran 123 compiled sBPF shaders, among them loops with two entries, recursion and accesses of one to eight bytes, on an AMD Radeon RX 6750 XT with two drivers, RADV and AMD's own open-source one, which have different shader compilers, and on the software driver llvmpipe. Every output buffer was exactly the one the Lean semantics predicts. The runner is also given a wrong expectation and a wrong shader, and has to notice both. The compiler has not been run on NVIDIA hardware.


== Cost

Proofs by evaluation have a price. The BLAKE3 binary is a literal of 10,437 words, and the kernel has to decode, validate and lift it. This takes 46 seconds of processor time and 3.3 GB of memory. It took 16 GB when the checks were one evaluation. Now the parser runs once, its result is written down as a definition that the kernel compares with the words, and each group of rules is a proof of its own about that definition. The lattice hash of @validtable, four times as long, takes 163 seconds and 9.6 GB. The decoder reads its input by position, which in the kernel means walking a list each time, so a version that makes one pass is evaluated there, with a theorem that it gives the same result. We mention such things because they decide what is feasible. The definitions were written to be read, and where one was too slow for the kernel we added a second and a proof that the two agree.

= What has to be trusted <trust>

- *The Lean kernel*, with the axioms `propext`, `Classical.choice` and `Quot.sound`. The library's gates reject any theorem that depends on others. In particular no proof relies on compiled code.
- *The definitions.* The semantics are our reading of the specification and of two published models. This includes the lifter, the step relation, the memory model, the definition of a dispatch and the specifications of the kernels. Agreement with Khronos's tools and tests is evidence, and it is how we found the error about dominance of @cfg.
- *Drivers and hardware.* The theorems end at the Vulkan memory model and SIMT-Step. Whether a given device implements them is a separate question. The authors of SIMT-Step report that a few devices show unusual behaviour @simtstep.
- *Not* `glslc`, `glslang` or our emitter, whose outputs are checked too.

When an emitted shader is used outside Lean, one also relies on Lean's compiler, which turns `compileFlatSbpfBytes` into an executable, and on the tool that writes the file.

*Scope.* It may help to say in one place what is left out. The semantics has integers, Booleans and pointers, and no floating point. There are no images, no matrices, no ray queries and no cooperative matrices. Bindings do not alias in the definition of a dispatch, though they may in the memory model. Execution is that of compute shaders only. Termination is proved for each kernel and for the compiler's output, and is not part of what `Safe` means. That executions exist is proved for the programs of @exist.

= Related work <related>

*Models we build on.* The structured control-flow rules are those of Klimis et al. @klimis23, the subgroup semantics is that of Chen et al. @simtstep, and the memory model is that of Khronos @khronosmm, which Tong et al. integrated into the Dartagnan model checker, where they found errors in the original Vulkan and PTX models @tong24. These are models for bounded or automatic analysis. We trade automation for theorems about all inputs and sizes of execution.

*Proof assistants.* @compare places the closest systems side by side. Koska et al. formalize PTX in Lean, with its axiomatic memory model, acquire-release synchronization and tensor cores, and prove kernels for matrix multiplication and attention @koska26. Of all related work it is the nearest to ours: it too works on a low-level target language and not on source, and has a weak memory model. It differs in the language, whose control flow is unstructured, so that there is no validity to establish, and in its goals. They model floating-point values as real numbers and reach the kernels of deep learning. We have no floating point, and treat the binary format, validity and the choice of subgroup policy, which do not arise for them.

LARK proves kernels generated by language models equivalent to PyTorch references, in Lean, with exact arithmetic, and reports a data race in one of ten production kernels @lark26. Kuiper embeds a GPU language in F#super[★] with a separation logic and extracts efficient CUDA @kuiper. It verifies programs at the source, trusts what compiles them, and scales to far richer kernels than ours.

*Verified optimization.* KCert is a compiler from MLIR to MLIR whose passes are proved in Rocq @kcert26. Untrusted agents compose the passes, and every accepted kernel is memory-safe and race-free and agrees with its reference bit for bit or within a proved error bound. The two projects answer different questions. KCert starts from a reference and makes it fast, with ownership certificates that let later passes reason about one thread, and it bounds the rounding error of floating point, which we do not treat at all. Its theorems are about MLIR, and what lowers MLIR to device code is outside them. We start from the last form a program has before the driver, take it as given whoever produced it, and prove properties of those words. KCert's execution model interleaves the steps of threads. Ours has the axiomatic memory model of Vulkan, in which a barrier with the wrong storage class is an error (@wrong). A shader compiled from KCert's output to SPIR-V could be the subject of a theorem here.

*Contracts and testing for subgroups.* WarpDRF states a data-race-freedom contract for warp programming: if memory accesses are ordered and the participants of each warp primitive are unambiguous, then a program behaves as in a simple reference semantics @warpdrf26. The proof is in Rocq, over the SSO model of SIMT-Step, which is the policy for which we prove safety. The authors test implementations of five languages, SPIR-V among them, against the contract, and extend Faial to check it. This complements our work at the point where our theorems end. We prove kernels correct under a model, and they gather evidence that devices follow such models. A checker for their contract would also discharge conditions that we show by evaluation, such as which lanes meet where.

RESOLVE validates kernels in three steps @resolve26. It perturbs timing by binary instrumentation to expose nondeterminism, has an agent reduce a kernel to a version with less concurrency that is tested to be bitwise identical, and proves the reduced versions equivalent over the real numbers in F#super[★]. It handles kernels of a size and variety that we cannot, and finds bugs in deployed ones. The price is that the link between a kernel and its reduced version is tested and not proved. Both that work and ours take seriously that the artifact to be checked is not the source.

*Automatic verifiers.* GPUVerify reduces race and divergence checking to a sequential program for two threads @gpuverify, and Faial checks memory access protocols, with a theory mechanized in Coq @faial. They need little or no proof effort, and are the better choice when race freedom of source code is the question. They do not establish functional correctness.

*Verified compilers.* CompCert @compcert and CakeML @cakeml prove compilers for all programs down to assembly or machine code. Our passes from bytecode to the step relation are proved in that style, and the last step follows translation validation @pnueli98.

#figure(placement: auto, scope: "parent", caption: [Systems for proofs about GPU programs. "Subject" is what the theorem or verdict is about. The entries are our reading of the cited papers.], table(
  columns: (auto, auto, auto, 1fr, 1fr, auto), align: left,
  table.hline(), [*System*], [*Prover*], [*Subject*], [*Concurrency*], [*Result*], [*Floating point*], table.hline(stroke: 0.5pt),
  [this work], [Lean], [SPIR-V words], [Vulkan memory model per byte; four subgroup policies], [safety, race freedom, function; compiler to bytes], [none],
  [Koska et al. @koska26], [Lean], [PTX], [axiomatic PTX memory model], [safety, function], [as real numbers],
  [LARK @lark26], [Lean], [PTX], [phases between barriers, race freedom proved first], [equivalence to a reference], [exact arithmetic],
  [Kuiper @kuiper], [F#super[★]], [source, extracted to CUDA], [separation logic], [safety, race freedom, function], [without rounding],
  [KCert @kcert26], [Rocq], [MLIR passes], [interleaving of threads], [safety, race freedom, equivalence to a reference], [bits, with error bounds],
  [WarpDRF @warpdrf26], [Rocq], [abstract warp programs], [SSO of SIMT-Step], [contract implies reference semantics], [not the subject],
  [RESOLVE @resolve26], [F#super[★], tests], [reduced kernels], [timing perturbation], [equivalence to a reference], [as real numbers],
  [GPUVerify @gpuverify], [SMT], [OpenCL, CUDA], [two-thread reduction], [race and divergence freedom], [abstracted],
  [Faial @faial], [SMT, Coq], [CUDA], [access protocols], [race freedom], [abstracted],
  table.hline())) <compare>

= Conclusion

The grammar, control-flow rules, subgroup semantics and memory model of SPIR-V fit into one mechanized development, and theorems about real binaries can be proved in it. Putting them together was more than an exercise in porting. Two notions of dominance had to be told apart. The declaration of the memory model in the header of a module turned out to decide whether a barrier suffices. Coherence had to move from events to bytes before narrow accesses made sense. That executions exist at all had to be proved, and not assumed. And a specification of control flow by paths needed a decision procedure of a new shape before the kernel could apply it to shaders as compilers emit them.

The clearest next steps are a proof that the emitter's check always succeeds within its size limits, floating point, and the results of larger kernels as they are shipped. Their validity can be proved now. What stands in the way of the rest is that calls are inlined.

*Artifact.* The library is at #link("https://github.com/emberian/lean-spv") under the MIT and Apache 2.0 licences. `docs/paper/verify_paper_claims.py` checks the declarations, figures and files named here against the pinned commit.

*Use of AI.* The Lean code, proofs and tests, and the text of this paper, were written largely with AI models under the author's direction, chiefly Anthropic's Claude Opus 5.6 and in part Google's Gemini 4 Carbon. The commits name them. The proofs do not rest on trust in these models, since the Lean kernel checks them. The definitions and statements do need human review.

#bibliography("refs.yml", style: "association-for-computing-machinery", title: "References")

#set page(columns: 1)
#set heading(numbering: "A.1")
#counter(heading).update(0)
= Where the theorems are <index>

#block(breakable: true, {
  set par(justify: false, first-line-indent: 0em)
  table(columns: (auto, 1fr), align: (left, left), inset: (x: 4pt, y: 2pt),
  table.hline(), table.header([*File*], [*Declarations named in this paper*], table.hline(stroke: 0.5pt)),
    [`LeanSpv/Grammar/CoreAgreement.lean`], [#decl("memorySemantics_agrees")],
    [`LeanSpv/Binary/RoundTrip.lean`], [#decl("decodeBytes_encodeBytes"), #decl("decodeWords_encodeWords"), #decl("decodeWords_isOk_iff"), #decl("decodeWords_sound"), #decl("encodeWords_injective")],
    [`LeanSpv/Binary/Validate.lean`], [#decl("validate_sound")],
    [`LeanSpv/Binary/ValidateComplete.lean`], [#decl("ValidVulkanComplete"), #decl("validateVulkanComplete_sound")],
    [`LeanSpv/Binary/ValidateTeeth.lean`], [#decl("acquireMakeAvailable_refused"), #decl("atomicInvocationScope_refused"), #decl("crossBranch_refused"), #decl("phiMissingPredecessor_refused"), #decl("phiType_refused"), #decl("useNotDominated_refused"), #decl("variableInLoop_refused"), #decl("wrongStorageClass_refused")],
    [`LeanSpv/Cfg/Dominance.lean`], [#decl("DomRel.Correct.unique")],
    [`LeanSpv/Cfg/FastSound.lean`], [#decl("checkStructuredCfgFast_iff"), #decl("violations_eq_nil_iff")],
    [`LeanSpv/Cfg/Solve.lean`], [#decl("solve_spec")],
    [`LeanSpv/Cfg/StructuredCfg.lean`], [#decl("StructurallyValid")],
    [`LeanSpv/Cfg/Teeth.lean`], [#decl("bypassMerge_violations"), #decl("irreducible_violations")],
    [`LeanSpv/Lift/RunSound.lean`], [#decl("run_sound")],
    [`LeanSpv/Lift/SemanticsOk.lean`], [#decl("atomic_semantics_ok"), #decl("barrier_semantics_ok")],
    [`LeanSpv/Lift/SsaValidate.lean`], [#decl("Dominates.of_sdom")],
    [`LeanSpv/Simt/ControlLitmus.lean`], [#decl("fallThrough_reconverges")],
    [`LeanSpv/Simt/Hierarchy.lean`], [#decl("exec_mono"), #decl("participants_stable"), #decl("safe_of_safe_sso")],
    [`LeanSpv/Simt/Litmus.lean`], [#decl("fig1Flat_all"), #decl("fig1_all"), #decl("hierarchy_strict")],
    [`LeanSpv/Simt/MemoryLitmus.lean`], [#decl("signed_index_teeth")],
    [`LeanSpv/Simt/SimtStep.lean`], [#decl("Exec"), #decl("Safe"), #decl("mayReach")],
    [`LeanSpv/Memory/Decide.lean`], [#decl("checkVulkanExec_iff")],
    [`LeanSpv/Memory/DrfTheorems.lean`], [#decl("aliased_read_races"), #decl("atomicAdd_tickets"), #decl("atomic_rmw_chain_total_unique"), #decl("coherence_iff_eventLevel"), #decl("controlBarrier_noRace"), #decl("controlBarrier_synchronizes_workgroup"), #decl("read_from_last_write"), #decl("rmw_atomicity")],
    [`LeanSpv/Vulkan/AllReduceExec.lean`], [#decl("allReduce_exec")],
    [`LeanSpv/Vulkan/Confluence.lean`], [#decl("epoch_disjoint_dispatch_raceFree_and_deterministic")],
    [`LeanSpv/Vulkan/Counter.lean`], [#decl("tickets")],
    [`LeanSpv/Vulkan/Dispatch.lean`], [#decl("VulkanDispatchExec"), #decl("read_justified"), #decl("vulkanDispatch_mono")],
    [`LeanSpv/Vulkan/LaneRun.lean`], [#decl("Meets")],
    [`LeanSpv/Vulkan/Lockstep.lean`], [#decl("Lock.progress")],
    [`LeanSpv/Vulkan/Teeth.lean`], [#decl("failed_cas_exec"), #decl("failed_cas_release")],
    [`LeanSpv/Vulkan/Timed.lean`], [#decl("timed_consistent")],
    [`LeanSpv/Verify/Blake3.lean`], [#decl("empty_hash")],
    [`LeanSpv/Verify/Epochs.lean`], [#decl("Ownership")],
    [`LeanSpv/Verify/FissionScanTeeth.lean`], [#decl("bufferBarrier_races"), #decl("noBarrier_races")],
    [`LeanSpv/Verify/Gf2_64.lean`], [#decl("gfMul_unique")],
    [`LeanSpv/Verify/Inhabited.lean`], [#decl("Certified.inhabited")],
    [`LeanSpv/Verify/KernelSound.lean`], [#decl("Certified"), #decl("kernel_sound")],
    [`LeanSpv/Verify/LaneWp.lean`], [#decl("Wp")],
    [`LeanSpv/Verify/Separate.lean`], [#decl("Separate")],
    [`LeanSpv/Verify/WordMap.lean`], [#decl("WordMap"), #thm("WordMap.inhabited"), #thm("WordMap.verified")],
    [`LeanSpv/Verify/VerifiedKernels.lean`], [#decl("blake3Compress_inhabited"), #decl("blake3Compress_verified"), #decl("fissionScan_inhabited"), #decl("fissionScan_verified"), #decl("gf2_64Butterfly_inhabited"), #decl("gf2_64Butterfly_verified"), #decl("keccakGkrLut192_inhabited"), #decl("keccakGkrLut192_verified"), #decl("keccakGkrLut320_inhabited"), #decl("keccakGkrLut320_verified"), #decl("keccakGkrReduce_inhabited"), #decl("keccakGkrReduce_verified"), #decl("lthashReduce_inhabited"), #decl("lthashReduce_verified"), #decl("subgroupReduce_inhabited"), #decl("subgroupReduce_verified")],
    [`LeanSpv/Emit/EmitLiftSound.lean`], [#decl("emitSimtBytes_sound")],
    [`LeanSpv/Emit/WeldSound.lean`], [#decl("welded_ends"), #decl("welded_finishes")],
    [`LeanSpv/Sbpf/Flat.lean`], [#decl("FlatSbpfProg")],
    [`LeanSpv/Sbpf/FlatBinary.lean`], [#decl("FinalRecord"), #decl("compileFlatSbpfBytes_vulkan_refines_flat")],
    [`LeanSpv/Sbpf/Inline.lean`], [#decl("Fits")],
    [`LeanSpv/Sbpf/InlineSound.lean`], [#decl("fits_of_bounds"), #decl("inline_refines")],
    [`LeanSpv/Sbpf/Size.lean`], [#decl("structurizeSbpf_ids")],
    [`LeanSpv/Sbpf/Soundness.lean`], [#decl("compileSbpf_refines_sbpf")],
    [`LeanSpv/Sbpf/StructurizeSound.lean`], [#decl("structurize_refines")],
    [`LeanSpv/Examples/Wave32BinPrefix.lean`], [#decl("u32_scan_misses_depletion")],
    table.hline())
})
