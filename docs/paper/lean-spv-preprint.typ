// Mechanized SPIR-V in Lean 4. Build: typst compile --ignore-system-fonts lean-spv-preprint.typ
// verify_paper_claims.py checks this file against claims.toml and the repository.
#set document(title: "Mechanized SPIR-V 1.6, Vulkan Weak Memory, and SIMT-Step Subgroup Semantics in Lean 4, with a Verified sBPF-to-SPIR-V Shader Compiler", author: "Ember Arlynx", date: datetime(year: 2026, month: 12, day: 22))
#set page(paper: "us-letter", margin: (x: 0.75in, y: 0.9in), columns: 2, numbering: "1")
#set columns(gutter: 0.28in)
#set text(font: "Libertinus Serif", size: 9.6pt, lang: "en")
#set par(justify: true, leading: 0.55em, spacing: 0.75em, first-line-indent: 1em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.3em, below: 0.7em, text(size: 11.5pt, it))
#show heading.where(level: 2): it => block(above: 1em, below: 0.55em, text(size: 10pt, it))
#show raw: set text(font: "DejaVu Sans Mono", size: 7.4pt)
#show raw.where(block: true): it => block(width: 100%, inset: (x: 5pt, y: 5pt), stroke: (left: 1.2pt + luma(150)), fill: luma(248), it)
#show figure.caption: set text(size: 8.6pt)
#show figure.where(kind: table): set figure.caption(position: top)
#set table(stroke: none, inset: (x: 4pt, y: 2.6pt))
#show table: set text(size: 8.2pt)
#show table: set par(justify: false)
#show link: set text(fill: rgb("#1a4b8c"))
#let decl(name) = raw(name.replace("_", "_\u{200B}"))
#place(top + center, scope: "parent", float: true, clearance: 1.6em)[
  #text(size: 17pt, weight: "bold")[Mechanized SPIR-V 1.6, Vulkan Weak Memory, and SIMT-Step\ Subgroup Semantics in Lean 4, with a Verified\ sBPF-to-SPIR-V Shader Compiler]
  #v(0.5em)
  #text(size: 11pt)[Ember Arlynx]
  #v(0.1em)
  #text(size: 9pt)[Preprint, December 2026 · #link("https://github.com/emberian/lean-spv")]
]
// BODY

#text(weight: "bold")[Abstract.]
SPIR-V is the binary language in which Vulkan drivers receive GPU programs. Its meaning is spread over a grammar, a set of structured control-flow rules, a subgroup model that the specification leaves open, and an axiomatic weak memory model. We present `lean-spv`, a Lean 4 library that puts these parts into one formal development and proves theorems about the words of `.spv` files. It has a binary codec with round-trip theorems over tables generated from the Khronos grammar; a validator for compute modules whose acceptance is proved to imply structured control flow, SSA dominance and well-typedness; an operational semantics of subgroups after SIMT-Step, with its four synchronization policies; and the Vulkan memory model with a sound and complete checker for finite executions. On top of these we prove five kernels compiled by an unverified compiler correct from their binaries: for all inputs, under every policy and in every execution the memory model allows, they have no undefined behaviour and no data race, and the host reads the specified result. We also give a compiler from flat sBPF bytecode with arbitrary jumps to SPIR-V. It checks its own output, and whenever it returns bytes, a theorem says that they compute what the bytecode computes. The proofs use only Lean's three standard axioms. We state what is assumed, what is only tested, and what the library refuses.

= Introduction

A GPU kernel that sums numbers across a workgroup has to get four things right at once. Its binary has to be well formed. Its branches have to follow SPIR-V's structured control-flow rules, or the lanes of a subgroup may not reconverge where the author expects. Its subgroup operations have to be reached by the lanes that are meant to take part. And its barriers have to carry the right memory semantics, or another subgroup may read a stale value. Each of these is governed by a different document, and each has had its own formal model: an Alloy model of structured control flow @klimis23, a TLA+ model of subgroup execution @simtstep, and Alloy and Cat models of the memory model @khronosmm @tong24. A proof about a kernel needs all four, and it needs them to speak about the same program.

This paper describes a library in which they do. Its contributions are:

+ *One development from words to memory* (@binary to @memory). SPIR-V 1.6 binaries, their validation, subgroup semantics and the Vulkan memory model are defined in Lean 4 and connected by a lifter, so that a theorem can start from an array of 32-bit words and end in what the host reads.
+ *Theorems about compiled kernels* (@kernels). Five kernels, compiled from GLSL by `glslc -O`, are proved safe, race-free and functionally correct from their binaries. The proof rule reduces a whole dispatch to conditions on one invocation at a time.
+ *A compiler with a theorem about its bytes* (@compiler). Flat sBPF programs, irreducible loops included, are compiled to SPIR-V. The structurizer is proved for all programs. The last step to bytes is checked for each program by a checker that is proved sound.
+ *Negative results as theorems.* Kernels without their barrier, with a barrier of the wrong semantics, or with a barrier in divergent control flow are shown to have the race or the undefined behaviour that the rules predict.

We know of no earlier mechanization of SPIR-V in a proof assistant, and our searches in December 2026 found none. Neighbouring languages have been treated: PTX in Lean @koska26, and CUDA-like languages in several systems (@related). The parts we build on are not ours, and our contribution there is to port and join them.

The development has 148 Lean files with about 41,000 lines outside the generated tables, and 1,906 theorems and lemmas. It contains no `sorry`, no added axiom, and neither `native_decide` nor `bv_decide`, so every proof is checked by the Lean kernel. All statements in this paper refer to commit `f0aab71`.

= Binaries and validation <binary>

== Codec

The opcode, operand, capability and decoration tables are generated from the machine-readable grammar that Khronos publishes. A decoder turns words into a raw module and an encoder turns it back. #decl("decodeWords_encodeWords") says that decoding inverts encoding on well-formed modules, and #decl("encodeWords_injective") that two such modules with the same words are equal. These statements are about our decoder. That it reads files as other tools do is tested, against SPIRV-Tools.

== Structured control flow

Klimis et al. found that the prose rules for structured control flow were ambiguous, and gave an Alloy model that the specification has since adopted @klimis23. `LeanSpv/Cfg/StructuredCfg.lean` ports it. Dominance and post-dominance are defined over paths, not as the result of an algorithm. The predicate `StructurallyValid` collects the rules on merge blocks, continue constructs and exits.

A Boolean checker decides it. #decl("checkStructuredCfg_sound") holds without conditions: a graph that the checker accepts is structurally valid. The converse, #decl("checkStructuredCfg_iff"), assumes `certified g`, a computed check that the tables the checker works with are closed. We state the premise because a refusal without it would not prove a module invalid.

The checker takes time cubic in the number of blocks of a function. Functions of up to 350 blocks take seconds, and much larger ones are out of reach.

== The complete validator

#decl("validateVulkanComplete_sound") states what it means for a compute module to be accepted. Its conclusion, #decl("ValidVulkanComplete"), does not mention the checker. It says that the module has the layout, ids, capabilities and environment Vulkan asks for; that each function is structured; that definitions dominate their uses and an `OpPhi` lists each predecessor of its block exactly once; that every instruction satisfies the typing rule of its opcode; and that declarations, decorations, interfaces and the call graph are in order. Types are nominal, as in SPIR-V: two pointer types with different ids are different.

An opcode without a rule is refused. That excludes images, matrices, ray queries and cooperative matrices. Some rules are not checked: alignment and overlap of block members, and the limits of a device, but also smaller ones that fuzzing brought up (@eval), among them repeated decorations, what some decorations may be applied to, and that variables come first in a function. The theorem is one of soundness. We do not claim that every valid module is accepted.

To show that the additional rules matter, `LeanSpv/Binary/ValidateTeeth.lean` gives five malformed binaries and proves that our weaker validator accepts each and the complete one refuses it: a use that its definition does not dominate, a missing and an ill-typed `OpPhi` operand, a branch into a continue construct, and a variable in the wrong storage class.

= Subgroups: SIMT-Step <simt>

Hardware runs the lanes of a subgroup together, but a compiler may move code between them. Chen et al. observe that no GPU language gave subgroups a rigorous semantics, and propose SIMT-Step, in which each class of instruction can be collective, synchronous or independent @simtstep. Its key notion is the _dynamic basic block_, which names one visit of a block by the path that led there and so says which lanes take part in a collective operation.

We define this semantics for the lifted form of SPIR-V. A state has the threads of up to 128 lanes and a byte-addressed memory. A step is chosen by an oracle. The policies of the paper are values of one record:

#figure(caption: [Policies, from the most to the least synchronized. Subgroup operations are collective in all.], table(
  columns: (auto, auto, auto), align: left,
  table.hline(), [*Policy*], [*Control flow*], [*Memory*], table.hline(stroke: 0.5pt),
  [CM, collective memory], [collective], [collective],
  [SM, synchronous memory], [collective], [synchronous],
  [SCF, synchronous control flow], [collective], [independent],
  [SSO, synchronous subgroup operations], [independent], [independent],
  table.hline()))

#decl("exec_mono") proves the order between them: each execution under a policy is one under every weaker policy, with the same final state. It follows that a program safe under SSO is safe under all four (#decl("safe_of_safe_sso")), and this is how the theorems below cover every policy at once. #decl("hierarchy_strict") shows with three small programs that no two policies coincide.

Undefined behaviour is explicit. A state records it when a shift is too wide, a divisor is zero, an access leaves its buffer, a shuffle reads an inactive lane, or not all lanes reach a control barrier. `Safe` means that no execution the policy admits reaches such a state. By itself it says nothing about termination.

The step relation is for one subgroup at a time. How the subgroups of a workgroup meet at barriers is part of the dispatch relation of the next section.

= The Vulkan memory model <memory>

`LeanSpv/Memory/VulkanModel.lean` ports the Khronos Alloy model @khronosmm and was compared with the Cat version of Dat3M @tong24. An execution is a list of events with program order, reads-from and a modification order. The relations for scopes, storage classes, availability and visibility are defined from them. Where Alloy relates whole events, we state coherence for each byte, since overlap is not transitive between accesses of different widths. #decl("coherence_iff_eventLevel") proves the two forms equal when all accesses to a location have the same footprint.

A checker for finite executions is proved sound and complete: by #decl("checkVulkanExec_iff"), it accepts an execution exactly if the execution is consistent and race-free. It runs in the kernel. The library contains 149 checked litmus verdicts, both allowed and forbidden outcomes, drawn from the Khronos and Dat3M suites and our own cases. In a one-time comparison outside the repository, all 173 verdicts of the Khronos Alloy tests agreed.

`VulkanDispatchExec` joins this model to the subgroup semantics. It holds of a dispatch, a policy and an execution if every subgroup runs its program to the end under the policy, the subgroups of a workgroup pass the same barriers and every invocation takes part in each, the events are those of the runs, and the whole is consistent. Reads take their values from the memory model and not from a shared state. Bindings are assumed not to alias.

For programs whose barriers have full workgroup semantics, #decl("epoch_disjoint_dispatch_raceFree_and_deterministic") gives the usual discipline. If conflicting accesses are always separated by a barrier, the execution has no data race, and a read that follows the last write of an earlier epoch returns its value.

Barriers deserve care. `OpControlBarrier` with acquire-release semantics that name workgroup memory orders the two sides, but without availability and visibility a non-coherent write before it and a read after it still race. GLSL's `barrier()` asks for both. The model makes the distinction, and so do our proofs.

= Kernels verified from their binaries <kernels>

== From words to a theorem

A theorem about a kernel starts from the words of its `.spv` file, as a Lean array. The proposition `CompilesTo words entry` says that decoding, validating and lifting them yields the program `entry`. It is proved by evaluation in the kernel. Neither the GLSL source nor the compiler that made the file appears in the statement, so neither has to be trusted.

#decl("kernel_sound") then reduces a dispatch to conditions on one invocation at a time. Its run finishes; it arrives at the same collective operations and barriers as the lanes it should meet; and it writes only words that it owns in the current barrier epoch. From these it concludes that every subgroup is safe under every policy, that no consistent execution of the dispatch has a data race, and that reads return the last write of an earlier epoch.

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

@kerneltable lists the kernels. Each theorem states that the words pass the complete validator, that they lift to the program that is run, that this program is safe under every policy, and that every consistent execution is race-free and gives the stated result. For the scan the last part reads:

```lean
∀ i : Fin 128, R.out (FissionScan.outAt i) =
    word (FissionScan.umin (start.toBitVec +
      FissionScan.feesBefore fee i) cap.toBitVec) ∧
  (start.toNat + (FissionScan.feeList fee i).sum
      < 2 ^ 32 → … )
```

The premise in the second half is needed. The sum is of 32-bit words, and if it wraps, the clamped scan and in-order processing differ. The same trap waits in a related kernel among the examples, which sums amounts to find where a reserve runs out. #decl("u32_scan_misses_depletion") is a counterexample for a 32-bit scan, and that kernel scans in 64 bits.

Specifications were kept apart from the code. The product in the butterfly is characterized as the unique remainder modulo the polynomial (#decl("gfMul_unique")). The BLAKE3 reference is a separate Lean definition, checked on a known vector.

*What these kernels are.* We wrote the shaders for these proofs. The arithmetic of the last two is copied from production shaders and the rest follows production patterns, but the binaries of a shipped system are not proved here. Each dispatch has one workgroup, fixed sizes and full subgroups.

*Are the hypotheses satisfiable?* A theorem about all consistent executions would be empty if there were none. #decl("allReduce_exec") exhibits one for a reduction over two subgroups, found and checked in the kernel, and the library has another for the first kernel of @kerneltable. For the other four we have no such theorem. An executor whose results are tested against independent implementations runs them.

== Kernels that are wrong

The same definitions convict faulty kernels. #decl("noBarrier_races") takes the scan compiled without its barrier, and #decl("bufferBarrier_races") the scan with a barrier that names buffer memory in place of workgroup memory. Both binaries pass the complete validator, and SPIRV-Tools accepts them. For each we give a consistent execution with a data race, in which the second subgroup starts from a stale total. Testing need not reveal the second mistake, since a device may order more than the model demands. `LeanSpv/Verify/KernelTeeth.lean` proves undefined behaviour, under all four policies, for a barrier and a shuffle in divergent control flow.

= From flat bytecode to SPIR-V <compiler>

sBPF is the bytecode of Solana programs: eleven 64-bit registers, a budget of compute units, and jumps to arbitrary instructions. SPIR-V has no arbitrary jumps. A compiler has to find structure or create it.

== Structurizer

`structurize` recognizes conditionals and loops and emits them as such. Where that fails, as with loops that have several entries and jumps that cross, it emits a loop around a tree of comparisons on a program counter kept in a twelfth register. #decl("structurize_refines") says that the result ends as the flat program does: with the same status, and unless the lane ran out of units, with the same registers, memory and units left. It assumes that the program does not use the extra register, has fewer than 2#super[31] instructions, and that ids and buffer indices fit in 32 bits. The heuristics that look for structure play no part in the proof. A wrong guess costs speed.

One difference is inherent. The compiled program pays for a block on entry, so a lane that runs out of units may stop earlier than the flat machine does. Only the status is promised in that case.

== Down to the bytes

The code generator is proved for all inputs and policies at the level of the subgroup semantics. The step to bytes renumbers every id, reorders blocks and passes through access chains. We do not prove this step once and for all. The compiler decodes and lifts its own output, and a checker compares the result with the program it meant to emit, up to names. That is translation validation @pnueli98 with a proved validator: if the check fails, the compiler returns an error and no bytes. The main theorem, #decl("compileFlatSbpfBytes_vulkan_refines_flat"), reads in part:

```lean
theorem compileFlatSbpfBytes_vulkan_refines_flat
  (hv : p.Verified) (hf : p.Fits)
  (h : compileFlatSbpfBytes p opts = .ok bs) :
  ∃ m v k, decodeBytes bs = .ok (.little, m) ∧
    validateVulkan m = .ok v ∧ … ∧
    ∀ (numWg n : Nat) … , 0 < n → … →
      (∀ pol w g, Safe pol …) ∧
      ∀ {pol R ex}, VulkanDispatchExec pol D R ex →
        VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
        ∀ w, w < numWg → ∀ u, u < 32 →
          FinalRecord … (p.eval (inputs w u))
```

For any number of workgroups, any subgroup size, every policy and every consistent execution, there is no undefined behaviour and no data race, and the record of each lane holds the final state of the bytecode machine.

*Not proved.* That the checker accepts every compiled program. It refused none in our tests, but a refusal is possible, and with it the structured control-flow rules could fail for some output of the structurizer. The validator in this theorem is the weaker of our two; the complete one is not part of it.

*The machine.* Lanes load and store aligned 64-bit words in one window. There are no calls, no system calls and no narrower accesses, so deployed Solana programs do not compile. The compiler shows how far the method reaches for irreducible control flow. It is not a replacement for a production toolchain.

= Evaluation <eval>

== Against other tools

The test suite makes 5,238 checks, all of which pass. They compare decoding, validation and lifting with SPIRV-Tools on 19 modules, run rule cases and malformed variants, and check the output of lifted kernels against independent Python implementations. Of the checks, 539 concern the module builder and the compiler, with 174 emitted modules. We ran the suite for this paper on a clean export of the commit; the log is in `evidence/run_tests.log`.

We also mutated valid modules at random and compared the complete validator with `spirv-val` in its Vulkan mode, on 7,500 mutants. Both accept 945 and both refuse 6,491. Seven are refused only here: in each an input variable had lost its built-in decoration, which we refuse on purpose. The other 57 are accepted only here. They break rules that we do not check (@binary), such as the layout of blocks and the uniqueness of decorations.

In an earlier one-time comparison of the control-flow checker with `spirv-val` on 10,000 random and mutated graphs, 9,984 verdicts agreed. Of the 16 others, 14 concern structurally unreachable blocks, which the published model leaves free, and in two our rules are stricter. On 210 production modules and fixtures the complete validator accepted 188 and refused 5: four use cooperative matrices, and `spirv-val` refuses the fifth as well. The other 17 did not finish within eight seconds, for the reason given in @binary.

== On hardware

Theorems about a memory model do not test a driver. We ran 39 compiled sBPF shaders, among them loops with two entries, on an AMD Radeon RX 6750 XT with the open-source RADV driver and on the software driver llvmpipe. Every output buffer was exactly the one the Lean semantics predicts. This run is recorded in `evidence/recorded-measurements.md` and was not repeated for the paper. The compiler has not been run on NVIDIA hardware.

== Cost

Proofs by evaluation have a price. Checking the BLAKE3 kernel's validation takes minutes of build time. We had to restate its source without the `do { … } while (false)` idiom around macros, because that produces 135 blocks, too many for the cubic control-flow check to evaluate in the kernel.

= What has to be trusted <trust>

- *The Lean kernel*, with the axioms `propext`, `Classical.choice` and `Quot.sound`. The library's gates reject any theorem that depends on others.
- *The definitions.* The semantics are our reading of the specification and of two published models. Agreement with Khronos's tools and tests is evidence, and we found one of our own errors this way: a first version applied structural dominance to SSA uses and so refused valid modules.
- *Drivers and hardware.* The theorems end at the Vulkan memory model and SIMT-Step. Whether a given device implements them is a separate question. The authors of SIMT-Step report that a few devices show unusual behaviour @simtstep.
- *Not* `glslc`, whose output is checked, and *not* our emitter, for the programs that pass its check.

When the emitted shader is used outside Lean, one also relies on Lean's compiler, which turns `compileFlatSbpfBytes` into an executable, and on the tool that writes the file.

= Related work <related>

*Models we build on.* The structured control-flow rules are those of Klimis et al. @klimis23, the subgroup semantics is that of Chen et al. @simtstep, and the memory model is that of Khronos @khronosmm, which Tong et al. integrated into the Dartagnan model checker, where they found errors in the original Vulkan and PTX models @tong24. These are models for bounded or automatic analysis. We trade automation for theorems about all inputs and sizes of execution.

*Proof assistants.* Koska et al. formalize PTX in Lean, with acquire-release synchronization and tensor cores, and prove kernels for matrix multiplication and attention @koska26. LARK proves kernels generated by language models equivalent to PyTorch references, with exact arithmetic @lark26. Both address NVIDIA's languages. Our work differs in the language, in its use of the binary as the subject of the theorem, and in the treatment of control-flow validity and of subgroup policies. It has no floating point, which both of them need for their applications. Kuiper embeds a GPU language in F#super[★] with a separation logic, and extracts efficient CUDA @kuiper. It verifies programs at the source and trusts what compiles them. It also scales to far richer kernels than ours.

*Automatic verifiers.* GPUVerify @gpuverify and Faial @faial check kernels for data races and need little or no proof effort. They are the better choice when race freedom is the question.

*Verified compilers.* CompCert @compcert and CakeML @cakeml prove compilers for all programs down to assembly or machine code. Our structurizer and code generator are proved in that style, and the last step follows translation validation @pnueli98.

= Conclusion

The grammar, control-flow rules, subgroup semantics and memory model of SPIR-V fit into one mechanized development, and theorems about real binaries can be proved in it. The clearest next steps are a control-flow checker that is not cubic, a proof that the emitter's check always succeeds, and kernels as they are shipped, with floating point.

*Artifact.* The library is at #link("https://github.com/emberian/lean-spv") under the MIT and Apache 2.0 licences. `docs/paper/verify_paper_claims.py` checks the declarations, figures and files named here against the pinned commit.

*Use of AI.* The Lean code, proofs and tests, and the text of this paper, were written largely with AI models under the author's direction, chiefly Anthropic's Claude Opus 5.6 and in part Google's Gemini 4 Carbon. The commits name them. The proofs do not rest on trust in these models, since the Lean kernel checks them. The definitions and statements do need human review.

#bibliography("refs.yml", style: "association-for-computing-machinery", title: "References")
