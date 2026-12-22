import LeanSpv.Memory.Litmus.Notation
import LeanSpv.Memory.Litmus.Dat3MBarrier
import LeanSpv.Memory.Litmus.Dat3MAtomic
import LeanSpv.Memory.Litmus.Khronos
import LeanSpv.Memory.Litmus.Compute
import LeanSpv.Memory.Litmus.Aliasing
import LeanSpv.Memory.Litmus.Instances

/-!
# Vulkan litmus suite (`LeanSpv.Memory.Litmus`)

* `Notation`: litmus syntax and verdicts, proved by kernel evaluation of the checker.
* `Dat3MBarrier`, `Dat3MAtomic`: the tests of `vendor/dat3m/litmus`.
* `Khronos`: tests of the `spirv.als` regression suite.
* `Compute`: compute-shader patterns, each with the change that breaks it.
* `Aliasing`: one buffer reached through several descriptors and device addresses.
* `Instances`: the general theorems applied to concrete kernels.
-/
