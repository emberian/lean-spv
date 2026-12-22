import LeanSpv.Core.Types
import LeanSpv.Grammar.Generated

/-!
# The shared core types agree with the Khronos tables

`StorageClass`, `Scope`, `GroupOp` and `MemSemMask` are written by hand in `LeanSpv.Core.Types`.
Each of their named values is checked here against the generated enumerant table.
-/

namespace LeanSpv.Grammar

open LeanSpv.Core

/-- The canonical name of `w` in an enumerant table. -/
def enumerantName? (rows : List EnumerantInfo) (w : UInt32) : Option String :=
  (rows.find? (·.value == w)).map (·.name)

theorem storageClass_agrees :
    [Core.StorageClass.uniformConstant, .input, .uniform, .output, .workgroup, .crossWorkgroup,
      .private_, .function, .generic, .pushConstant, .atomicCounter, .image, .storageBuffer,
      .physicalStorageBuffer].map (fun c => enumerantName? StorageClass.enumerants c.toWord) =
    ["UniformConstant", "Input", "Uniform", "Output", "Workgroup", "CrossWorkgroup", "Private",
      "Function", "Generic", "PushConstant", "AtomicCounter", "Image", "StorageBuffer",
      "PhysicalStorageBuffer"].map some := by decide

theorem scope_agrees :
    [Core.Scope.crossDevice, .device, .workgroup, .subgroup, .invocation, .queueFamily].map
      (fun s => enumerantName? Scope.enumerants s.toWord) =
    ["CrossDevice", "Device", "Workgroup", "Subgroup", "Invocation", "QueueFamily"].map some := by
  decide

theorem memorySemantics_agrees :
    [MemSemMask.none, .acquire, .release, .acquireRelease, .sequentiallyConsistent, .uniformMemory,
      .subgroupMemory, .workgroupMemory, .crossWorkgroupMemory, .atomicCounterMemory, .imageMemory,
      .outputMemory, .makeAvailable, .makeVisible, .volatile_].map
      (fun m => enumerantName? MemorySemantics.enumerants m.bits) =
    ["Relaxed", "Acquire", "Release", "AcquireRelease", "SequentiallyConsistent", "UniformMemory",
      "SubgroupMemory", "WorkgroupMemory", "CrossWorkgroupMemory", "AtomicCounterMemory",
      "ImageMemory", "OutputMemory", "MakeAvailable", "MakeVisible", "Volatile"].map some := by
  decide

/-- The word of a `GroupOp`, fixed by the names in the Khronos table. -/
def groupOpWord : GroupOp → UInt32
  | .reduce => 0
  | .inclusiveScan => 1
  | .exclusiveScan => 2
  | .clusteredReduce => 3

theorem groupOperation_agrees :
    [GroupOp.reduce, .inclusiveScan, .exclusiveScan, .clusteredReduce].map
      (fun g => enumerantName? GroupOperation.enumerants (groupOpWord g)) =
    ["Reduce", "InclusiveScan", "ExclusiveScan", "ClusteredReduce"].map some := by decide

#leanspv_verify_axioms storageClass_agrees
#leanspv_verify_axioms scope_agrees
#leanspv_verify_axioms memorySemantics_agrees
#leanspv_verify_axioms groupOperation_agrees

end LeanSpv.Grammar
