module
public import Erdos361.Paper.Assembly
public import Erdos361.Paper.ScalarRelative
public import Erdos361.Paper.Counts
public import Erdos361.Paper.KernelTwo
public import Erdos361.Paper.RowsUpper
public import Erdos361.Model.DiscreteBridge
public import Erdos361.Entry.Unified.LowerBound
public import Erdos361.Entry.Unified.Bridges

@[expose] public section


/-!
# The main theorem along the paper

Every input of `erdos361_of_paper` is supplied here; no hypothesis remains.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final

namespace Erdos361.Paper

/-- §§7–8: prime kernels in the upper window. -/
theorem upperKernel : UpperKernel := upperKernel_of_rows upperRowsOfFailure upperCount

/-- §10: kernels of order 2. -/
theorem lowKernelTwo : LowKernelTwo := lowKernelTwo_of_rows lowRowsOfFailure

/-- §10: kernels of order 3. -/
theorem lowKernelThree : LowKernelThree := lowKernel_of_rows lowRowsOfFailure lowCount_three

/-- §12: kernels of order 5 and 7. -/
theorem lowKernelFiveSeven : LowKernelFiveSeven :=
  lowKernel_of_rows lowRowsOfFailure lowCount_five_seven

/-- §11: kernels of order at least 11. -/
theorem lowKernelLarge : LowKernelLarge := lowKernel_of_rows lowRowsOfFailure lowCount_large

/-- **Theorem 1.1** (`thm:main`), proved along the paper. -/
theorem erdos361_paper : Erdos361Asymptotic :=
  erdos361_of_paper scalarRelative upperKernel lowKernelTwo lowKernelThree lowKernelFiveSeven
    lowKernelLarge Erdos361.Closure.discreteModelBridge Erdos361.Unified.candidateLowerBound
    Erdos361.Unified.distinctSumBridge Erdos361.Unified.reflectionBridge
    Erdos361.Unified.largeCutoffBridge

end Erdos361.Paper
end
