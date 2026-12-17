module
public import RootTargetExtendedWindow

@[expose] public section


/-! merged module `RootTargetSingleBand` (cj_cluster): `RootTargetSmallCutoff`, `RootTargetSingleBand` -/

section
-- from `RootTargetSmallCutoff`
@[expose] public section


/-! Small cutoffs with a minimum no larger than half the cutoff.
The other minimum range remains the separate single-band obligation. -/
noncomputable section
open Erdos361.Final
open MeasureTheory Set
namespace CoreJiaRootSmallCutoff
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0EnvelopeLower
open CoreJiaRootWindowEstimates




end CoreJiaRootSmallCutoff
end
end
end

section
-- from `RootTargetSingleBand`
@[expose] public section


/-! The single-band bound for arbitrary finite abelian groups. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace CoreJiaRootSingleBand
open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open Erdos361.W0CentralFilling CoreJiaRootWindows CoreJiaRootExtendedWindow
open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}











end CoreJiaRootSingleBand
end
end
end
