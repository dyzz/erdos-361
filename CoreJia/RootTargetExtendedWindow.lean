module

public import RootTargetWindowEstimates

@[expose] public section


@[expose] public section


/-! Stronger cutoff exclusion used by the single-band argument.
The strict cutoff 1+s is essential: equality is not asserted. -/
noncomputable section
open MeasureTheory Set
namespace CoreJiaRootExtendedWindow

open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open CoreJiaRootWindows CoreJiaRootWindowEstimates
open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}





end CoreJiaRootExtendedWindow
