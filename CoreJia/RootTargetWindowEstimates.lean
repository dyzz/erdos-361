module

public import RootTargetCarrier

@[expose] public section


@[expose] public section


/-! Quantitative consequences of the actual window inequality, used by the
small-parameter parts of W0. -/
noncomputable section
open MeasureTheory Set
namespace CoreJiaRootWindowEstimates
open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open CoreJiaRootWindows
open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}












end CoreJiaRootWindowEstimates
