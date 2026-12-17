module

public import RootTargetWindows

@[expose] public section


@[expose] public section


/-! Time-direction sum inequalities for the actual Borel additive completion.
No closedness is imposed on the completion. Supremum/infimum approximation
replaces an assumption that the endpoints of a nonempty slice are attained. -/
noncomputable section
open MeasureTheory Set
namespace CoreJiaRootTimeDirection
open Erdos361.W0Contract Erdos361.W0Foundations
open CoreJiaRootCompletion Erdos361.Final CoreJiaRootReflection CoreJiaRootWindows
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν : Q}













end CoreJiaRootTimeDirection

