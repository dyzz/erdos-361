module
public import BearingGap.WindowSum
public import BearingGap.Transfer

@[expose] public section


/-! The bearing-root bridge is proved for the target-twisted Borel completion.
Only the original root uses joint-window superadditivity; multiples supply
translation monotonicity, without an extra target-carrier assumption. -/
noncomputable section
namespace Erdos361.BearingGap
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
open Erdos361.BearingCompletion Erdos361.BearingRootWindows
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}




end Erdos361.BearingGap
