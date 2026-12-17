module
public import LocalPayment.AllModels

@[expose] public section


/-! The all-model large-order FAR theorem now has no LocalPayment or
BearingRealization premise. Small odd prime-power orders remain unresolved. -/
noncomputable section
namespace Erdos361.LocalStability
open Erdos361.W0Contract Erdos361.ZeroFibre Erdos361.BearingGap
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}




end Erdos361.LocalStability
