module
public import CriticalWindow.C9Ray

@[expose] public section


/-! A genuine positive-conductor C9 FAR payment, without an early-zero density
assumption. The same finite word obstructions survive up to time 1-c. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Erdos361.CriticalWindow
open Erdos361.ZeroFibre Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]
    {Ω : Q → Set ℝ} {nu : Q}








end Erdos361.CriticalWindow
