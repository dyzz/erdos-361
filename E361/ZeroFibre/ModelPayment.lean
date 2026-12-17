module
public import ZeroFibre.Mass
public import ZeroFibre.TailMass
public import ZeroFibre.OddPayment
public import ZeroFibre.Socle

@[expose] public section


/-! Closed model-level compensation theorems. No short-tail hypothesis,
finite-window certificate, or W0 conclusion is assumed. -/
noncomputable section
open Set MeasureTheory
namespace Erdos361.ZeroFibre
open Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}





end Erdos361.ZeroFibre
