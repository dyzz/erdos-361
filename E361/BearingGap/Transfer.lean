module
public import BearingGap.Coverage
public import BearingGap.Core

@[expose] public section


noncomputable section
open Set
namespace Erdos361.BearingGap
open Erdos361.ZeroFibre Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}


/-- Open local stability bridge for the full original model. -/
def LocalPayment (Ω : Q → Set ℝ) : Prop :=
  ¬FarTemplates (prefixMass Ω) → prefixMass Ω D≤S0





end Erdos361.BearingGap
