module
public import Erdos361Final.Models
public import LocalPayment.Dense
public import LocalPayment.Quotient
public import LocalPayment.Budget
public import LocalPayment.Gamma3
public import LocalPayment.Gamma5
public import LocalPayment.Gamma8
public import LocalPayment.AllModels
public import LocalPayment.Tail
public import CriticalWindow.RayBudget
public import CriticalWindow.LateArrival
public import CriticalWindow.C9Ray
public import CriticalWindow.C9Tail
public import ZeroFibre.Algebra
public import ZeroFibre.Structure
public import ZeroFibre.Density
public import ZeroFibre.W0Bridge
public import ZeroFibre.Mass
public import ZeroFibre.ModelPayment

@[expose] public section


/-! Existing FAR results, reconciled with the exact final-assembly model and
candidate. The proved local envelope is used only on its verified window.
Full FAR remains the global obligation in Models.lean. -/
set_option linter.unusedSectionVars false
noncomputable section
open Set
namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem TargetAdmissible.toZeroFibre {Ω : Q → Set ℝ} {ν : Q}
    (h : TargetAdmissible Ω ν) : Erdos361.ZeroFibre.TargetAdmissible Ω ν :=
  ⟨h.nonnegative,h.closed,h.origin,h.additive,h.avoids⟩















end Erdos361.Final
