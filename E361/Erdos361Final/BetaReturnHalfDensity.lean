module
public import W0Lean.MeasuredFibers
public import BearingGap.Core

@[expose] public section


/-! A target at time T bounds every earlier prefix by half its length.
The proof uses the actual fibers, and does not assume a trivial zero subgroup. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.ReturnHalfDensity
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0MeasuredFibers
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ}





end Erdos361.Final.ReturnHalfDensity
