module
public import Erdos361Final.Majority.Optimization

@[expose] public section


set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Erdos361.Final.Majority
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0MeasuredFibers
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

def boundaryFibers (Ω : Q → Set ℝ) (η g : Q) : Set ℝ := Ω g \ ideal Ω η g

theorem boundary_fiber_eq (Ω : Q → Set ℝ) (η g : Q) :
    boundaryFibers Ω η g = Ω g \ Ω (g+η) := by
  ext t
  simp only [boundaryFibers,ideal,mem_sdiff,mem_inter_iff]
  tauto

























end Erdos361.Final.Majority
