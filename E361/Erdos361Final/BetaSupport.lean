module
public import Erdos361Final.BetaProgress
public import Mathlib.GroupTheory.Index

@[expose] public section


/-! A uniform support obstruction for every binary exponent. -/
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory
namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem TargetAdmissible.nsmul_mem {Ω : Q → Set ℝ} {ν g : Q}
    (hΩ : TargetAdmissible Ω ν) {t : ℝ} (ht : t ∈ Ω g) (n : ℕ) :
    (n:ℝ)*t ∈ Ω (n • g) := by
  induction n with
  | zero => simpa using hΩ.origin
  | succ n ih => simpa [add_nsmul,Nat.cast_add,add_mul] using
      hΩ.additive (n • g) g ((n:ℝ)*t) t ih ht










end Erdos361.Final
