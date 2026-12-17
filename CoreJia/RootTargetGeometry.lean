module
public import RootTargetCompletion

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought
@[expose] public section
noncomputable section
open Set
open scoped Pointwise
namespace CoreJiaRootGeometry
open Erdos361.W0AnchorProjection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- An actual additive source; Borel completion need not be closed. -/
structure Source (M : Q → Set ℝ) (ν : Q) : Prop where
  origin : (0:ℝ) ∈ M 0
  additive : ∀ g h s t, s ∈ M g → t ∈ M h → s+t ∈ M (g+h)
  avoids : (1:ℝ) ∉ M ν

variable {M : Q → Set ℝ} {ν : Q}


theorem multiple_mem (hM : Source M ν) {a : ℝ} {σ : Q}
    (hr : a ∈ M σ) (n : ℕ) : (n:ℝ)*a ∈ M (n • σ) := by
  induction n with
  | zero => simpa using hM.origin
  | succ n ih =>
    simpa [Nat.cast_add, Nat.cast_one, add_mul, add_nsmul] using
      hM.additive (n • σ) σ ((n:ℝ)*a) a ih hr







end CoreJiaRootGeometry
