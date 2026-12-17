module
public import W0Lean.Contract
public import W0Lean.Foundations
public import ZeroFibre.Algebra

@[expose] public section


/-! Real, closed, additive fibers with the original nonzero target.
The direct W0 branch calls the proved W0 theorem, not a new assumption.
The saturated-tail construction and word semantics hold for any finite
abelian group. No prime-power classification is presumed here. -/
noncomputable section
open Set
namespace Erdos361.ZeroFibre
open Erdos361.W0Contract Erdos361.W0Foundations

structure TargetAdmissible {Q : Type*} [AddCommGroup Q]
    (Ω : Q → Set ℝ) (nu : Q) : Prop where
  nonnegative : ∀ g t, t ∈ Ω g → 0 ≤ t
  closed : ∀ g, IsClosed (Ω g)
  origin : (0 : ℝ) ∈ Ω 0
  additive : ∀ g h s t, s ∈ Ω g → t ∈ Ω h → s + t ∈ Ω (g + h)
  avoids : (1 : ℝ) ∉ Ω nu

variable {Q : Type*} [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}











end Erdos361.ZeroFibre
