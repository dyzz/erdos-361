module
public import A5Payment.Physical
public import W0Lean.Model

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5Equality
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations Erdos361.A5Payment

/-- The actual II point gives a positive gap, including even companion orders.
No zero-time support restriction is added to the original model. -/
theorem ii_positive_gap {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    {τ : ℝ} (hτ : τ∈D 4 η) (hτ1 : τ<1) :
    ∃ ε : ℝ, 0<ε ∧ ∀ g t, t∈D 0 g → 0<t → ε≤t := by
  have hT : 0<1-τ := by linarith
  have hmiss : 1-τ∉D 0 (0:Q) := by
    simpa using top_anchor hD hτ
  have hA := (scale_zero hD hT hmiss).toW0
  obtain ⟨ε,hε,hgap⟩ := Erdos361.W0Model.positive_gap hA
  refine ⟨(1-τ)*ε,mul_pos hT hε,?_⟩
  intro g t ht ht0
  have hmem : (t/(1-τ))∈{s : ℝ | (1-τ)*s∈D 0 g} := by
    simpa [mul_div_cancel₀ t hT.ne'] using ht
  have hh := hgap g (t/(1-τ)) hmem (div_pos ht0 hT)
  simpa [mul_comm] using (le_div_iff₀ hT).mp hh


end Erdos361.A5Equality
