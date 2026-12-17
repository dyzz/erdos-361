module
public import A5Payment.Reflection

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Low
open Erdos361.W0Contract Erdos361.A5Payment

/-- Extend an affine prefix bound to the actual CLOSED endpoint, using the
proved original tail-capacity estimate. No Riemann-integrability premise. -/
theorem prefix_closed_endpoint {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {A : Q → Set ℝ} (hm : ∀ g,MeasurableSet (A g))
    {a b s c : ℝ} (ha : 0≤a) (hab : a<b) (hs : 0≤s)
    (hbound : ∀ t,a≤t → t<b → prefixMass A t≤s*t+c) :
    prefixMass A b≤s*b+c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := min (ε/2) ((b-a)/2)
  have hδ : 0<δ := lt_min (by linarith) (by linarith)
  have hδa : δ≤(b-a)/2 := min_le_right _ _
  have hδε : δ≤ε/2 := min_le_left _ _
  have hta : a≤b-δ := by linarith
  have ht0 : 0≤b-δ := le_trans ha hta
  have hb := hbound (b-δ) hta (by linarith)
  have ht := prefix_tail_capacity hm ht0 (by linarith : b-δ≤b)
  have hmuls : s*(b-δ)≤s*b := mul_le_mul_of_nonneg_left (by linarith) hs
  linarith
end Erdos361.A5Low
