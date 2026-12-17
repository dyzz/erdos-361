module
public import A5Payment.Reflection
public import A5Payment.CandidateBounds

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

/-- Insert a proved literal candidate bound into the permitted scaled IH.
The final onset theorems below instantiate this with candidate_half/odd_third. -/
theorem zero_early {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {γ : ℝ}
    (hprice : ∀ (r : ℕ) (s : ℝ), 0≤s → s≤1/2 → cyclicCandidate n r s≤γ*s)
    {T t : ℝ} {ζ : ZMod n} (hT : 0<T) (ht : 0≤t) (htT : t≤T/2)
    (hmiss : T∉D 0 ζ) : prefixMass (D 0) t≤γ*t := by
  by_cases ht0 : t=0
  · subst t
    simp only [mul_zero]
    have hh : prefixMass (D 0) 0=0 := by
      unfold prefixMass
      simp [intervalMass_nonpos _ (le_refl (0:ℝ))]
    rw [hh]
  · have hp := zero_scaled_induction hD ih hT (lt_of_le_of_ne ht (Ne.symm ht0)) htT hmiss
    have hc := hprice ζ.val (t/T) (div_nonneg ht hT.le)
      ((div_le_iff₀ hT).mpr (by linarith))
    have hh := mul_le_mul_of_nonneg_left hc hT.le
    have he : T*(γ*(t/T))=γ*t := by field_simp <;> ring
    rw [he] at hh
    exact hp.trans hh

/-- Complete physical top onset for all cyclic companions above half density.
Only the original smaller-modulus induction is a theorem premise. -/
theorem half_top_onset {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2)
    (hhalf : d/2<prefixMass (D 0) d) :
    ∀ g u, u∈D 4 g → 1-2*(d-prefixMass (D 0) d)≤u := by
  have he : 0≤d-prefixMass (D 0) d := sub_nonneg.mpr (prefixMass_le _ hd.le)
  have hm := fun g => (hD.closed 0 (by omega) g).measurableSet
  have ha := fun g h s t hs ht => zero_additive hD (g := g) (h := h) (s := s) (t := t) hs ht
  have hprice : ∀ r s, 0≤s → s≤1/2 → cyclicCandidate n r s≤(1/2:ℝ)*s := by
    intro r s hs hsmax
    simpa [div_eq_mul_inv,mul_comm] using candidate_half n r hs hsmax
  intro g u hu
  by_cases hu1 : 1≤u
  · linarith
  · have hT : 0<1-u := by linarith
    have hmiss := top_anchor hD hu
    have hTd : 1-u<d := by
      by_contra hn
      have hdT : d≤1-u := le_of_not_gt hn
      by_cases hfar : 2*d≤1-u
      · have hh := zero_early hD ih hprice hT hd.le (by linarith) hmiss
        linarith
      · have hmid := missing_prefix_middle hm ha hdT (le_of_lt (lt_of_not_ge hfar)) hmiss
        have hearly := zero_early hD ih hprice hT (by linarith : 0≤1-u-d)
          (by linarith : 1-u-d≤(1-u)/2) hmiss
        linarith
    have hh := missing_prefix_late hm ha hT.le hTd.le hmiss
    linarith

/-- Odd companions include the exact half-density boundary; the strict
reflection exclusion at T>d comes from the proved one-third candidate bound. -/
theorem odd_half_top_onset {n : ℕ} [NeZero n] (hodd : ¬2∣n)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2)
    (hhalf : d/2≤prefixMass (D 0) d) :
    ∀ g u, u∈D 4 g → 1-2*(d-prefixMass (D 0) d)≤u := by
  have he : 0≤d-prefixMass (D 0) d := sub_nonneg.mpr (prefixMass_le _ hd.le)
  have hm := fun g => (hD.closed 0 (by omega) g).measurableSet
  have ha := fun g h s t hs ht => zero_additive hD (g := g) (h := h) (s := s) (t := t) hs ht
  have hprice : ∀ r s, 0≤s → s≤1/2 → cyclicCandidate n r s≤(1/3:ℝ)*s := by
    intro r s hs hsmax
    simpa [div_eq_mul_inv,mul_comm] using candidate_odd_third n r hodd hs hsmax
  intro g u hu
  by_cases hu1 : 1≤u
  · linarith
  · have hT : 0<1-u := by linarith
    have hmiss := top_anchor hD hu
    have hTd : 1-u≤d := by
      by_contra hn
      have hdT : d<1-u := lt_of_not_ge hn
      by_cases hfar : 2*d≤1-u
      · have hh := zero_early hD ih hprice hT hd.le (by linarith) hmiss
        linarith
      · have hmid := missing_prefix_middle hm ha hdT.le (le_of_lt (lt_of_not_ge hfar)) hmiss
        have hearly := zero_early hD ih hprice hT (by linarith : 0≤1-u-d)
          (by linarith : 1-u-d≤(1-u)/2) hmiss
        linarith
    have hh := missing_prefix_late hm ha hT.le hTd hmiss
    linarith

#print axioms half_top_onset
#print axioms odd_half_top_onset
end Erdos361.A5Payment
