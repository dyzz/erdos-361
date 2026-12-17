module
public import A5Payment.Physical
public import W0Lean.MeasuredFibers

@[expose] public section


set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open Erdos361.W0MeasuredFibers
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Symmetric strip bound for the actual additive family, at any target label. -/
theorem missing_strip {A : Q → Set ℝ}
    (hm : ∀ g, MeasurableSet (A g))
    (ha : ∀ g h s t, s∈A g → t∈A h → s+t∈A (g+h))
    {T a b : ℝ} {ζ : Q} (hab : a≤b) (hT : a+b=T) (hmiss : T∉A ζ) :
    (∫ t in a..b, density A t) ≤ (b-a)/2 := by
  apply pair_integral_bound hm hab ζ
  intro t _ g ht hr
  apply hmiss
  have h := ha g (ζ-g) t (a+b-t) ht hr
  convert h using 1 <;> simp <;> linarith

/-- The actual prefix mass controls every subsequent strip by its length. -/
theorem prefix_tail_capacity {A : Q → Set ℝ}
    (hm : ∀ g, MeasurableSet (A g)) {s d : ℝ} (hs : 0≤s) (hsd : s≤d) :
    prefixMass A d ≤ prefixMass A s + (d-s) := by
  have hi := density_integrable hm s d
  have hb := intervalIntegral.integral_mono_on hsd hi
    (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => density_le_one A t)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hm 0 s) hi
  rw [integral_eq_prefix hm hs, integral_eq_prefix hm (hs.trans hsd)] at he
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hb
  linarith

/-- Third branch of REFLECT, proved directly from original measurable fibers. -/
theorem missing_prefix_late {A : Q → Set ℝ}
    (hm : ∀ g, MeasurableSet (A g))
    (ha : ∀ g h s t, s∈A g → t∈A h → s+t∈A (g+h))
    {T d : ℝ} {ζ : Q} (hT : 0≤T) (hTd : T≤d) (hmiss : T∉A ζ) :
    prefixMass A d ≤ d-T/2 := by
  have hhalf := missing_strip hm ha (a := 0) (b := T) hT (by ring) hmiss
  rw [integral_eq_prefix hm hT] at hhalf
  have htail := prefix_tail_capacity hm hT hTd
  linarith

/-- The middle REFLECT branch before inserting the allowed smaller-modulus bound.
The lower prefix is an actual prefix, not a new supplied mass function. -/
theorem missing_prefix_middle {A : Q → Set ℝ}
    (hm : ∀ g, MeasurableSet (A g))
    (ha : ∀ g h s t, s∈A g → t∈A h → s+t∈A (g+h))
    {T d : ℝ} {ζ : Q} (hdT : d≤T) (hTd : T≤2*d) (hmiss : T∉A ζ) :
    prefixMass A d ≤ prefixMass A (T-d)+d-T/2 := by
  have hhalf := missing_strip hm ha (a := T-d) (b := d)
    (by linarith) (by ring) hmiss
  have he := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hm 0 (T-d)) (density_integrable hm (T-d) d)
  rw [integral_eq_prefix hm (by linarith : 0≤T-d),
    integral_eq_prefix hm (by linarith : 0≤d)] at he
  linarith

/-- The exact mass equality for the full time-scaled actual family. -/
theorem scaled_prefix {A : Q → Set ℝ} (hm : ∀ g, MeasurableSet (A g))
    {T d : ℝ} (hT : 0<T) (hd : 0≤d) :
    prefixMass (fun g => {t : ℝ | T*t∈A g}) (d/T) = prefixMass A d / T := by
  have hms (g : Q) : MeasurableSet {t : ℝ | T*t∈A g} :=
    (hm g).preimage (measurable_const.mul measurable_id)
  rw [← integral_eq_prefix hms (div_nonneg hd hT.le), ← integral_eq_prefix hm hd]
  have hr (t : ℝ) : density (fun g => {x : ℝ | T*x∈A g}) t = density A (T*t) := by
    classical
    unfold density occupancy
    congr 1
  simp_rw [hr]
  rw [intervalIntegral.integral_comp_mul_left _ (ne_of_gt hT)]
  have he : T*(d/T)=d := mul_div_cancel₀ d (ne_of_gt hT)
  rw [mul_zero, he]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The permitted full smaller-modulus induction, with all actual targets. -/
def SmallerUpper (N : ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q], q<N → ∀ (ζ : ZMod q) (A : ZMod q → Set ℝ),
    TargetAdmissible A ζ → ∀ s : ℝ, 0<s → s≤1/2 →
      prefixMass A s ≤ cyclicCandidate q ζ.val s

/-- This is a genuine call of the original induction at n, with the new anchor
label and physical dilation retained. It does not assume a reflection theorem. -/
theorem zero_scaled_induction {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ}
    (hD : Layered 4 η D) (ih : SmallerUpper (5*n))
    {T t : ℝ} {ζ : ZMod n} (hT : 0<T) (ht : 0<t) (htT : t≤T/2)
    (hmiss : T∉D 0 ζ) :
    prefixMass (D 0) t ≤ T * cyclicCandidate n ζ.val (t/T) := by
  have hmod : n<5*n := by have := NeZero.pos n; omega
  have hscaled := scale_zero hD hT hmiss
  have hh := ih n hmod ζ _ hscaled (t/T) (div_pos ht hT)
    ((div_le_iff₀ hT).mpr (by linarith))
  rw [scaled_prefix (fun g => (hD.closed 0 (by omega) g).measurableSet) hT ht.le] at hh
  exact (div_le_iff₀ hT).mp hh |>.trans_eq (mul_comm _ _)

#print axioms missing_prefix_late
#print axioms missing_prefix_middle
#print axioms scaled_prefix
#print axioms zero_scaled_induction
end Erdos361.A5Payment
