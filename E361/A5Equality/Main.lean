module
public import A5Equality.Gap
public import A5Equality.StrictHalf
public import A5Payment.FirstReflection
public import A5Payment.Arithmetic

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5Equality
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open Erdos361.A5Payment

/-- The original II witness supplies the gap used in the strictly scaled
H-one bound at any other actual missing target and actual time budget. -/
theorem ii_strict_scaled_half {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    {τ : ℝ} (hτ : τ∈D 4 η) (hτ1 : τ<1)
    {T d : ℝ} {ζ : ZMod n} (hd : 0<d) (hdT : d≤T)
    (hmiss : T∉D 0 ζ) : prefixMass (D 0) d<d/2 := by
  have hT : 0<T := hd.trans_le hdT
  obtain ⟨a,ha,hgap⟩ := ii_positive_gap hD hτ hτ1
  have hA := scale_zero hD hT hmiss
  have hgapA : ∀ g t, t∈{s : ℝ | T*s∈D 0 g} → 0<t → a/T≤t := by
    intro g t ht ht0
    exact (div_le_iff₀ hT).mpr (by simpa [mul_comm] using hgap g (T*t) ht (mul_pos hT ht0))
  have hh := strict_half hA (div_pos ha hT) (div_pos hd hT)
    ((div_le_one hT).mpr hdT) hgapA
  rw [scaled_prefix (fun g => (hD.closed 0 (by omega) g).measurableSet) hT hd.le] at hh
  have hmul := (div_lt_iff₀ hT).mp hh
  have he : (d/T/2)*T=d/2 := by field_simp
  rw [he] at hmul
  exact hmul

/-- No actual top root can occur at or before 1-d at the II equality boundary. -/
theorem ii_equal_top_onset {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    {τ : ℝ} (hτ : τ∈D 4 η) (hτ1 : τ<1)
    {d : ℝ} (hd : 0<d) (heq : prefixMass (D 0) d=d/2) :
    ∀ g u, u∈D 4 g → 1-d<u := by
  intro g u hu
  by_contra hn
  have hdu : d≤1-u := by linarith [le_of_not_gt hn]
  have hh := ii_strict_scaled_half hD hτ hτ1 hd hdu (top_anchor hD hu)
  rw [heq] at hh
  exact (lt_irrefl _ hh)

/-- Existing onset payment, reproduced with all proved geometric dependencies.
This is the proof of the formerly private half_from_onset, not a new premise. -/
theorem onset_payment {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    {d : ℝ} (hd : 0<d) (hdmax : d≤1/2) (hx : d/2≤prefixMass (D 0) d)
    (htop : ∀ g t, t∈D 4 g → 1-2*(d-prefixMass (D 0) d)≤t) :
    layerMass 4 D d≤stair 5 d := by
  let e := d-prefixMass (D 0) d
  have he0 : 0≤e := sub_nonneg.mpr (prefixMass_le _ hd.le)
  have hemax : e≤d/2 := by dsimp [e]; linarith
  have hr := actual_hole_rows hD hd.le hdmax (by linarith : 2*e≤d) rfl htop
  have hs := support_rows hD hd hdmax hemax htop
  have href : 1/4≤d → prefixMass (D 1) d≤max (e/2) (d-1/4) := by
    intro hquarter
    exact first_reflection_row hD hquarter hdmax he0 hemax htop
  have hraw := half_arithmetic hd hdmax he0 hemax
    (prefixMass_nonneg (D 1) d) (prefixMass_nonneg (D 2) d) (prefixMass_nonneg (D 3) d)
    (prefixMass_layer_mono hD (by omega : 2≤3) (by omega) d) hs.1 hs.2.1 href hr.1 hr.2 hs.2.2
  have he : d-e=prefixMass (D 0) d := by dsimp [e]; ring
  rw [he] at hraw
  simpa [layerMass,Finset.sum_range_succ,add_assoc] using hraw

/-- II half-density equality on the original Layered 4 object, all companion
orders. No SmallerUpper, CoreJia, PPU, gap, collar or core lemma premise. -/
theorem ii_half_density_equality {n : ℕ} [NeZero n]
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    {d : ℝ} (hd : 0<d) (hdmax : d≤1/2)
    (heq : prefixMass (D 0) d=d/2)
    (hII : ∃ τ : ℝ, τ∈D 4 η ∧ τ<1) :
    layerMass 4 D d≤stair 5 d := by
  obtain ⟨τ,hτ,hτ1⟩ := hII
  apply onset_payment hD hd hdmax heq.ge
  intro g u hu
  have hh := ii_equal_top_onset hD hτ hτ1 hd heq g u hu
  rw [heq]
  linarith

#print axioms ii_half_density_equality
end Erdos361.A5Equality
