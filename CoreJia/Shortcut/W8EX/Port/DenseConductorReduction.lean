module
-- W8EX port: verbatim copy of `CoreJia.DenseConductorReduction` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.ModelRestriction
public import Shortcut.W8EX.Port.HalfDensityRays

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! A conditional reduction of the complete original P07 domain to payment
from an actual full-label conductor. No smallest-window assumption is used.
The remaining `ConductorPayment` hypothesis is explicit: this file does NOT
prove DenseSmall or remove its Assembly parameter. No Core-I input is used.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.DenseConductorReduction
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open CoreJia.DenseConductor CoreJia.ActualConductor CoreJia.HalfDensityRays

/-- The precise remaining mathematical payment obligation. This is a stated
hypothesis of the reduction, not an axiom or a proved paper input. -/
def ConductorPayment : Prop :=
  ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), X.d ≤ 1/3 → X.d/2 ≤ X.bottomMass →
    (∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) → X.Paid

/-- Strict density at every slightly later cutoff gives the exact conductor
at the original cutoff. Only the source cutoff is enlarged; no score or
ordinary supremum is perturbed, and the conductor endpoint is recovered by
closedness. This lemma has no d≤1/3 or smallest-window hypothesis. -/
theorem ray_of_strict_right_density {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (D : Q → Set ℝ) (hzero : (0 : ℝ) ∈ D 0)
    (hc : ∀ g, IsClosed (D g))
    (hadd : ∀ g h s t, s ∈ D g → t ∈ D h → s+t ∈ D (g+h))
    {d : ℝ} (hd : 0 < d)
    (hright : ∀ e : ℝ, d < e → e/2 < prefixMass D e) :
    ∀ g, Ici (2*(d-prefixMass D d)) ⊆ D g := by
  let L : ℝ := 2*(d-prefixMass D d)
  intro g
  have hsub : Ioi L ⊆ D g := by
    intro t ht
    have htL : L < t := ht
    let e : ℝ := d+(t-L)/4
    have hde : d < e := by dsimp only [e]; linarith
    have hmono := prefixMass_mono D hde.le
    have he : e = d+(t-L)/4 := rfl
    have hL : L = 2*(d-prefixMass D d) := rfl
    have hthreshold : 2*(e-prefixMass D e) ≤ t := by linarith
    exact ray_of_strict_half_density D hzero hc hadd
      (hd.trans hde) (hright e hde) g hthreshold
  have hclosed := closure_minimal hsub (hc g)
  simpa only [closure_Ioi] using hclosed

variable {q ℓ : ℕ} [NeZero q]

/-- Restriction to actual zero-time labels turns the entire original bottom
on that subgroup into full nonnegative rays, with no point added. -/
theorem restricted_bottom_eq_Ici_zero (X : Model q ℓ) (H : AddSubgroup (ZMod q))
    (hη : X.eta ∈ H) (hu : ∀ g, IsUpperSet (X.layers 0 g))
    (hzero : ∀ g, g ∈ H → (0 : ℝ) ∈ X.layers 0 g) :
    ∀ g, (ModelRestriction.restrict X H hη).layers 0 g = Ici 0 := by
  intro g
  apply Set.Subset.antisymm
  · intro t ht
    exact X.valid.nonnegative 0 (Nat.zero_le _) (ModelRestriction.embedding H g) t ht
  · intro t ht
    have hg : ModelRestriction.embedding H g ∈ H :=
      (ModelRestriction.labelEquiv H g).property
    exact hu _ ht (hzero _ hg)

/-- The restricted bottom has mass exactly d in its OWN genuine cyclic
normalization. Original mass is not silently identified with this value. -/
theorem restricted_bottom_mass (X : Model q ℓ) (H : AddSubgroup (ZMod q))
    (hη : X.eta ∈ H) (hu : ∀ g, IsUpperSet (X.layers 0 g))
    (hzero : ∀ g, g ∈ H → (0 : ℝ) ∈ X.layers 0 g) :
    (ModelRestriction.restrict X H hη).bottomMass = (ModelRestriction.restrict X H hη).d := by
  have he := restricted_bottom_eq_Ici_zero X H hη hu hzero
  have hcard : (Fintype.card (ZMod (Nat.card H)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  change prefixMass ((ModelRestriction.restrict X H hη).layers 0) X.d = X.d
  unfold prefixMass
  simp_rw [he, intervalMass_ray le_rfl X.positive.le]
  simp only [sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- The flat zero-clock branch uses an actual subgroup ray when eta is
outside H. Inside H, the unchanged full-axis restriction has zero conductor
and its proved payment transfers back with the exact score/ordinary factors. -/
theorem paid_of_flat_prefix (hpay : ConductorPayment) (X : Model q ℓ)
    (hwindow : X.d ≤ 1/3) (hu : ∀ g, IsUpperSet (X.layers 0 g))
    (hflat : ∀ g, X.d ∈ X.layers 0 g → (0 : ℝ) ∈ X.layers 0 g) : X.Paid := by
  classical
  have hadd : ∀ g h s t, s ∈ X.layers 0 g → t ∈ X.layers 0 h →
      s+t ∈ X.layers 0 (g+h) := by
    intro g h s t hs ht
    simpa using X.valid.additive 0 0 (Nat.zero_le _) (Nat.zero_le _) g h s t hs ht
  let H : AddSubgroup (ZMod q) := zeroLabels (X.layers 0) X.valid.origin hadd
  have hsupport : HalfSupport.prefixLabels X ⊆ H := by
    rintro g ⟨t, ht, htd⟩
    exact hflat g (hu g htd ht)
  by_cases hη : X.eta ∈ H
  · let Y : Model (Nat.card H) ℓ := ModelRestriction.restrict X H hη
    have hzero : ∀ g, g ∈ H → (0 : ℝ) ∈ X.layers 0 g := by
      intro g hg
      exact hg
    have hbot : ∀ g, Y.layers 0 g = Ici 0 :=
      restricted_bottom_eq_Ici_zero X H hη hu hzero
    have hmass : Y.bottomMass = Y.d := restricted_bottom_mass X H hη hu hzero
    have hray : ∀ g, Ici (2*(Y.d-Y.bottomMass)) ⊆ Y.layers 0 g := by
      intro g
      rw [hmass, sub_self, mul_zero]
      exact (hbot g).symm.subset
    have hpaid : Y.Paid := hpay (Nat.card H) ℓ Y hwindow
      (by rw [hmass]; linarith [Y.positive]) hray
    exact ModelRestriction.paid_of_restrict X H hη hsupport hpaid
  · apply HalfSupport.paid_of_prefix_subgroup X H hη
    intro g t ht htd
    exact hsupport ⟨t, ht, htd⟩

/-- All of the original P07 boundary cases reduce to the one explicit
conductor payment obligation. The original d≤1/3 endpoint is retained.
This theorem is CONDITIONAL and does not itself discharge DenseSmall. -/
theorem denseSmall_of_conductor_payment (hpay : ConductorPayment) : CoreJia.DenseSmall := by
  intro q ℓ inst X hwindow hdense
  have hadd : ∀ g h s t, s ∈ X.layers 0 g → t ∈ X.layers 0 h →
      s+t ∈ X.layers 0 (g+h) := by
    intro g h s t hs ht
    simpa using X.valid.additive 0 0 (Nat.zero_le _) (Nat.zero_le _) g h s t hs ht
  have hpayer := hpay q ℓ X hwindow hdense
  by_cases hstrict : X.d/2 < X.bottomMass
  · exact hpayer (ray_of_strict_half_density (X.layers 0) X.valid.origin
      (fun g => X.valid.closed 0 (Nat.zero_le _) g) hadd X.positive hstrict)
  have hp : 0 < X.bottomMass := by linarith [X.positive]
  obtain ⟨g, t, ht, ht0, _⟩ := prefix_positive_point (X.layers 0) hp
  rcases small_clocks_or_minimum (X.layers 0)
      (fun g => X.valid.closed 0 (Nat.zero_le _) g) ⟨g, t, ht0, ht⟩ with
      hclocks | ⟨a, h, ha, haD, hmin⟩
  · have hzero_ray : Ici 0 ⊆ X.layers 0 0 :=
      zero_ray_of_small_labelled_clocks X.valid.origin
        (X.valid.closed 0 (Nat.zero_le _) 0) hadd hclocks
    have hu := fibres_upper_of_zero_ray hadd hzero_ray
    rcases half_density_upper_dichotomy (X.layers 0)
        (fun g => X.valid.closed 0 (Nat.zero_le _) g)
        (X.valid.nonnegative 0 (Nat.zero_le _)) hu X.positive hdense with hright | hflat
    · exact hpayer (ray_of_strict_right_density (X.layers 0) X.valid.origin
        (fun g => X.valid.closed 0 (Nat.zero_le _) g) hadd X.positive hright)
    · exact paid_of_flat_prefix hpay X hwindow hu hflat
  · exact hpayer (ray_of_positive_minimum (X.layers 0) X.valid.origin
      (fun g => X.valid.closed 0 (Nat.zero_le _) g) hadd X.positive ha haD hmin hdense)

end Shortcut.W8EX.CoreJia.DenseConductorReduction

