module
public import A5Payment.LineGrowth
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section


set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The full actual finite-label sumset, fiber by fiber. -/
def sumFamily (A B : Q → Set ℝ) (g : Q) : Set ℝ :=
  ⋃ h : Q, A h + B (g-h)

theorem sumFamily_compact {A B : Q → Set ℝ}
    (hA : ∀ g, IsCompact (A g)) (hB : ∀ g, IsCompact (B g)) (g : Q) :
    IsCompact (sumFamily A B g) :=
  isCompact_iUnion (fun h => (hA h).add (hB (g-h)))

theorem sumFamily_add {A B : Q → Set ℝ} {g h : Q} {s t : ℝ}
    (hs : s∈A g) (ht : t∈B h) : s+t∈sumFamily A B (g+h) := by
  apply Set.mem_iUnion.mpr
  refine ⟨g,?_⟩
  simpa using Set.add_mem_add hs ht

/-- Joint source growth is proved by the compact fiber theorem, with no
unproved Kneser or growth premise. -/
theorem sumFamily_nested_mass {A B : Q → Set ℝ}
    (hA : ∀ g, IsCompact (A g)) (hB : ∀ g, IsCompact (B g))
    (hBA : ∀ g, B g⊆A g) (hBn : ∃ g, (B g).Nonempty) :
    totalMass A+totalMass B ≤ totalMass (sumFamily A B) := by
  exact nested_compact_growth hA hB (sumFamily_compact hA hB) hBA hBn
    (fun _ _ _ _ hs ht => sumFamily_add hs ht)

/-- Reflection is a measure-preserving operation on the original labels. -/
def reflectFamily (η : Q) (Y : Q → Set ℝ) (g : Q) : Set ℝ :=
  {t | 1-t∈Y (η-g)}

theorem reflect_totalMass (η : Q) (Y : Q → Set ℝ)
    (hm : ∀ g, MeasurableSet (Y g)) :
    totalMass (reflectFamily η Y)=totalMass Y := by
  classical
  unfold totalMass reflectFamily
  have hr (g : Q) : volume.real {t : ℝ | 1-t∈Y (η-g)}=volume.real (Y (η-g)) := by
    apply congrArg ENNReal.toReal
    exact (volume.measurePreserving_sub_left (1:ℝ)).measure_preimage
      (hm (η-g)).nullMeasurableSet
  simp_rw [hr]
  exact Equiv.sum_comp (Equiv.subLeft η) (fun g => volume.real (Y g))

/-- A reflected top sumset pays from the SAME missing prefix mass, once.
The theorem is stated directly with measurable original fibers and actual
forbidden target, with explicit physical support bounds. -/
theorem reflected_hole_budget {η : Q} {D : ℕ → Q → Set ℝ}
    (hD : Layered 4 η D) {Y : Q → Set ℝ}
    (hY : ∀ g, IsCompact (Y g)) {d e : ℝ} (hd : 0≤d) (hdmax : d≤1/2)
    (hemax : 2*e≤d) (heq : e=d-prefixMass (D 0) d)
    (hmem : ∀ g, Y g⊆D 4 g)
    (hsupport : ∀ g t, t∈Y g → 1-2*e≤t ∧ t≤2*d) :
    totalMass Y / (Fintype.card Q:ℝ) ≤ e := by
  classical
  let R := reflectFamily η Y
  have hRm (g : Q) : MeasurableSet (R g) :=
    (hY (η-g)).isClosed.measurableSet.preimage (measurable_const.sub measurable_id)
  have hRsub (g : Q) : R g⊆Icc 0 d := by
    intro t ht
    have hs := hsupport (η-g) (1-t) ht
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hdis (g : Q) : Disjoint (D 0 g∩Icc 0 d) (R g) := by
    apply Set.disjoint_left.mpr
    intro t ht hr
    have hx := hD.additive 0 4 (by omega) (by omega) g (η-g) t (1-t)
      ht.1 (hmem (η-g) hr)
    apply hD.avoids
    convert hx using 1 <;> simp
  have hsingle (g : Q) : intervalMass (D 0 g) d+volume.real (R g)≤d := by
    have hAm : MeasurableSet (D 0 g∩Icc 0 d) :=
      (hD.closed 0 (by omega) g).measurableSet.inter measurableSet_Icc
    have hAfin : volume (D 0 g∩Icc 0 d)≠⊤ := (intervalMass_lt_top _ _).ne
    have hRfin : volume (R g)≠⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc 0 d)≠⊤) (measure_mono (hRsub g))
    have he := measureReal_union (μ := volume) (hdis g) (hRm g) hAfin hRfin
    have hsub : (D 0 g∩Icc 0 d)∪R g⊆Icc 0 d :=
      Set.union_subset Set.inter_subset_right (hRsub g)
    have hb := measureReal_mono (μ := volume) hsub (by simp)
    rw [he] at hb
    have hv : volume.real (Icc (0:ℝ) d)=d := by
      simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hd]
    rw [hv] at hb
    exact hb
  have hsum := Finset.sum_le_sum (fun g (_ : g∈(Finset.univ : Finset Q)) => hsingle g)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard := card_pos' (Q := Q)
  have hnorm := div_le_div_of_nonneg_right hsum hcard.le
  rw [add_div, mul_div_cancel_left₀ d (ne_of_gt hcard)] at hnorm
  have hm : (∑ g : Q, volume.real (R g))=totalMass Y := reflect_totalMass η Y (fun g => (hY g).measurableSet)
  rw [hm] at hnorm
  change prefixMass (D 0) d + totalMass Y/(Fintype.card Q:ℝ)≤d at hnorm
  linarith

#print axioms sumFamily_nested_mass
#print axioms reflected_hole_budget
end Erdos361.A5Payment
