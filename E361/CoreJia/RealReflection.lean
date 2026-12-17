module

public import CoreJia.RealFiniteGrowth

@[expose] public section





/-! Actual-point reflection for finite-label real families. Strict measure
excess forces a genuine representing pair; the conclusion is not almost-everywhere. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.RealReflection
open CoreJia.RealFiniteGrowth
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- If a source and every target-reflected fibre share a finite container,
strict excess over its length gives an actual target representation. -/
theorem reflection_of_mass_gt (A B : Q → Set ℝ)
    (hAm : ∀ q, MeasurableSet (A q)) (hBm : ∀ q, MeasurableSet (B q))
    {L R t : ℝ} {η : Q} (hLR : L ≤ R)
    (hA : ∀ q, A q ⊆ Icc L R)
    (hB : ∀ q, (fun x : ℝ => t-x) ⁻¹' B (η-q) ⊆ Icc L R)
    (hlarge : R-L < mass A + mass B) : t ∈ sumset A B η := by
  classical
  by_contra hmiss
  let C : Q → Set ℝ := fun q => (fun x : ℝ => t-x) ⁻¹' B (η-q)
  have cv (q : Q) : volume (C q) = volume (B (η-q)) := by
    exact (volume.measurePreserving_sub_left t).measure_preimage (hBm _).nullMeasurableSet
  have hfin : volume (Icc L R) ≠ ⊤ := by simp [Real.volume_Icc]
  have afin (q : Q) : volume (A q) ≠ ⊤ :=
    ne_of_lt ((measure_mono (hA q)).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have cfin (q : Q) : volume (C q) ≠ ⊤ :=
    ne_of_lt ((measure_mono (hB q)).trans_lt (lt_top_iff_ne_top.mpr hfin))
  have disj (q : Q) : Disjoint (A q) (C q) := by
    apply Set.disjoint_left.mpr
    intro x hx hc
    apply hmiss
    exact Set.mem_iUnion.mpr ⟨q, x, hx, t-x, hc, by ring⟩
  have pair (q : Q) : (volume (A q)).toReal + (volume (C q)).toReal ≤ R-L := by
    have hu : A q ∪ C q ⊆ Icc L R := Set.union_subset (hA q) (hB q)
    calc
      (volume (A q)).toReal + (volume (C q)).toReal
          = (volume (A q ∪ C q)).toReal :=
        (measureReal_union' (disj q) (hAm q) (afin q) (cfin q)).symm
      _ ≤ (volume (Icc L R)).toReal := ENNReal.toReal_mono hfin (measure_mono hu)
      _ = R-L := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hLR)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun q _ => pair q)
  rw [Finset.sum_add_distrib] at hsum
  simp_rw [cv] at hsum
  have perm : (∑ q : Q, (volume (B (η-q))).toReal) =
      ∑ q : Q, (volume (B q)).toReal := by
    exact Equiv.sum_comp (Equiv.subLeft η) (fun q => (volume (B q)).toReal)
  rw [perm] at hsum
  have hcard : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcap : mass A + mass B ≤ R-L := by
    unfold mass
    rw [← add_div]
    apply (div_le_iff₀ hcard).mpr
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hsum
  exact (not_lt_of_ge hcap) hlarge

/-- Interval form. The convex hull of the two source containers bounds the
union after target reflection; when they overlap, this is exactly the union length. -/
theorem reflection_of_interval_mass_gt (A B : Q → Set ℝ)
    (hAm : ∀ q, MeasurableSet (A q)) (hBm : ∀ q, MeasurableSet (B q))
    {α β γ δ t : ℝ} {η : Q} (hαβ : α ≤ β)
    (hA : ∀ q, A q ⊆ Icc α β) (hB : ∀ q, B q ⊆ Icc γ δ)
    (hlarge : max β (t-γ) - min α (t-δ) < mass A + mass B) :
    t ∈ sumset A B η := by
  refine reflection_of_mass_gt A B hAm hBm
    ((min_le_left α (t-δ)).trans (hαβ.trans (le_max_left β (t-γ)))) ?_ ?_ hlarge
  · intro q x hx
    obtain ⟨hxα, hxβ⟩ := hA q hx
    exact ⟨(min_le_left _ _).trans hxα, hxβ.trans (le_max_left _ _)⟩
  · intro q x hx
    obtain ⟨hxγ, hxδ⟩ := hB (η-q) hx
    constructor
    · exact (min_le_right α (t-δ)).trans (by linarith)
    · exact (show x ≤ t-γ by linarith).trans (le_max_right β (t-γ))

/-- Equal-window deficit form used by the original real-interval bridge.
Every label is represented at every point of the explicit open interval. -/
theorem equal_window_deficit (A B : Q → Set ℝ)
    (hAm : ∀ q, MeasurableSet (A q)) (hBm : ∀ q, MeasurableSet (B q))
    {α β u v : ℝ} (hαβ : α ≤ β)
    (hA : ∀ q, A q ⊆ Icc α β) (hB : ∀ q, B q ⊆ Icc α β)
    (hu : mass A = β-α-u) (hv : mass B = β-α-v) :
    ∀ η : Q, Ioo (2*α+u+v) (2*β-u-v) ⊆ sumset A B η := by
  intro η t ht
  apply reflection_of_interval_mass_gt A B hAm hBm hαβ hA hB
  rw [hu, hv]
  by_cases h : t ≤ α+β
  · have hmax : max β (t-α) = β := max_eq_left (by linarith)
    have hmin : min α (t-β) = t-β := min_eq_right (by linarith)
    rw [hmax, hmin]
    linarith [ht.1]
  · have hmax : max β (t-α) = t-α := max_eq_right (by linarith)
    have hmin : min α (t-β) = α := min_eq_left (by linarith)
    rw [hmax, hmin]
    linarith [ht.2]

end CoreJia.RealReflection

#print axioms CoreJia.RealReflection.reflection_of_mass_gt
#print axioms CoreJia.RealReflection.reflection_of_interval_mass_gt
#print axioms CoreJia.RealReflection.equal_window_deficit
