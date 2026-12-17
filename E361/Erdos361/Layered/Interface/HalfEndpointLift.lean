module

public import Erdos361.Layered.Interface.HalfActualBridge
public import Erdos361.Layered.Interface.RealFiniteGrowth

@[expose] public section





/-!
Actual endpoint lift gains for two and three sums.  Real half-open tiles are
used only for finite measure accounting; the original closed source, all
endpoint atoms, and the actual Minkowski sums remain unchanged.
-/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfEndpointLift
open Erdos361.W0RootOrbit Erdos361.W0CarrierAlgebra Erdos361.W0AnchorProjection
open CoreJia.HalfActualBridge CoreJia.RealFiniteGrowth
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Unnormalized physical mass, so all label permutations are visible. -/
def rawMass (A : Q → Set ℝ) : ℝ := ∑ q : Q, (volume (A q)).toReal

/-- The quotient Haar mass with circumference h and the ORIGINAL Q denominator. -/
def quotientMass (T : ℝ) [Fact (0 < T)] (A : Q → Set ℝ)
    (h : ℝ) (σ : Q) (n : ℕ) : ℝ :=
  ((∑ q : Q, (volume (circleOrbit T A h σ n q)).toReal) / (n : ℝ)) /
    (Fintype.card Q : ℝ)

/-- The ith physical tile, moved back by its ACTUAL root multiple. -/
def tile (A : Q → Set ℝ) (h : ℝ) (σ : Q) (i : ℕ) (q : Q) : Set ℝ :=
  (fun x : ℝ => x + (i : ℝ) * h) ⁻¹' A (q + i • σ) ∩ Ioc 0 h



private theorem interval_finite (A : Set ℝ) (a b : ℝ) : volume (A ∩ Ioc a b) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono Set.inter_subset_right)

private theorem bounded_finite {A : Set ℝ} {a b : ℝ} (hA : A ⊆ Icc a b) :
    volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hA)

/-- Exact tile measure before any quotient or word argument. -/
theorem tile_rawMass (A : Q → Set ℝ) (h : ℝ) (σ : Q) (i : ℕ) :
    rawMass (tile A h σ i) =
      rawMass (fun q => A q ∩ Ioc ((i : ℝ) * h) (((i : ℝ) + 1) * h)) := by
  have he (q : Q) : translated (tile A h σ i q) ((i : ℝ) * h) =
      A (q + i • σ) ∩ Ioc ((i : ℝ) * h) (((i : ℝ) + 1) * h) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, by linarith [hy.2.1], by nlinarith [hy.2.2]⟩
    · intro hx
      refine ⟨x - (i : ℝ) * h, ?_, sub_add_cancel x _⟩
      exact ⟨by simpa using hx.1, by linarith [hx.2.1], by nlinarith [hx.2.2]⟩
  have hv (q : Q) : volume (tile A h σ i q) =
      volume (A (q + i • σ) ∩ Ioc ((i : ℝ) * h) (((i : ℝ) + 1) * h)) := by
    rw [← translated_volume (tile A h σ i q) ((i : ℝ) * h), he]
  unfold rawMass
  simp_rw [hv]
  exact Equiv.sum_comp (Equiv.addRight (i • σ)) (fun q =>
    (volume (A q ∩ Ioc ((i : ℝ) * h) (((i : ℝ) + 1) * h))).toReal)

omit [AddCommGroup Q] in
/-- Exact addition of two adjacent physical cuts. -/
theorem cut_rawMass_add (A : Q → Set ℝ) (hAm : ∀ q, MeasurableSet (A q))
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    rawMass (fun q => A q ∩ Ioc a c) =
      rawMass (fun q => A q ∩ Ioc a b) + rawMass (fun q => A q ∩ Ioc b c) := by
  have he (q : Q) : A q ∩ Ioc a c = (A q ∩ Ioc a b) ∪ (A q ∩ Ioc b c) := by
    ext x
    constructor
    · intro hx
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hx.1, hx.2.1, hxb⟩
      · exact Or.inr ⟨hx.1, by linarith, hx.2.2⟩
    · rintro (hx | hx)
      · exact ⟨hx.1, hx.2.1, hx.2.2.trans hbc⟩
      · exact ⟨hx.1, hab.trans_lt hx.2.1, hx.2.2⟩
  have hd (q : Q) : Disjoint (A q ∩ Ioc a b) (A q ∩ Ioc b c) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge hx.2.2) hy.2.1
  unfold rawMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  dsimp only
  rw [he, measure_union (hd q) ((hAm q).inter measurableSet_Ioc),
    ENNReal.toReal_add (interval_finite _ _ _) (interval_finite _ _ _)]

omit [AddCommGroup Q] in
/-- Actual closed source mass equals positive-time cut mass; no set is replaced. -/
theorem rawMass_positive_cut (A : Q → Set ℝ) {h : ℝ}
    (hA : ∀ q, A q ⊆ Icc 0 h) : rawMass A = rawMass (fun q => A q ∩ Ioc 0 h) := by
  unfold rawMass
  simp_rw [physical_volume_halfopen (hA _)]

omit [AddCommGroup Q] in
/-- A common core is counted once by a union and twice by the separate pieces. -/
theorem common_core_union (A B E : Q → Set ℝ) {h : ℝ}
    (hBm : ∀ q, MeasurableSet (B q))
    (hA : ∀ q, A q ⊆ Icc 0 h) (hB : ∀ q, B q ⊆ Icc 0 h)
    (hEA : ∀ q, E q ⊆ A q) (hEB : ∀ q, E q ⊆ B q) :
    rawMass (fun q => A q ∪ B q) + rawMass E ≤ rawMass A + rawMass B := by
  have hp (q : Q) : (volume (A q ∪ B q)).toReal + (volume (E q)).toReal ≤
      (volume (A q)).toReal + (volume (B q)).toReal := by
    have hufin : volume (A q ∪ B q) ≠ ⊤ := bounded_finite (Set.union_subset (hA q) (hB q))
    have hefin : volume (E q) ≠ ⊤ := bounded_finite ((hEA q).trans (hA q))
    have heAB : E q ⊆ A q ∩ B q := fun _ hx => ⟨hEA q hx, hEB q hx⟩
    have hm : volume (A q ∪ B q) + volume (E q) ≤ volume (A q) + volume (B q) := by
      calc
        _ ≤ volume (A q ∪ B q) + volume (A q ∩ B q) :=
          add_le_add le_rfl (show volume (E q) ≤ volume (A q ∩ B q) from measure_mono heAB)
        _ = _ := measure_union_add_inter _ (hBm q)
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨bounded_finite (hA q), bounded_finite (hB q)⟩) hm
    simpa only [ENNReal.toReal_add hufin hefin,
      ENNReal.toReal_add (bounded_finite (hA q)) (bounded_finite (hB q))] using hr
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hp q)
  simpa only [Finset.sum_add_distrib, rawMass] using hs


/-- Subtracting a root multiple is a coordinate calculation in the quotient,
never an operation that manufactures a physical word. -/
theorem projection_shift_back (h : ℝ) (σ : Q) (x : ℝ) (g : Q) (i : ℕ) :
    project h σ (x - (i : ℝ) * h, g - i • σ) = project h σ (x, g) := by
  have he : (x, g) = (x - (i : ℝ) * h, g - i • σ) + ((i : ℝ) * h, i • σ) := by
    ext <;> simp
  conv_rhs => rw [he, map_add, project_multiple, add_zero]

/-- An arbitrary actual carrier is covered by one-strip folded representatives
plus a finite null orbit of genuine zero-time points. -/
theorem carrier_mass_le_fold {T h : ℝ} [Fact (0 < T)] (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ) * h = T) (hnσ : n • σ = 0) (hh : 0 < h)
    (A B : Q → Set ℝ) (hA0 : ∀ q x, x ∈ A q → 0 ≤ x)
    (hBm : ∀ q, MeasurableSet (B q)) (hB : ∀ q, B q ⊆ Icc 0 h)
    (hcover : ∀ q x, x ∈ A q → 0 < x →
      ∃ y r, y ∈ B r ∧ project h σ (y, r) = project h σ (x, q)) :
    (∑ q : Q, (volume (circleOrbit T A h σ n q)).toReal) ≤ (n : ℝ) * rawMass B := by
  have hzero : volume ({(0 : AddCircle T)} : Set (AddCircle T)) = 0 := by
    have hv := AddCircle.volume_closedBall T (x := (0 : AddCircle T)) (0 : ℝ)
    simpa only [Metric.closedBall_zero, mul_zero,
      min_eq_right (le_of_lt (Fact.out : 0 < T)), ENNReal.ofReal_zero] using hv
  have hsub (q : Q) : circleOrbit T A h σ n q ⊆ circleOrbit T B h σ n q ∪
      ⋃ j ∈ Finset.range n, {((j : ℝ) * h : AddCircle T)} := by
    rintro z ⟨v, hv, rfl⟩
    obtain ⟨j, hv⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hj, x, hx, rfl⟩ := Set.mem_iUnion.mp hv
    by_cases hx0 : x = 0
    · right
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, by simp [hx0]⟩⟩
    · left
      have hxpos : 0 < x := lt_of_le_of_ne (hA0 _ x hx) (Ne.symm hx0)
      obtain ⟨y, r, hy, he⟩ := hcover _ x hx hxpos
      apply same_projection_mem σ hn hnT hnσ B hy
      calc
        project h σ (y, r) = project h σ (x, q - j • σ) := he
        _ = project h σ (x + (j : ℝ) * h, q) := by
          simpa using projection_shift_back h σ (x + (j : ℝ) * h) q j
  have hm (q : Q) : volume (circleOrbit T A h σ n q) ≤ volume (circleOrbit T B h σ n q) := by
    calc
      _ ≤ volume (circleOrbit T B h σ n q ∪
          ⋃ j ∈ Finset.range n, {((j : ℝ) * h : AddCircle T)}) := measure_mono (hsub q)
      _ ≤ volume (circleOrbit T B h σ n q) +
          volume (⋃ j ∈ Finset.range n, {((j : ℝ) * h : AddCircle T)}) := measure_union_le _ _
      _ = _ := by simp [hzero]
  calc
    _ ≤ ∑ q : Q, (volume (circleOrbit T B h σ n q)).toReal :=
      Finset.sum_le_sum (fun q _ => ENNReal.toReal_mono (measure_ne_top _ _) (hm q))
    _ = (n : ℝ) * rawMass B := actualCarrier_mass σ n hh hnT B hBm hB

end CoreJia.HalfEndpointLift

#print axioms CoreJia.HalfEndpointLift.tile_rawMass
#print axioms CoreJia.HalfEndpointLift.cut_rawMass_add
#print axioms CoreJia.HalfEndpointLift.rawMass_positive_cut
#print axioms CoreJia.HalfEndpointLift.common_core_union
#print axioms CoreJia.HalfEndpointLift.projection_shift_back
#print axioms CoreJia.HalfEndpointLift.carrier_mass_le_fold
