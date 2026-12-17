module

public import Erdos361.W0.PeriodKneser
public import Erdos361.W0.CircleProjection

@[expose] public section





/-! Real-axis growth for actual nonempty finite-label compact sources.
Projection uses a circle strictly longer than the entire sum window. Actual
anchors, including zero-measure fibres, remove the rooted hypotheses. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.RealFiniteGrowth

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Real finite-label mass with the original counting normalization. -/
def mass (A : Q → Set ℝ) : ℝ :=
  (∑ q : Q, (volume (A q)).toReal) / Fintype.card Q

/-- The actual finite-label Minkowski sum; no null points are removed. -/
def sumset (A B : Q → Set ℝ) (q : Q) : Set ℝ :=
  ⋃ g : Q, A g + B (q-g)

/-- Anchored Borel Kneser on any positive-period circle. -/
theorem anchored_missing {T : ℝ} [Fact (0 < T)]
    (C D Y : Q → Set (AddCircle T))
    (hCm : ∀ q, MeasurableSet (C q)) (hDm : ∀ q, MeasurableSet (D q))
    {a b ξ : AddCircle T} {g h : Q} (ha : a ∈ C g) (hb : b ∈ D h)
    (hadd : ∀ i j z w, z ∈ C i → w ∈ D j → z+w ∈ Y (i+j))
    (hmiss : ξ ∉ Y (g+h)) :
    (∑ q : Q, (volume (C q)).toReal) + (∑ q : Q, (volume (D q)).toReal)
      ≤ ∑ q : Q, (volume (Y q)).toReal := by
  classical
  let C' : Q → Set (AddCircle T) := fun q => (fun z => z+a) ⁻¹' C (q+g)
  let D' : Q → Set (AddCircle T) := fun q => (fun z => z+b) ⁻¹' D (q+h)
  let Y' : Q → Set (AddCircle T) := fun q => (fun z => z+(a+b)) ⁻¹' Y (q+(g+h))
  have cm (q : Q) : MeasurableSet (C' q) :=
    (hCm _).preimage (measurable_id.add_const a)
  have dm (q : Q) : MeasurableSet (D' q) :=
    (hDm _).preimage (measurable_id.add_const b)
  have ca : (0 : AddCircle T) ∈ C' 0 := by simpa [C'] using ha
  have db : (0 : AddCircle T) ∈ D' 0 := by simpa [D'] using hb
  have add (i j : Q) (z w : AddCircle T) (hz : z ∈ C' i) (hw : w ∈ D' j) :
      z+w ∈ Y' (i+j) := by
    have raw := hadd (i+g) (j+h) (z+a) (w+b) hz hw
    simpa only [Y', Set.mem_preimage, add_assoc, add_left_comm, add_comm] using raw
  have missing : ξ-(a+b) ∉ Y' 0 := by
    simpa only [Y', Set.mem_preimage, sub_add_cancel, zero_add] using hmiss
  have hk := Erdos361.W0PeriodKneser.borel_missing_axis C' D' Y' cm dm ca db
    add (ξ-(a+b)) missing
  have translate (F : Q → Set (AddCircle T)) (z : AddCircle T) (i : Q) :
      (∑ q : Q, (volume ((fun x => x+z) ⁻¹' F (q+i))).toReal) =
      ∑ q : Q, (volume (F q)).toReal := by
    simp only [measure_preimage_add_right]
    exact Equiv.sum_comp (Equiv.addRight i) (fun q => (volume (F q)).toReal)
  dsimp only [C', D', Y'] at hk
  rw [translate C a g, translate D b h, translate Y (a+b) (g+h)] at hk
  exact hk

/-- Bounded real-axis families inherit growth from the arbitrary-period theorem.
The output may be any measurable containing family in the stated real window. -/
theorem bounded_growth (A B Y : Q → Set ℝ) {a b : ℝ}
    (hAm : ∀ q, MeasurableSet (A q)) (hBm : ∀ q, MeasurableSet (B q))
    (hYm : ∀ q, MeasurableSet (Y q))
    (hA : ∀ q, A q ⊆ Icc 0 a) (hB : ∀ q, B q ⊆ Icc 0 b)
    (hY : ∀ q, Y q ⊆ Icc 0 (a+b))
    {g h : Q} {s t : ℝ} (hs : s ∈ A g) (ht : t ∈ B h)
    (hadd : ∀ i j z w, z ∈ A i → w ∈ B j → z+w ∈ Y (i+j)) :
    mass A + mass B ≤ mass Y := by
  classical
  have ha : 0 ≤ a := (hA g hs).1.trans (hA g hs).2
  have hb : 0 ≤ b := (hB h ht).1.trans (hB h ht).2
  let T : ℝ := a+b+2
  have hT : 0 < T := by dsimp [T]; linarith
  let : Fact (0 < T) := ⟨hT⟩
  let C : Q → Set (AddCircle T) := fun q => Erdos361.W0CircleProjection.projected (A q)
  let D : Q → Set (AddCircle T) := fun q => Erdos361.W0CircleProjection.projected (B q)
  let Z : Q → Set (AddCircle T) := fun q => Erdos361.W0CircleProjection.projected (Y q)
  have af (q : Q) : A q ⊆ Ioc (-1) (-1+T) := by
    intro x hx
    obtain ⟨hx0, hxa⟩ := hA q hx
    dsimp [T]
    constructor <;> linarith
  have bf (q : Q) : B q ⊆ Ioc (-1) (-1+T) := by
    intro x hx
    obtain ⟨hx0, hxb⟩ := hB q hx
    dsimp [T]
    constructor <;> linarith
  have yf (q : Q) : Y q ⊆ Ioc (-1) (-1+T) := by
    intro x hx
    obtain ⟨hx0, hxy⟩ := hY q hx
    dsimp [T]
    constructor <;> linarith
  have cm (q : Q) : MeasurableSet (C q) :=
    Erdos361.W0CircleProjection.projected_measurable (hAm q) (af q)
  have dm (q : Q) : MeasurableSet (D q) :=
    Erdos361.W0CircleProjection.projected_measurable (hBm q) (bf q)
  have ca : (s : AddCircle T) ∈ C g := ⟨s, hs, rfl⟩
  have db : (t : AddCircle T) ∈ D h := ⟨t, ht, rfl⟩
  have add (i j : Q) (z w : AddCircle T) (hz : z ∈ C i) (hw : w ∈ D j) :
      z+w ∈ Z (i+j) := by
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨u+v, hadd i j u v hu hv, by simp⟩
  have xi : a+b+1 ∈ Ioc (-1) (-1+T) := by
    dsimp [T]
    constructor <;> linarith
  have missing : ((a+b+1 : ℝ) : AddCircle T) ∉ Z (g+h) := by
    rintro ⟨x, hx, he⟩
    have he' := congrArg (fun z : AddCircle T => ((AddCircle.equivIoc T (-1)) z).val) he
    rw [AddCircle.equivIoc_coe_eq (yf (g+h) hx), AddCircle.equivIoc_coe_eq xi] at he'
    have hxle := (hY (g+h) hx).2
    linarith
  have grow := anchored_missing C D Z cm dm ca db add missing
  have ac (q : Q) : volume (C q) = volume (A q) :=
    Erdos361.W0CircleProjection.projected_volume (hAm q) (af q)
  have bd (q : Q) : volume (D q) = volume (B q) :=
    Erdos361.W0CircleProjection.projected_volume (hBm q) (bf q)
  have yz (q : Q) : volume (Z q) = volume (Y q) :=
    Erdos361.W0CircleProjection.projected_volume (hYm q) (yf q)
  simp_rw [ac, bd, yz] at grow
  unfold mass
  rw [← add_div]
  exact div_le_div_of_nonneg_right grow (Nat.cast_nonneg _)

/-- Exact compact sumset growth, preserving nonempty zero-mass sources. -/
theorem compact_sumset_growth (A B : Q → Set ℝ) {a b : ℝ}
    (hAc : ∀ q, IsCompact (A q)) (hBc : ∀ q, IsCompact (B q))
    (hA : ∀ q, A q ⊆ Icc 0 a) (hB : ∀ q, B q ⊆ Icc 0 b)
    (hneA : ∃ q, (A q).Nonempty) (hneB : ∃ q, (B q).Nonempty) :
    mass A + mass B ≤ mass (sumset A B) := by
  classical
  obtain ⟨g, s, hs⟩ := hneA
  obtain ⟨h, t, ht⟩ := hneB
  have hsum (q : Q) : IsCompact (sumset A B q) := by
    unfold sumset
    exact isCompact_iUnion (fun g => (hAc g).add (hBc (q-g)))
  have hY (q : Q) : sumset A B q ⊆ Icc 0 (a+b) := by
    intro x hx
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨hu0, hua⟩ := hA i hu
    obtain ⟨hv0, hvb⟩ := hB (q-i) hv
    constructor <;> linarith
  have hadd (i j : Q) (z w : ℝ) (hz : z ∈ A i) (hw : w ∈ B j) :
      z+w ∈ sumset A B (i+j) := by
    exact Set.mem_iUnion.mpr ⟨i, z, hz, w, by simpa using hw, rfl⟩
  exact bounded_growth A B (sumset A B)
    (fun q => (hAc q).isClosed.measurableSet)
    (fun q => (hBc q).isClosed.measurableSet)
    (fun q => (hsum q).isClosed.measurableSet) hA hB hY hs ht hadd

end CoreJia.RealFiniteGrowth

#print axioms CoreJia.RealFiniteGrowth.anchored_missing
#print axioms CoreJia.RealFiniteGrowth.bounded_growth
#print axioms CoreJia.RealFiniteGrowth.compact_sumset_growth
