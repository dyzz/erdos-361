module

public import W0Lean.PeriodKneser
public import CoreJia.CircleGrid

@[expose] public section





/-! Actual finite-label circle sums used by the HalfCutoff period argument.
These results retain every nonempty fibre, including zero-measure fibres.
They do not assert the full HalfCutoff theorem. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfPeriod
open Erdos361.W0CompactKneser
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

/-- Translate actual anchor points before applying the rooted finite-label theorem. -/
theorem anchored_missing (C D Y : Q → Set UnitAddCircle)
    (hCm : ∀ q, MeasurableSet (C q)) (hDm : ∀ q, MeasurableSet (D q))
    {a b ξ : UnitAddCircle} {g h : Q} (ha : a ∈ C g) (hb : b ∈ D h)
    (hadd : ∀ i j z w, z ∈ C i → w ∈ D j → z+w ∈ Y (i+j))
    (hmiss : ξ ∉ Y (g+h)) : mass C + mass D ≤ mass Y := by
  classical
  let C' : Q → Set UnitAddCircle := fun q => (fun z => z+a) ⁻¹' C (q+g)
  let D' : Q → Set UnitAddCircle := fun q => (fun z => z+b) ⁻¹' D (q+h)
  let Y' : Q → Set UnitAddCircle := fun q => (fun z => z+(a+b)) ⁻¹' Y (q+(g+h))
  have cm (q : Q) : MeasurableSet (C' q) :=
    (hCm _).preimage (measurable_id.add_const a)
  have dm (q : Q) : MeasurableSet (D' q) :=
    (hDm _).preimage (measurable_id.add_const b)
  have ca : (0 : UnitAddCircle) ∈ C' 0 := by simpa [C'] using ha
  have db : (0 : UnitAddCircle) ∈ D' 0 := by simpa [D'] using hb
  have add (i j : Q) (z w : UnitAddCircle) (hz : z ∈ C' i) (hw : w ∈ D' j) :
      z+w ∈ Y' (i+j) := by
    have raw := hadd (i+g) (j+h) (z+a) (w+b) hz hw
    simpa only [Y', Set.mem_preimage, add_assoc, add_left_comm, add_comm] using raw
  have missing : ξ-(a+b) ∉ Y' 0 := by
    simpa only [Y', Set.mem_preimage, sub_add_cancel, zero_add] using hmiss
  have hk := Erdos361.W0PeriodKneser.borel_missing_axis C' D' Y' cm dm ca db
    add (ξ-(a+b)) missing
  have translate (A : Q → Set UnitAddCircle) (z : UnitAddCircle) (i : Q) :
      (∑ q : Q, (volume ((fun x => x+z) ⁻¹' A (q+i))).toReal) = mass A := by
    simp only [measure_preimage_add_right]
    exact Equiv.sum_comp (Equiv.addRight i) (fun q => (volume (A q)).toReal)
  dsimp only [C', D', Y'] at hk
  rw [translate C a g, translate D b h, translate Y (a+b) (g+h)] at hk
  exact hk

/-- Strict deficit forces the ENTIRE actual output circle, not merely almost every point. -/
theorem full_fibre_of_deficit (C D Y : Q → Set UnitAddCircle)
    (hCm : ∀ q, MeasurableSet (C q)) (hDm : ∀ q, MeasurableSet (D q))
    (hadd : ∀ i j z w, z ∈ C i → w ∈ D j → z+w ∈ Y (i+j))
    (hdef : mass Y < mass C + mass D)
    {g h : Q} (hg : (C g).Nonempty) (hh : (D h).Nonempty) : Y (g+h) = univ := by
  apply eq_univ_of_forall
  intro ξ
  by_contra hmiss
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  exact (not_le_of_gt hdef) (anchored_missing C D Y hCm hDm ha hb hadd hmiss)

/-- Actual support, with no positive-measure gate. -/
def support (C : Q → Set UnitAddCircle) : Finset Q :=
  by
    classical
    exact Finset.univ.filter (fun q => (C q).Nonempty)

theorem mem_support (C : Q → Set UnitAddCircle) (q : Q) :
    q ∈ support C ↔ (C q).Nonempty := by
  classical
  simp [support]

theorem sumset_nonempty (C D : Q → Set UnitAddCircle) (q : Q) :
    (sumset C D q).Nonempty ↔ q ∈ support C + support D := by
  classical
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨g, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨a, ha, b, hb, _⟩ := hz
    exact Finset.mem_add.mpr ⟨g, (mem_support C g).mpr ⟨a, ha⟩,
      q-g, (mem_support D (q-g)).mpr ⟨b, hb⟩, by abel⟩
  · intro hq
    obtain ⟨g, hg, h, hh, rfl⟩ := Finset.mem_add.mp hq
    obtain ⟨a, ha⟩ := (mem_support C g).mp hg
    obtain ⟨b, hb⟩ := (mem_support D h).mp hh
    refine ⟨a+b, Set.mem_iUnion.mpr ⟨g, ?_⟩⟩
    exact ⟨a, ha, b, by simpa using hb, rfl⟩

/-- Under strict deficit every sum fibre is either genuinely empty or the full circle. -/
theorem sumset_eq_of_deficit (C D : Q → Set UnitAddCircle)
    (hCm : ∀ q, MeasurableSet (C q)) (hDm : ∀ q, MeasurableSet (D q))
    (hdef : mass (sumset C D) < mass C + mass D) (q : Q) :
    sumset C D q = if q ∈ support C + support D then univ else ∅ := by
  classical
  split_ifs with hq
  · obtain ⟨g, hg, h, hh, rfl⟩ := Finset.mem_add.mp hq
    apply full_fibre_of_deficit C D (sumset C D) hCm hDm _ hdef
      ((mem_support C g).mp hg) ((mem_support D h).mp hh)
    intro i j z w hz hw
    exact Set.mem_iUnion.mpr ⟨i, z, hz, w, by simpa using hw, rfl⟩
  · exact Set.not_nonempty_iff_eq_empty.mp (fun hn => hq ((sumset_nonempty C D q).mp hn))

/-- The exact finite support count equals the unnormalized circle-family measure. -/
theorem mass_sumset_of_deficit (C D : Q → Set UnitAddCircle)
    (hCm : ∀ q, MeasurableSet (C q)) (hDm : ∀ q, MeasurableSet (D q))
    (hdef : mass (sumset C D) < mass C + mass D) :
    mass (sumset C D) = ((support C + support D).card : ℝ) := by
  classical
  unfold mass
  simp_rw [sumset_eq_of_deficit C D hCm hDm hdef]
  simp only [apply_ite, measure_univ, measure_empty, ENNReal.toReal_one, ENNReal.toReal_zero]
  simp

/-- Every actual support fibre has mass at most one. -/
theorem mass_le_support (C : Q → Set UnitAddCircle) : mass C ≤ (support C).card := by
  classical
  have hb : mass C ≤ ∑ q : Q, if q ∈ support C then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro q _
    by_cases hq : q ∈ support C
    · simp only [if_pos hq]
      exact (CoreJia.CircleCapacity.mass_le_one (C q))
    · have he : C q = ∅ := Set.not_nonempty_iff_eq_empty.mp
        (fun hn => hq ((mem_support C q).mpr hn))
      simp [he, hq]
  simpa using hb








end CoreJia.HalfPeriod
#print axioms CoreJia.HalfPeriod.full_fibre_of_deficit
#print axioms CoreJia.HalfPeriod.mass_sumset_of_deficit



