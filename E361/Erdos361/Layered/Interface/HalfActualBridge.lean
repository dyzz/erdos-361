module

public import Erdos361.W0.CarrierAlgebra

@[expose] public section





/-!
Actual finite-cover bridge for a twisted circle quotient.
The source is an arbitrary family, not `completed` and not an ordinary model.
All endpoint atoms are retained in the carrier and in every membership theorem.
This file is a component of P06, not a proof of the complete HalfCutoff interface.
-/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.HalfActualBridge
open Erdos361.W0RootOrbit Erdos361.W0CircleProjection
open Erdos361.W0AnchorProjection Erdos361.W0CarrierAlgebra

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The exact quotient image of an arbitrary physical family. -/
def quotientImage (A : Q → Set ℝ) (s : ℝ) (σ : Q) : Set (AnchorQuotient s σ) :=
  {z | ∃ x g, x ∈ A g ∧ project s σ (x, g) = z}

/-- General form of the existing window carrier theorem.  No window,
completion, origin, or forbidden-target assumption is inserted. -/
theorem actualCarrier_iff {T s : ℝ} (σ : Q) {n : ℕ} (hn : 0 < n)
    (hnT : (n : ℝ) * s = T) (hnσ : n • σ = 0) (A : Q → Set ℝ)
    (z : AddCircle T) (q : Q) :
    z ∈ circleOrbit T A s σ n q ↔
      carrierMap σ n hnT hnσ (z, q) ∈ quotientImage A s σ := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, hv⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hj, x, hx, rfl⟩ := Set.mem_iUnion.mp hv
    refine ⟨x, q - j • σ, hx, ?_⟩
    rw [carrierMap_coe]
    have he : (x + j * s, q) = (x, q - j • σ) + (j * s, j • σ) := by
      ext <;> simp
    rw [he, map_add, project_multiple, add_zero]
  · induction z using QuotientAddGroup.induction_on with
    | H x =>
      rw [carrierMap_coe]
      rintro ⟨y, g, hy, hp⟩
      obtain ⟨j, hj, he⟩ := project_eq_finite_shift σ hn hnT hnσ hp.symm
      have htime := congrArg Prod.fst he
      have hlabel := congrArg Prod.snd he
      dsimp only at htime hlabel
      have hq : q - j • σ = g := by rw [hlabel]; simp
      refine ⟨y + j * s, ?_, htime.symm⟩
      apply Set.mem_iUnion.mpr
      refine ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hj, ?_⟩⟩
      refine ⟨y, ?_, rfl⟩
      simpa only [hq] using hy

/-- Every actual point, including a null endpoint, enters the carrier. -/
theorem actual_point_mem {T s : ℝ} (σ : Q) {n : ℕ} (hn : 0 < n)
    (hnT : (n : ℝ) * s = T) (hnσ : n • σ = 0) (A : Q → Set ℝ)
    {x : ℝ} {q : Q} (hx : x ∈ A q) :
    (x : AddCircle T) ∈ circleOrbit T A s σ n q := by
  rw [actualCarrier_iff σ hn hnT hnσ, carrierMap_coe]
  exact ⟨x, q, hx, rfl⟩

/-- All real representatives over all labels of the same anchor quotient
point occur.  This is the finite-cover property needed before Kneser. -/
theorem same_projection_mem {T s : ℝ} (σ : Q) {n : ℕ} (hn : 0 < n)
    (hnT : (n : ℝ) * s = T) (hnσ : n • σ = 0) (A : Q → Set ℝ)
    {x y : ℝ} {g q : Q} (hx : x ∈ A g)
    (he : project s σ (x, g) = project s σ (y, q)) :
    (y : AddCircle T) ∈ circleOrbit T A s σ n q := by
  rw [actualCarrier_iff σ hn hnT hnσ, carrierMap_coe]
  exact ⟨x, g, hx, he⟩

/-- Exact diagonal root periodicity.  Once an output is fibre-saturated,
this forces the finite label stabilizer to contain the original twist sigma. -/
theorem actualCarrier_root_period {T s : ℝ} (σ : Q) {n : ℕ} (hn : 0 < n)
    (hnT : (n : ℝ) * s = T) (hnσ : n • σ = 0) (A : Q → Set ℝ)
    (z : AddCircle T) (q : Q) :
    z ∈ circleOrbit T A s σ n q ↔
      z + (s : AddCircle T) ∈ circleOrbit T A s σ n (q + σ) := by
  simp only [actualCarrier_iff σ hn hnT hnσ]
  have hroot : carrierMap σ n hnT hnσ ((s : AddCircle T), σ) = 0 := by
    rw [carrierMap_coe]
    exact project_root s σ
  change carrierMap σ n hnT hnσ (z, q) ∈ quotientImage A s σ ↔
    carrierMap σ n hnT hnσ ((z, q) + ((s : AddCircle T), σ)) ∈ quotientImage A s σ
  rw [map_add, hroot, add_zero]

/-- Exact physical two-fold sums, retaining the original label addition. -/
def physicalSum (A B : Q → Set ℝ) (q : Q) : Set ℝ :=
  ⋃ g : Q, A g + B (q - g)

/-- The finite cover preserves actual addition. -/
theorem actualCarrier_add {T s : ℝ} (σ : Q) {n : ℕ} (hn : 0 < n)
    (hnT : (n : ℝ) * s = T) (hnσ : n • σ = 0) (A B : Q → Set ℝ)
    {z w : AddCircle T} {g q : Q}
    (hz : z ∈ circleOrbit T A s σ n g)
    (hw : w ∈ circleOrbit T B s σ n q) :
    z + w ∈ circleOrbit T (physicalSum A B) s σ n (g + q) := by
  rw [actualCarrier_iff σ hn hnT hnσ] at hz hw ⊢
  obtain ⟨a, i, ha, hea⟩ := hz
  obtain ⟨b, j, hb, heb⟩ := hw
  refine ⟨a + b, i + j, ?_, ?_⟩
  · exact Set.mem_iUnion.mpr ⟨i, a, ha, b, by simpa using hb, rfl⟩
  · change project s σ ((a, i) + (b, j)) =
      carrierMap σ n hnT hnσ ((z, g) + (w, q))
    rw [map_add, map_add, hea, heb]

/-- Exact equality of cover sumsets, not just a one-way inclusion. -/
theorem actualCarrier_sum_eq {T s : ℝ} (σ : Q) {n : ℕ} (hn : 0 < n)
    (hnT : (n : ℝ) * s = T) (hnσ : n • σ = 0) (A B : Q → Set ℝ) (q : Q) :
    circleOrbit T (physicalSum A B) s σ n q =
      ⋃ g : Q, circleOrbit T A s σ n g + circleOrbit T B s σ n (q - g) := by
  ext z
  constructor
  · intro hz
    rw [actualCarrier_iff σ hn hnT hnσ] at hz
    obtain ⟨t, r, ht, he⟩ := hz
    obtain ⟨i, a, ha, b, hb, hab⟩ := Set.mem_iUnion.mp ht
    subst t
    apply Set.mem_iUnion.mpr
    refine ⟨i, (a : AddCircle T), actual_point_mem σ hn hnT hnσ A ha,
      z - (a : AddCircle T), ?_, by abel⟩
    rw [actualCarrier_iff σ hn hnT hnσ]
    refine ⟨b, r - i, hb, ?_⟩
    have hsplit : (a + b, r) = (a, i) + (b, r - i) := by
      ext <;> simp
    have he' := congrArg (fun u => u - project s σ (a, i)) he
    rw [hsplit, map_add] at he'
    have hleft : project s σ (a, i) + project s σ (b, r - i) -
        project s σ (a, i) = project s σ (b, r - i) := by abel
    rw [hleft] at he'
    rw [← carrierMap_coe σ n hnT hnσ a i, ← map_sub] at he'
    exact he'
  · intro hz
    obtain ⟨g, a, ha, b, hb, rfl⟩ := Set.mem_iUnion.mp hz
    have hlabel : g + (q - g) = q := by abel
    simpa only [hlabel] using actualCarrier_add σ hn hnT hnσ A B ha hb

omit [Fintype Q] in
/-- Carrier monotonicity is purely set-theoretic. -/
theorem actualCarrier_mono {T s : ℝ} (σ : Q) (n : ℕ)
    {A B : Q → Set ℝ} (hAB : ∀ q, A q ⊆ B q) (q : Q) :
    circleOrbit T A s σ n q ⊆ circleOrbit T B s σ n q := by
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hj, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
  exact ⟨y + j * s, Set.mem_iUnion.mpr ⟨j,
    Set.mem_iUnion.mpr ⟨hj, y, hAB _ hy, rfl⟩⟩, rfl⟩

omit [Fintype Q] in
/-- Removing the left endpoint for measure calculation changes the actual
carrier only on the displayed finite orbit.  The actual carrier is kept. -/
theorem actualCarrier_subset_halfopen_union {T s : ℝ} (σ : Q) (n : ℕ)
    (A : Q → Set ℝ) (hA : ∀ q, A q ⊆ Icc 0 s) (q : Q) :
    circleOrbit T A s σ n q ⊆
      circleOrbit T (fun g => A g ∩ Ioc 0 s) s σ n q ∪
        ⋃ j ∈ Finset.range n, {((j : ℝ) * s : AddCircle T)} := by
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hj, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
  by_cases hy0 : y = 0
  · right
    apply Set.mem_iUnion.mpr
    refine ⟨j, Set.mem_iUnion.mpr ⟨hj, ?_⟩⟩
    simp [hy0]
  · left
    have hys := hA _ hy
    have hypos : 0 < y := lt_of_le_of_ne hys.1 (Ne.symm hy0)
    refine ⟨y + j * s, Set.mem_iUnion.mpr ⟨j,
      Set.mem_iUnion.mpr ⟨hj, y, ⟨hy, hypos, hys.2⟩, rfl⟩⟩, rfl⟩

omit [Fintype Q] in
/-- Exact carrier volume for closed source strips.  Endpoint atoms remain in
all set-level objects; only their zero contribution is used in this equality. -/
theorem actualCarrier_volume_halfopen {T s : ℝ} [Fact (0 < T)] (σ : Q) (n : ℕ)
    (A : Q → Set ℝ) (hA : ∀ q, A q ⊆ Icc 0 s) (q : Q) :
    volume (circleOrbit T A s σ n q) =
      volume (circleOrbit T (fun g => A g ∩ Ioc 0 s) s σ n q) := by
  have hzero : volume ({(0 : AddCircle T)} : Set (AddCircle T)) = 0 := by
    have hv := AddCircle.volume_closedBall T (x := (0 : AddCircle T)) (0 : ℝ)
    simpa only [Metric.closedBall_zero, mul_zero,
      min_eq_right (le_of_lt (Fact.out : 0 < T)), ENNReal.ofReal_zero] using hv
  apply le_antisymm
  · calc
      _ ≤ volume (circleOrbit T (fun g => A g ∩ Ioc 0 s) s σ n q ∪
          ⋃ j ∈ Finset.range n, {((j : ℝ) * s : AddCircle T)}) :=
        measure_mono (actualCarrier_subset_halfopen_union σ n A hA q)
      _ ≤ volume (circleOrbit T (fun g => A g ∩ Ioc 0 s) s σ n q) +
          volume (⋃ j ∈ Finset.range n, {((j : ℝ) * s : AddCircle T)}) :=
        measure_union_le _ _
      _ = _ := by simp [hzero]
  · exact measure_mono (actualCarrier_mono σ n (fun _ => Set.inter_subset_left) q)


/-- The physical mass of the closed strip equals that of its half-open part.
This equality is never used to replace either actual set in a word. -/
theorem physical_volume_halfopen {A : Set ℝ} {s : ℝ} (hA : A ⊆ Icc 0 s) :
    volume A = volume (A ∩ Ioc 0 s) := by
  apply le_antisymm
  · have hsub : A ⊆ (A ∩ Ioc 0 s) ∪ {0} := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Or.inr (by simpa only [Set.mem_singleton_iff] using hx0)
      · have hb := hA hx
        exact Or.inl ⟨hx, lt_of_le_of_ne hb.1 (Ne.symm hx0), hb.2⟩
    calc
      volume A ≤ volume ((A ∩ Ioc 0 s) ∪ {0}) := measure_mono hsub
      _ ≤ volume (A ∩ Ioc 0 s) + volume ({0} : Set ℝ) := measure_union_le _ _
      _ = _ := by simp
  · exact measure_mono Set.inter_subset_left

/-- Exact closed-strip lift mass.  The orbit length is an explicit multiplier;
no denominator or target label is changed silently. -/
theorem actualCarrier_mass {T s : ℝ} [Fact (0 < T)] (σ : Q) (n : ℕ)
    (hs : 0 < s) (hnT : (n : ℝ) * s = T) (A : Q → Set ℝ)
    (hAm : ∀ q, MeasurableSet (A q)) (hA : ∀ q, A q ⊆ Icc 0 s) :
    (∑ q : Q, (volume (circleOrbit T A s σ n q)).toReal) =
      (n : ℝ) * ∑ q : Q, (volume (A q)).toReal := by
  simp_rw [actualCarrier_volume_halfopen σ n A hA]
  have hm := circleOrbit_mass (T := T) (A := fun q => A q ∩ Ioc 0 s)
    (t := s) hs (fun q => (hAm q).inter measurableSet_Ioc)
    (fun q => by simpa only [sub_self] using
      (Set.inter_subset_right : A q ∩ Ioc 0 s ⊆ Ioc 0 s)) σ n hnT
  simp_rw [← physical_volume_halfopen (hA _)] at hm
  exact hm

omit [Fintype Q] in
/-- Compactness of the full actual carrier, including all endpoint atoms. -/
theorem actualCarrier_isCompact {T s : ℝ} (σ : Q) (n : ℕ)
    (A : Q → Set ℝ) (hAc : ∀ q, IsCompact (A q)) (q : Q) :
    IsCompact (circleOrbit T A s σ n q) := by
  have he : circleOrbit T A s σ n q =
      ⋃ j : Fin n, (fun t : ℝ => ((t + (j.val : ℝ) * s : ℝ) : AddCircle T)) ''
        A (q - j.val • σ) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hj, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hj⟩, y, hy, rfl⟩
    · intro hz
      obtain ⟨j, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨y + (j.val : ℝ) * s, Set.mem_iUnion.mpr ⟨j.val,
        Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr j.isLt, y, hy, rfl⟩⟩, rfl⟩
  rw [he]
  exact isCompact_iUnion (fun j => (hAc _).image (by fun_prop))


end CoreJia.HalfActualBridge

#print axioms CoreJia.HalfActualBridge.actualCarrier_iff
#print axioms CoreJia.HalfActualBridge.actual_point_mem
#print axioms CoreJia.HalfActualBridge.same_projection_mem
#print axioms CoreJia.HalfActualBridge.actualCarrier_add
#print axioms CoreJia.HalfActualBridge.actualCarrier_sum_eq
#print axioms CoreJia.HalfActualBridge.actualCarrier_mono
#print axioms CoreJia.HalfActualBridge.actualCarrier_subset_halfopen_union
#print axioms CoreJia.HalfActualBridge.actualCarrier_volume_halfopen

#print axioms CoreJia.HalfActualBridge.physical_volume_halfopen
#print axioms CoreJia.HalfActualBridge.actualCarrier_mass
#print axioms CoreJia.HalfActualBridge.actualCarrier_isCompact

#print axioms CoreJia.HalfActualBridge.actualCarrier_root_period
