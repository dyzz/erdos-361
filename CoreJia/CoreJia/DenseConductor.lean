module
public import CoreJia.ActualConductor
public import W0Lean.Foundations
public import Mathlib.Topology.Order.Monotone

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! The strict-half-density conductor, with no external price-bank input.
The half-density case with an actual positive minimum is also included. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators Pointwise
namespace CoreJia.DenseConductor
open Erdos361.W0Contract Erdos361.W0Foundations
open CoreJia.RealFiniteGrowth CoreJia.ActualConductor
variable {Q : Type*} [Fintype Q]

/-- Positive original prefix mass has a genuine positive-time source. -/
theorem prefix_positive_point (D : Q → Set ℝ) {d : ℝ}
    (hp : 0 < prefixMass D d) :
    ∃ (g : Q) (t : ℝ), t ∈ D g ∧ 0 < t ∧ t ≤ d := by
  classical
  by_contra hn
  have hsub (g : Q) : D g ∩ Icc 0 d ⊆ ({0} : Set ℝ) := by
    intro t ht
    have hnot : ¬ 0 < t := fun h => hn ⟨g, t, ht.1, h, ht.2.2⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm (le_of_not_gt hnot) ht.2.1)
  have hz (g : Q) : intervalMass (D g) d = 0 := by
    have hm : volume (D g ∩ Icc 0 d) ≤ volume ({0} : Set ℝ) := measure_mono (hsub g)
    have hm0 : volume (D g ∩ Icc 0 d) = 0 :=
      le_antisymm (by simpa using hm) bot_le
    simp [intervalMass, hm0]
  have : prefixMass D d = 0 := by simp [prefixMass, hz]
  linarith

/-- Finite closed fibres with some positive source have either arbitrarily
small positive clocks or an attained global positive minimum. -/
theorem small_clocks_or_minimum (D : Q → Set ℝ)
    (hclosed : ∀ q, IsClosed (D q))
    (hpositive : ∃ (g : Q) (t : ℝ), 0 < t ∧ t ∈ D g) :
    (∀ ε : ℝ, 0 < ε → ∃ (g : Q) (t : ℝ), 0 < t ∧ t < ε ∧ t ∈ D g) ∨
    ∃ (a : ℝ) (g : Q), 0 < a ∧ a ∈ D g ∧
      ∀ (h : Q) (t : ℝ), t ∈ D h → 0 < t → a ≤ t := by
  classical
  by_cases hsmall : ∀ ε : ℝ, 0 < ε →
      ∃ (g : Q) (t : ℝ), 0 < t ∧ t < ε ∧ t ∈ D g
  · exact Or.inl hsmall
  · right
    push Not at hsmall
    obtain ⟨ε, hε, he⟩ := hsmall
    have hbound (g : Q) (t : ℝ) (ht : t ∈ D g) (ht0 : 0 < t) : ε ≤ t := by
      by_contra hn
      exact he g t ht0 (lt_of_not_ge hn) ht
    let S : Set ℝ := (⋃ g : Q, D g) ∩ Ici ε
    have hc : IsClosed S := (isClosed_iUnion_of_finite hclosed).inter isClosed_Ici
    obtain ⟨g, t, ht0, ht⟩ := hpositive
    have hn : S.Nonempty := ⟨t, Set.mem_iUnion.mpr ⟨g, ht⟩, hbound g t ht ht0⟩
    have hbelow : BddBelow S := ⟨ε, fun _ h => h.2⟩
    have hm := hc.isLeast_csInf hn hbelow
    obtain ⟨g0, hg0⟩ := Set.mem_iUnion.mp hm.1.1
    refine ⟨sInf S, g0, hε.trans_le hm.1.2, hg0, ?_⟩
    intro h u hu hu0
    exact hm.2 ⟨Set.mem_iUnion.mpr ⟨h, hu⟩, hbound h u hu hu0⟩

/-- Passing to a positive-minimum source preserves the exact original prefix
mass. The original zero-time points are not removed from D. -/
theorem positive_minimum_mass (D : Q → Set ℝ) {a d : ℝ} (ha : 0 < a)
    (hmin : ∀ (g : Q) (t : ℝ), t ∈ D g → 0 < t → a ≤ t) :
    mass (fun g => D g ∩ Icc a d) = prefixMass D d := by
  have he (g : Q) : volume (D g ∩ Icc a d) = volume (D g ∩ Icc 0 d) := by
    apply le_antisymm
    · exact measure_mono (fun _ h => ⟨h.1, ha.le.trans h.2.1, h.2.2⟩)
    · have hsub : D g ∩ Icc 0 d ⊆ (D g ∩ Icc a d) ∪ ({0} : Set ℝ) := by
        intro t ht
        by_cases hz : t = 0
        · exact Or.inr (Set.mem_singleton_iff.mpr hz)
        · exact Or.inl ⟨ht.1, hmin g t ht.1 (lt_of_le_of_ne ht.2.1 (Ne.symm hz)), ht.2.2⟩
      calc
        volume (D g ∩ Icc 0 d) ≤ volume ((D g ∩ Icc a d) ∪ ({0} : Set ℝ)) :=
          measure_mono hsub
        _ ≤ volume (D g ∩ Icc a d) + volume ({0} : Set ℝ) := measure_union_le _ _
        _ = volume (D g ∩ Icc a d) := by simp
  unfold mass prefixMass intervalMass
  simp_rw [he]

/-- The complete half-dense positive-minimum branch gives the actual full
conductor at the sharp location 2(d-M). -/
theorem ray_of_positive_minimum [AddCommGroup Q] (D : Q → Set ℝ)
    (hzero : (0 : ℝ) ∈ D 0) (hclosed : ∀ q, IsClosed (D q))
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    {d a : ℝ} {g : Q} (hd : 0 < d) (ha : 0 < a) (haD : a ∈ D g)
    (hmin : ∀ (h : Q) (t : ℝ), t ∈ D h → 0 < t → a ≤ t)
    (hdense : d/2 ≤ prefixMass D d) :
    ∀ h, Ici (2*(d-prefixMass D d)) ⊆ D h := by
  have hp : 0 < prefixMass D d := by linarith
  obtain ⟨h, t, ht, ht0, htd⟩ := prefix_positive_point D hp
  have had : a ≤ d := (hmin h t ht ht0).trans htd
  let E : Q → Set ℝ := fun h => D h ∩ Icc a d
  have hmass : mass E = prefixMass D d := positive_minimum_mass D ha hmin
  have hg := ray_of_dense_source D E hzero hclosed hadd
    (fun h => ((hclosed h).inter isClosed_Icc).measurableSet)
    (fun _ _ h => h.1) had (fun _ _ h => h.2)
    (show (d-a)/2 < mass E by rw [hmass]; linarith)
    ha haD (show a ≤ 2*(a+2*mass E-d) by rw [hmass]; linarith)
  simpa only [hmass] using hg

/-- All strictly half-dense original additive families have the true full
label conductor. There is no positive-minimum hypothesis and no R0 price bank. -/
theorem ray_of_strict_half_density [AddCommGroup Q] (D : Q → Set ℝ)
    (hzero : (0 : ℝ) ∈ D 0) (hclosed : ∀ q, IsClosed (D q))
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    {d : ℝ} (hd : 0 < d) (hdense : d/2 < prefixMass D d) :
    ∀ h, Ici (2*(d-prefixMass D d)) ⊆ D h := by
  have hp : 0 < prefixMass D d := by linarith
  obtain ⟨g, t, ht, ht0, _⟩ := prefix_positive_point D hp
  rcases small_clocks_or_minimum D hclosed ⟨g, t, ht0, ht⟩ with hsmall | hmin
  · let E : Q → Set ℝ := fun h => D h ∩ Icc 0 d
    have hmass : mass E = prefixMass D d := rfl
    have hw : 0 < 2*(2*prefixMass D d-d) := by linarith
    obtain ⟨h, s, hs0, hswidth, hs⟩ := hsmall _ hw
    have hg := ray_of_dense_source D E hzero hclosed hadd
      (fun h => ((hclosed h).inter isClosed_Icc).measurableSet)
      (fun _ _ h => h.1) hd.le (fun _ _ h => h.2)
      (show (d-0)/2 < mass E by simpa only [hmass, sub_zero] using hdense)
      hs0 hs (show s ≤ 2*(0+2*mass E-d) by rw [hmass]; linarith)
    simpa only [hmass] using hg
  · obtain ⟨a, h, ha, haD, hmin⟩ := hmin
    exact ray_of_positive_minimum D hzero hclosed hadd hd ha haD hmin hdense.le

end CoreJia.DenseConductor

#print axioms CoreJia.DenseConductor.prefix_positive_point
#print axioms CoreJia.DenseConductor.small_clocks_or_minimum
#print axioms CoreJia.DenseConductor.positive_minimum_mass
#print axioms CoreJia.DenseConductor.ray_of_positive_minimum
#print axioms CoreJia.DenseConductor.ray_of_strict_half_density
