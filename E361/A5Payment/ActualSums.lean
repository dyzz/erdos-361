module
public import A5Payment.HolePayment

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

def prefixFamily (D : ℕ → Q → Set ℝ) (i : ℕ) (d : ℝ) (g : Q) : Set ℝ :=
  D i g∩Icc 0 d

theorem prefixFamily_compact {η : Q} {D : ℕ → Q → Set ℝ}
    (hD : Layered 4 η D) {i : ℕ} (hi : i≤4) (d : ℝ) (g : Q) :
    IsCompact (prefixFamily D i d g) := isCompact_Icc.inter_left (hD.closed i hi g)

theorem prefixFamily_mass (D : ℕ → Q → Set ℝ) (i : ℕ) (d : ℝ) :
    totalMass (prefixFamily D i d)/(Fintype.card Q:ℝ)=prefixMass (D i) d := rfl

theorem positive_prefix_nonempty (D : ℕ → Q → Set ℝ) (i : ℕ) (d : ℝ)
    (hp : 0<prefixMass (D i) d) : ∃ g, (prefixFamily D i d g).Nonempty := by
  by_contra hn
  push Not at hn
  have he (g : Q) : prefixFamily D i d g=∅ := hn g
  have hz : prefixMass (D i) d=0 := by
    rw [← prefixFamily_mass]
    unfold totalMass
    simp_rw [he]
    simp
  linarith

/-- Both source summands keep their actual labels and prefix endpoints. -/
theorem prefixSum_top {η : Q} {D : ℕ → Q → Set ℝ}
    (hD : Layered 4 η D) {i j : ℕ} (hi : i≤4) (hj : j≤4) (hij : 4 ≤ i+j)
    (d : ℝ) : ∀ g, sumFamily (prefixFamily D i d) (prefixFamily D j d) g⊆D 4 g := by
  intro g t ht
  obtain ⟨h,ht⟩ := mem_iUnion.mp ht
  obtain ⟨s,hs,u,hu,rfl⟩ := ht
  have he := hD.additive i j hi hj h (g-h) s u hs.1 hu.1
  simpa [Nat.min_eq_right hij] using he

/-- Exact physical support of the actual prefix sumset, before reflection. -/
theorem prefixSum_support {η : Q} {D : ℕ → Q → Set ℝ}
    (hD : Layered 4 η D) {i j : ℕ} (hi : i≤4) (hj : j≤4) (hij : 4 ≤ i+j)
    {d e : ℝ} (htop : ∀ g t, t∈D 4 g → 1-2*e≤t) :
    ∀ g t, t∈sumFamily (prefixFamily D i d) (prefixFamily D j d) g →
      1-2*e≤t ∧ t≤2*d := by
  intro g t ht
  refine ⟨htop g t (prefixSum_top hD hi hj hij d g ht), ?_⟩
  obtain ⟨h,ht⟩ := mem_iUnion.mp ht
  obtain ⟨s,hs,u,hu,rfl⟩ := ht
  linarith [hs.2.2,hu.2.2]

/-- The two mass payment rows from a proved physical top onset.
This intermediate result is not the half-density main theorem: that theorem
must still derive the onset from the allowed original smaller-modulus IH. -/
theorem actual_hole_rows {η : Q} {D : ℕ → Q → Set ℝ}
    (hD : Layered 4 η D) {d e : ℝ} (hd : 0≤d) (hdmax : d≤1/2)
    (hemax : 2*e≤d) (heq : e=d-prefixMass (D 0) d)
    (htop : ∀ g t, t∈D 4 g → 1-2*e≤t) :
    2*prefixMass (D 2) d≤e ∧
    (0<prefixMass (D 3) d → prefixMass (D 1) d+prefixMass (D 3) d≤e) := by
  have hmass (i j : ℕ) (hi : i≤4) (hj : j≤4) (hji : i≤j) (hij : 4 ≤ i+j)
      (hpos : 0<prefixMass (D j) d) : prefixMass (D i) d+prefixMass (D j) d≤e := by
    let A := prefixFamily D i d
    let B := prefixFamily D j d
    have hAc := prefixFamily_compact hD hi d
    have hBc := prefixFamily_compact hD hj d
    have hg := sumFamily_nested_mass hAc hBc
      (fun g => Set.inter_subset_inter_left _ (hD.nested i j hji hj g))
      (positive_prefix_nonempty D j d hpos)
    have hb := reflected_hole_budget hD (sumFamily_compact hAc hBc)
      hd hdmax hemax heq (prefixSum_top hD hi hj hij d)
      (prefixSum_support hD hi hj hij htop)
    have hnorm := div_le_div_of_nonneg_right hg (card_pos' (Q := Q)).le
    rw [add_div, prefixFamily_mass, prefixFamily_mass] at hnorm
    exact hnorm.trans hb
  constructor
  · by_cases hp : 0<prefixMass (D 2) d
    · have hh := hmass 2 2 (by omega) (by omega) (by omega) (by omega) hp
      linarith
    · have hz := prefixMass_nonneg (D 2) d
      have he : 0≤e := by rw [heq]; exact sub_nonneg.mpr (prefixMass_le _ hd)
      linarith
  · exact hmass 1 3 (by omega) (by omega) (by omega) (by omega)

#print axioms actual_hole_rows
end Erdos361.A5Payment
