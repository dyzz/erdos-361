module
public import A5Payment.ActualSums

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Closed endpoint atoms have zero Lebesgue mass; they remain in the object. -/
theorem prefix_capacity_of_support (A : Q → Set ℝ) {a d : ℝ}
    (hs : ∀ g t, t∈A g → a≤t) : prefixMass A d≤max 0 (d-a) := by
  have hsingle (g : Q) : intervalMass (A g) d≤max 0 (d-a) := by
    have hsub : A g∩Icc 0 d⊆Icc a d := fun t ht => ⟨hs g t ht.1, ht.2.2⟩
    have hm := measureReal_mono (μ := volume) hsub (by simp)
    have hv : volume.real (Icc a d)=max 0 (d-a) := by
      simp only [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal']
      exact max_comm _ _
    rw [hv] at hm
    exact hm
  have hh := Finset.sum_le_sum (fun g (_ : g∈(Finset.univ : Finset Q)) => hsingle g)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  unfold prefixMass
  have h := div_le_div_of_nonneg_right hh (card_pos' (Q := Q)).le
  simpa only [mul_div_cancel_left₀ _ (ne_of_gt (card_pos' (Q := Q)))] using h

theorem prefix_zero_of_support (A : Q → Set ℝ) {a d : ℝ}
    (hs : ∀ g t, t∈A g → a≤t) (hd : d≤a) : prefixMass A d=0 := by
  have hh := prefix_capacity_of_support A hs (d := d)
  rw [max_eq_left (sub_nonpos.mpr hd)] at hh
  exact le_antisymm hh (prefixMass_nonneg A d)

/-- Uniform first-layer support obtained from FOUR actual repeats. -/
theorem first_support {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    {T : ℝ} (hT : ∀ g t, t∈D 4 g → T≤t) :
    ∀ g t, t∈D 1 g → T/4≤t := by
  intro g t ht
  have hh := hT (4 • g) (4*t) (four_repeat hD ht)
  linarith

/-- Uniform second-layer support obtained by actual doubling. -/
theorem second_support {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    {T : ℝ} (hT : ∀ g t, t∈D 4 g → T≤t) :
    ∀ g t, t∈D 2 g → T/2≤t := by
  intro g t ht
  have hh := hD.additive 2 2 (by omega) (by omega) g g t t ht ht
  have hs := hT (g+g) (t+t) (by simpa using hh)
  linarith

/-- The top-mass, onset-capacity and strict positive-second-layer rows.
No loss of the d=1/2 endpoint or its possible actual singleton is made. -/
theorem support_rows {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered 4 η D)
    {d e : ℝ} (hd : 0<d) (hdmax : d≤1/2) (hemax : e≤d/2)
    (htop : ∀ g t, t∈D 4 g → 1-2*e≤t) :
    prefixMass (D 4) d=0 ∧
    prefixMass (D 1) d≤max 0 (d-1/4+e/2) ∧
    (0<prefixMass (D 2) d → 1/3<d) := by
  refine ⟨prefix_zero_of_support (D 4) htop (by linarith), ?_, ?_⟩
  · have hh := prefix_capacity_of_support (D 1) (first_support hD htop) (d := d)
    convert hh using 1 <;> congr 1 <;> ring
  · intro hp
    have hh := prefix_capacity_of_support (D 2) (second_support hD htop) (d := d)
    have hm : 0<max 0 (d-(1-2*e)/2) := lt_of_lt_of_le hp hh
    have hz : 0<d-(1-2*e)/2 := by
      by_contra hn
      rw [max_eq_left (le_of_not_gt hn)] at hm
      exact (lt_irrefl 0) hm
    linarith

#print axioms prefix_capacity_of_support
#print axioms support_rows
end Erdos361.A5Payment
