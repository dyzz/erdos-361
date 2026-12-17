module

public import Erdos361.Model.Final.Models
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section





noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace CoreJia
open Erdos361.W0Contract Erdos361.Final

/-- Prefix mass is finite even when the original fibre has infinite total mass. -/
theorem intervalMass_finite (A : Set ℝ) (x : ℝ) :
    volume (A ∩ Icc 0 x) ≠ ∞ :=
  measure_ne_top_of_subset inter_subset_right (by simp)

theorem intervalMass_nonneg (A : Set ℝ) (x : ℝ) : 0 ≤ intervalMass A x :=
  ENNReal.toReal_nonneg

theorem intervalMass_monotone (A : Set ℝ) : Monotone (intervalMass A) := by
  intro x y hxy
  exact ENNReal.toReal_mono (intervalMass_finite A y)
    (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc_right hxy)))

/-- Exact unit-speed bound, valid across zero and at negative cutoffs as well. -/
theorem intervalMass_increment (A : Set ℝ) {x y : ℝ} (hxy : x ≤ y) :
    intervalMass A y ≤ intervalMass A x + (y - x) := by
  have hs : A ∩ Icc 0 y ⊆ (A ∩ Icc 0 x) ∪ Ioc x y := by
    intro t ht
    by_cases hx : t ≤ x
    · exact Or.inl ⟨ht.1, ht.2.1, hx⟩
    · exact Or.inr ⟨lt_of_not_ge hx, ht.2.2⟩
  have hf : volume ((A ∩ Icc 0 x) ∪ Ioc x y) ≠ ∞ := by
    exact (measure_union_lt_top (intervalMass_finite A x).lt_top (by simp)).ne
  have hm := measureReal_mono (μ := volume) hs hf
  have hu := measureReal_union_le (μ := volume) (A ∩ Icc 0 x) (Ioc x y)
  rw [Real.volume_real_Ioc_of_le hxy] at hu
  exact hm.trans hu



theorem prefixMass_nonneg {Q : Type*} [Fintype Q] (D : Q → Set ℝ) (x : ℝ) :
    0 ≤ prefixMass D x := by
  unfold prefixMass
  exact div_nonneg (Finset.sum_nonneg fun g _ => intervalMass_nonneg (D g) x)
    (by positivity)

theorem prefixMass_monotone {Q : Type*} [Fintype Q] (D : Q → Set ℝ) :
    Monotone (prefixMass D) := by
  intro x y hxy
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun g _ => intervalMass_monotone (D g) hxy) (by positivity)

theorem prefixMass_increment {Q : Type*} [Fintype Q] [Nonempty Q]
    (D : Q → Set ℝ) {x y : ℝ} (hxy : x ≤ y) :
    prefixMass D y ≤ prefixMass D x + (y - x) := by
  have hc : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset Q))
    (fun g _ => intervalMass_increment (D g) hxy)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  unfold prefixMass
  calc
    (∑ g : Q, intervalMass (D g) y) / (Fintype.card Q : ℝ) ≤
        ((∑ g : Q, intervalMass (D g) x) + (Fintype.card Q : ℝ) * (y - x)) /
          (Fintype.card Q : ℝ) := div_le_div_of_nonneg_right hs hc.le
    _ = (∑ g : Q, intervalMass (D g) x) / (Fintype.card Q : ℝ) + (y - x) := by
      field_simp


namespace Model
variable {q ℓ : ℕ} [NeZero q]







end Model
end CoreJia
