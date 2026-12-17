module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section


/-! Scalar estimates for MixedRay.md. These lemmas use only real arithmetic.
They do not assert the Kneser projection or the window transfer. -/

namespace Shortcut.WIN.MixedRay

variable {m n h B t z u P E S : ℝ}

/-- A target word with one prescribed lift and a compensating zero letter. -/
theorem zero_pair (ht : 0 < t) (hu : u ≤ 1)
    (hp : 1 < u + z → h ≤ t * (1 - z) + (1 - u)) (ht1 : 1 ≤ t) :
    u + z ≤ 1 + max 0 (1 - h / t) := by
  by_cases hs : 1 < u + z
  · have he : h / t ≤ 2 - u - z := by
      rw [div_le_iff₀ ht]
      nlinarith [hp hs, mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hu)]
    linarith [le_max_right (0 : ℝ) (1 - h / t)]
  · linarith [le_max_left (0 : ℝ) (1 - h / t)]

/-- A target word ending in two copies of the same class. -/
theorem self_pair (ht : 0 < t) (hp : 1 < z + z → h ≤ t * (1 - z)) :
    z ≤ max (1 / 2) (1 - h / t) := by
  by_cases hs : 1 < z + z
  · have he : h / t ≤ 1 - z := by
      rw [div_le_iff₀ ht]
      nlinarith [hp hs]
    linarith [le_max_right (1 / 2 : ℝ) (1 - h / t)]
  · linarith [le_max_left (1 / 2 : ℝ) (1 - h / t)]

theorem adjacent (i j : ℕ) :
    0 ≤ ((i : ℝ) - j - 4) * ((i : ℝ) - j - 5) := by
  by_cases hi : i ≤ j + 4
  · have he : (i : ℝ) ≤ (j : ℝ) + 4 := by exact_mod_cast hi
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hi' : j + 5 ≤ i := by omega
    have he : (j : ℝ) + 5 ≤ i := by exact_mod_cast hi'
    exact mul_nonneg (by linarith) (by linarith)

/-- Rank two, including the increasing part of the scalar price. -/
theorem rank_two (hn : 6 ≤ n) (hm : n + 2 ≤ m)
    (hadj : 0 ≤ (m - n - 4) * (m - n - 5))
    (hc : 1 ≤ m * B) (hb : 1 ≤ (n + 3) * B)
    (hl : n + 1 ≤ (n + 1) * B + h) :
    1 + max 0 (1 - h / (m - 3)) ≤ m * B := by
  have hs : 0 < m - 3 := by linarith
  have hn3 : 0 < n + 3 := by linarith
  have ha : 0 ≤ m * (m - 3) - (n + 1) := by
    nlinarith [mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m - 4 by linarith)]
  have hp : 0 ≤ (n + 3) * ((m - 3) * (m * B - 2) + h) := by
    nlinarith only [hadj, mul_nonneg ha (sub_nonneg.mpr hb),
      mul_nonneg hn3.le (sub_nonneg.mpr hl)]
  have he : 0 ≤ (m - 3) * (m * B - 2) + h := by
    by_contra! hneg
    exact (mul_neg_of_pos_of_neg hn3 hneg).not_ge hp
  have hdiv : 2 - m * B ≤ h / (m - 3) := by
    rw [le_div_iff₀ hs]
    nlinarith only [he]
  rcases le_total (0 : ℝ) (1 - h / (m - 3)) with hpos | hneg
  · rw [max_eq_right hpos]
    linarith
  · rw [max_eq_left hneg]
    linarith

/-- Rank three outside the two small instances with quotient order 16. -/
theorem rank_three (hn : 9 ≤ n) (hm : 2*n + 2 ≤ m) :
    2 - 2*n/m + (n+2)/(2*n+2) ≤ m/(n+3) := by
  have hp : 0 < n := by linarith
  have hq : 0 < m := by linarith
  have hp' : 0 < 2*n+2 := by linarith
  have hq' : 0 < n+3 := by linarith
  have ha : 0 ≤ m*(2*n+2) - 2*n*(n+3) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp'.le,
      mul_nonneg hp.le (show 0 ≤ n - 1 by linarith)]
  have hstep : (2*n+2)/(n+3) + 2*n/(2*n+2) ≤ m/(n+3) + 2*n/m := by
    field_simp
    <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hm) ha]
  have hbase : 2 + (n+2)/(2*n+2) ≤ (2*n+2)/(n+3) + 2*n/(2*n+2) := by
    field_simp
    <;> nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ n + 2 by linarith)]
  linarith


end Shortcut.WIN.MixedRay
