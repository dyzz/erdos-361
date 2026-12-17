module
public import Erdos361.Paper.NumBasic

@[expose] public section


/-!
# Kernels of order 5 and 7, sparse case (E361_Unified §12, second half)

`p ∈ {5, 7}`, `3 < r`, `W < x = l 0 ≤ 1/2`, `l 1 > 0`.  With `F_k = Φ_x(1-x) + (k-r)/2 + (k-r)₊/2`
the masses of `k` positive layers hitting the top index sum to at most `F_k`.  The finitely many
scalar inequalities of the paper are proved band by band in `n = ⌊r⌋` (`F_p > 0` bounds `n`), using
that `Φ_x(1-x)` is a maximum of affine functions of `x`; the rest is a discussion of the supports
`I = max {i : l i > 0}`, `J = max {j : v j > 0}`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract

namespace Erdos361.Paper

namespace SmallSparse

variable {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ}

/-- `F_k = Φ + (k - r)/2 + (k - r)₊/2`. -/
def F (φ r k : ℝ) : ℝ := φ + (k - r) / 2 + max 0 (k - r) / 2

theorem F_of_le {φ r k : ℝ} (h : k ≤ r) : F φ r k = φ + (k - r) / 2 := by
  rw [F, max_eq_left (by linarith)]; ring

theorem F_of_ge {φ r k : ℝ} (h : r ≤ k) : F φ r k = φ + (k - r) := by
  rw [F, max_eq_right (by linarith)]; ring

/-- `Φ_x(1-x)` lies below the chord on `[w, 1/2]` with end values `H` and `1/2`, if `H` dominates all
affine pieces at `w`. -/
theorem phi_chord {x w H : ℝ} (hw : 0 < w) (hx : w ≤ x) (hx' : x ≤ 1 / 2)
    (hH : ∀ k : ℕ, (k : ℝ) - w * (k * (k + 1) / 2) ≤ H) :
    (1 / 2 - w) * Phi x (1 - x) ≤ (1 / 2 - x) * H + (x - w) * (1 / 2) := by
  obtain ⟨k, -, -, hk⟩ := Num.phi_one_exists (hw.trans_le hx) (by linarith : x ≤ 1)
  have h2 : (k : ℝ) - 1 / 2 * (k * (k + 1) / 2) ≤ 1 / 2 := by
    have : (0 : ℝ) ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · push_cast
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        nlinarith
    linarith
  rw [hk]
  have e : (1 / 2 - w) * ((k : ℝ) - x * (k * (k + 1) / 2)) =
      (1 / 2 - x) * (k - w * (k * (k + 1) / 2)) + (x - w) * (k - 1 / 2 * (k * (k + 1) / 2)) := by
    ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left (hH k) (by linarith))
    (mul_le_mul_of_nonneg_left h2 (by linarith))

/-- The affine pieces at `w = 2/(n+3)`. -/
theorem pieces (n k : ℕ) :
    (k : ℝ) - 2 / ((n : ℝ) + 3) * (k * (k + 1) / 2) ≤ ((n : ℝ) + 2) ^ 2 / (4 * ((n : ℝ) + 3)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have : ((k : ℝ) - 2 / ((n : ℝ) + 3) * (k * (k + 1) / 2)) * (4 * ((n : ℝ) + 3)) =
      4 * k * ((n : ℝ) + 3) - 4 * (k * (k + 1)) := by field_simp
  rw [this]
  nlinarith [sq_nonneg ((n : ℝ) + 2 - 2 * k)]

/-- Formula (L), in the notation `F`. -/
theorem word_F (h : LowRows p r W A l v β) (j : ℕ) (w : List ℕ) (hw : w ≠ [])
    (hj : 0 < v j) (hi : ∀ i ∈ w, 0 < l i) (hm : p - 1 ≤ j + w.sum) (k : ℝ)
    (hk : (w.length : ℝ) + 1 = k) :
    v j + (w.map l).sum ≤ F (Phi (l 0) (1 - l 0)) r k := by
  subst hk; exact h.word j w hw hj hi hm

/-- Everything known about `(r, x, W, φ)`, `φ = Φ_x(1-x)`, in the band `⌊r⌋ = n ≥ 3`. -/
theorem band_facts (h : LowRows p r W A l v β) (hs : l 0 ≤ 1 / 2) (n : ℕ) (hn : 3 ≤ n)
    (h1 : (n : ℝ) ≤ r) (h2 : r ≤ (n : ℝ) + 1) :
    2 / ((n : ℝ) + 3) ≤ W ∧
    (1 / 2 - 2 / ((n : ℝ) + 3)) * Phi (l 0) (1 - l 0) ≤
      (1 / 2 - l 0) * (((n : ℝ) + 2) ^ 2 / (4 * ((n : ℝ) + 3))) +
        (l 0 - 2 / ((n : ℝ) + 3)) * (1 / 2) := by
  have hW := Num.W_ge_const h.env n (by omega) h1 h2
  exact ⟨hW, phi_chord (by positivity) (hW.trans h.l0.le) hs (pieces n)⟩

/-- `n = 5`: the sharp value at `w = 1/4`. -/
theorem five_facts {x : ℝ} (hx : 1 / 4 ≤ x) (hx' : x ≤ 1 / 2) : Phi x (1 - x) ≤ 3 / 2 := by
  have := phi_chord (H := 3 / 2) (by norm_num) hx hx' (fun k => by
    have : (0 : ℝ) ≤ ((k : ℝ) - 3) * ((k : ℝ) - 4) := by
      rcases le_total k 3 with h | h
      · have : (k : ℝ) ≤ 3 := by exact_mod_cast h
        nlinarith
      · rcases h.eq_or_lt with h | h
        · rw [← h]; norm_num
        · have : (4 : ℝ) ≤ k := by exact_mod_cast h
          nlinarith
    linarith)
  linarith

/-- `n = 4`: the exact value for `2/7 ≤ x ≤ 1/2`. -/
theorem four_facts {x : ℝ} (hx : 1 / 4 ≤ x) (hx' : x ≤ 1 / 2) :
    (1 / 3 ≤ x ∧ Phi x (1 - x) = 2 - 3 * x) ∨ (x ≤ 1 / 3 ∧ Phi x (1 - x) = 3 - 6 * x) := by
  rcases le_total (1 / 3) x with h | h
  · exact .inl ⟨h, Num.phi_third h hx'⟩
  · refine .inr ⟨h, ?_⟩
    rw [Num.phi_eq_sum (by linarith) (N := 3) (by push_cast; linarith)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring


set_option maxHeartbeats 1000000 in
/-- The scalar inequalities for `p = 5`. -/
theorem scalar_5 (h : LowRows 5 r W A l v β) (hs : l 0 ≤ 1 / 2)
    (hpos : 0 < F (Phi (l 0) (1 - l 0)) r 5) :
    l 0 + F (Phi (l 0) (1 - l 0)) r 2 ≤ 2 * W ∧
    3 * l 0 + 2 * F (Phi (l 0) (1 - l 0)) r 2 ≤ 5 * W ∧
    2 * l 0 + F (Phi (l 0) (1 - l 0)) r 3 ≤ 5 * W ∧
    (2 - 1 / 4) * l 0 + F (Phi (l 0) (1 - l 0)) r 5 / 4 ≤ 5 * W ∧
    2 * l 0 + 2 * F (Phi (l 0) (1 - l 0)) r 4 / 4 ≤ 5 * W ∧
    ∀ t : ℝ, 0 < F (Phi (l 0) (1 - l 0)) r 2 → t ≤ l 0 → 2 * t ≤ F (Phi (l 0) (1 - l 0)) r 3 →
      l 0 + F (Phi (l 0) (1 - l 0)) r 2 + 3 * t ≤ 5 * W := by
  have h3 := h.lt_r
  have hx := h.l0
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r⌋₊ := ⟨_, rfl⟩
  have h1 : (n : ℝ) ≤ r := hn ▸ Nat.floor_le (by linarith)
  have h2 : r ≤ (n : ℝ) + 1 := hn ▸ (Nat.lt_floor_add_one r).le
  have n3 : 3 ≤ n := hn ▸ Nat.le_floor (by exact_mod_cast h3.le)
  obtain ⟨hW, hc⟩ := band_facts h hs n n3 h1 h2
  have nle : n < 12 := by
    by_contra q
    have q' : (12 : ℝ) ≤ n := by exact_mod_cast not_lt.mp q
    have hφ := Num.phi_one_le n (hW.trans hx.le) (h.l_le_one 0)
    rw [F_of_le (by linarith)] at hpos
    have : ((r - 5) / 2) < ((n : ℝ) + 2) ^ 2 / (4 * ((n : ℝ) + 3)) := by linarith
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (n : ℝ) + 3)]
  clear hn
  interval_cases n
  · norm_num at h1 h2 hW hc
    obtain ⟨w1, -, w2⟩ := Num.W_three h3.le h2 h.env
    rw [Num.phi_third (by linarith) hs] at hpos ⊢
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_ge (k := 4) (by linarith),
      F_of_ge (k := 5) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    have e4 := four_facts (by linarith : 1 / 4 ≤ l 0) hs
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_ge (k := 5) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht _ => ?_⟩
    -- `F₂ > 0` forces `x < 1/3`, and then `4x + F₂ ≤ 2 - 2x`
    rcases e4 with ⟨hx3, e4⟩ | ⟨-, e4⟩ <;> rw [e4] at hP ⊢ <;> linarith
  · norm_num at h1 h2 hW hc
    have e5 := five_facts (by linarith : 1 / 4 ≤ l 0) hs
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 5) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 5) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 5) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 5) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 5) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 5) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 5) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith

set_option maxHeartbeats 1000000 in
/-- The scalar inequalities for `p = 7`. -/
theorem scalar_7 (h : LowRows 7 r W A l v β) (hs : l 0 ≤ 1 / 2)
    (hpos : 0 < F (Phi (l 0) (1 - l 0)) r 7) :
    l 0 + F (Phi (l 0) (1 - l 0)) r 2 ≤ 2 * W ∧
    5 * l 0 + 2 * F (Phi (l 0) (1 - l 0)) r 2 ≤ 7 * W ∧
    4 * l 0 + F (Phi (l 0) (1 - l 0)) r 3 ≤ 7 * W ∧
    2 * l 0 + F (Phi (l 0) (1 - l 0)) r 4 ≤ 7 * W ∧
    (2 - 1 / 6) * l 0 + F (Phi (l 0) (1 - l 0)) r 7 / 6 ≤ 7 * W ∧
    2 * l 0 + 2 * F (Phi (l 0) (1 - l 0)) r 6 / 6 ≤ 7 * W ∧
    ∀ t : ℝ, 0 < F (Phi (l 0) (1 - l 0)) r 2 → t ≤ l 0 → 2 * t ≤ F (Phi (l 0) (1 - l 0)) r 3 →
      l 0 + F (Phi (l 0) (1 - l 0)) r 2 + 5 * t ≤ 7 * W := by
  have h3 := h.lt_r
  have hx := h.l0
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊r⌋₊ := ⟨_, rfl⟩
  have h1 : (n : ℝ) ≤ r := hn ▸ Nat.floor_le (by linarith)
  have h2 : r ≤ (n : ℝ) + 1 := hn ▸ (Nat.lt_floor_add_one r).le
  have n3 : 3 ≤ n := hn ▸ Nat.le_floor (by exact_mod_cast h3.le)
  obtain ⟨hW, hc⟩ := band_facts h hs n n3 h1 h2
  have nle : n < 16 := by
    by_contra q
    have q' : (16 : ℝ) ≤ n := by exact_mod_cast not_lt.mp q
    have hφ := Num.phi_one_le n (hW.trans hx.le) (h.l_le_one 0)
    rw [F_of_le (by linarith)] at hpos
    have : ((r - 7) / 2) < ((n : ℝ) + 2) ^ 2 / (4 * ((n : ℝ) + 3)) := by linarith
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (n : ℝ) + 3)]
  clear hn
  interval_cases n
  · norm_num at h1 h2 hW hc
    obtain ⟨w1, -, w2⟩ := Num.W_three h3.le h2 h.env
    rw [Num.phi_third (by linarith) hs] at hpos ⊢
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_ge (k := 4) (by linarith),
      F_of_ge (k := 6) (by linarith),
      F_of_ge (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    have e4 := four_facts (by linarith : 1 / 4 ≤ l 0) hs
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_ge (k := 6) (by linarith),
      F_of_ge (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht _ => ?_⟩
    -- `F₂ > 0` forces `x < 1/3`, and then `6x + F₂ ≤ 2`
    rcases e4 with ⟨hx3, e4⟩ | ⟨-, e4⟩ <;> rw [e4] at hP ⊢ <;> linarith
  · norm_num at h1 h2 hW hc
    have e5 := five_facts (by linarith : 1 / 4 ≤ l 0) hs
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_ge (k := 6) (by linarith),
      F_of_ge (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_ge (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_le (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_le (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_le (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_le (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_le (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_le (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_le (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_le (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith
  · norm_num at h1 h2 hW hc
    rw [F_of_le (k := 2) (by linarith),
      F_of_le (k := 3) (by linarith),
      F_of_le (k := 4) (by linarith),
      F_of_le (k := 6) (by linarith),
      F_of_le (k := 7) (by linarith)]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun t hP ht ht' => ?_⟩
    linarith

/-- A complementary pair has mass at most `x`, and at most `F_2` if it is doubly positive. -/
theorem pair_le (h : LowRows p r W A l v β) (hP : F (Phi (l 0) (1 - l 0)) r 2 ≤ l 0) (i j : ℕ)
    (hm : p - 1 ≤ i + j) : l i + v j ≤ l 0 := by
  have hi := h.l_anti (Nat.zero_le i)
  have hj := (h.v_anti (Nat.zero_le j)).trans (h.v_le_l 0)
  rcases (h.l_nonneg i).eq_or_lt with a | a
  · linarith
  rcases (h.v_nonneg j).eq_or_lt with b | b
  · linarith
  have := word_F h j [i] (by simp) b (by simpa using a) (by simpa using by omega) 2 (by norm_num)
  simp at this
  linarith

theorem pair_pos (h : LowRows p r W A l v β) (i j : ℕ) (hi : 0 < l i) (hj : 0 < v j)
    (hm : p - 1 ≤ i + j) : l i + v j ≤ F (Phi (l 0) (1 - l 0)) r 2 := by
  have := word_F h j [i] (by simp) hj (by simpa using hi) (by simpa using by omega) 2 (by norm_num)
  simp at this
  linarith

/-- Three layers. -/
theorem three_le (h : LowRows p r W A l v β) (j i i' : ℕ) (hj : 0 < v j) (hi : 0 < l i)
    (hi' : 0 < l i') (hm : p - 1 ≤ j + i + i') :
    v j + l i + l i' ≤ F (Phi (l 0) (1 - l 0)) r 3 := by
  have := word_F h j [i, i'] (by simp) hj (by simp [hi, hi']) (by simpa using by omega) 3
    (by norm_num)
  simp at this
  linarith

/-- `n` copies of one layer. -/
theorem copies_le (h : LowRows p r W A l v β) (n j i : ℕ) (hn : 1 ≤ n) (hj : 0 < v j)
    (hi : 0 < l i) (hm : p - 1 ≤ j + n * i) (k : ℝ) (hk : (n : ℝ) + 1 = k) :
    v j + n * l i ≤ F (Phi (l 0) (1 - l 0)) r k := by
  have := word_F h j (List.replicate n i) (by simp; omega) hj
    (fun a ha => by rw [(List.mem_replicate.mp ha).2]; exact hi) (by simpa using hm) k
    (by simpa using hk)
  simpa using this

set_option maxHeartbeats 1000000 in
theorem sparse_five (h : LowRows 5 r W A l v β) (hs : l 0 ≤ 1 / 2) (h1 : 0 < l 1) :
    ∑ i ∈ Finset.range 5, (l i + v i) ≤ 5 * W := by
  have h3 := h.lt_r
  have hx := h.l0
  have y0 := h.v0
  have vm : v 4 = 0 := h.v_top 4 (by norm_num)
  have la0 := h.l_anti (show 0 ≤ 1 by norm_num)
  have la1 := h.l_anti (show 1 ≤ 2 by norm_num)
  have la2 := h.l_anti (show 2 ≤ 3 by norm_num)
  have la3 := h.l_anti (show 3 ≤ 4 by norm_num)
  have va0 := h.v_anti (show 0 ≤ 1 by norm_num)
  have va1 := h.v_anti (show 1 ≤ 2 by norm_num)
  have va2 := h.v_anti (show 2 ≤ 3 by norm_num)
  have l0 := h.l_nonneg 0
  have l1 := h.l_nonneg 1
  have l2 := h.l_nonneg 2
  have l3 := h.l_nonneg 3
  have l4 := h.l_nonneg 4
  have v1 := h.v_nonneg 1
  have v2 := h.v_nonneg 2
  have v3 := h.v_nonneg 3
  have vl0 := h.v_le_l 0
  have vl1 := h.v_le_l 1
  have vl2 := h.v_le_l 2
  have vl3 := h.v_le_l 3
  have Cp := copies_le h 4 0 1 (by norm_num) y0 h1 (by norm_num) 5 (by norm_num)
  have hpos : 0 < F (Phi (l 0) (1 - l 0)) r 5 := by
    refine lt_of_lt_of_le ?_ Cp
    positivity
  obtain ⟨q2, qq, q3, qp, qm, q6⟩ := scalar_5 h hs hpos
  have hP : F (Phi (l 0) (1 - l 0)) r 2 ≤ l 0 := by linarith
  have p1 := pair_le h hP 1 3 (by norm_num)
  have p2 := pair_le h hP 2 2 (by norm_num)
  have p3 := pair_le h hP 3 1 (by norm_num)
  have p4 := pair_le h hP 4 0 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, vm]
  norm_num at Cp
  rcases l2.eq_or_lt with c0 | c0
  · rcases v1.eq_or_lt with b0 | b0
    · linarith
    · have Cm := copies_le h 3 1 1 (by norm_num) b0 h1 (by norm_num) 4 (by norm_num)
      norm_num at Cm
      linarith
  have T : 0 < v 1 → l 1 + v 1 ≤ W := fun q =>
    h.transfer 1 1 3 le_rfl q (by exact_mod_cast h3.le) (by norm_num)
  have L2 := c0
  rcases l3.eq_or_lt with L3 | L3
  · rcases v3.eq_or_lt with V3 | V3
    swap
    · have w1 := pair_pos h 2 2 L2 (lt_of_lt_of_le V3 (h.v_anti (by norm_num))) (by norm_num)
      have w2 := pair_pos h 1 3 (lt_of_lt_of_le L2 (h.l_anti (by norm_num))) V3 (by norm_num)
      linarith
    rcases v2.eq_or_lt with V2 | V2
    swap
    · have w := three_le h 0 2 2 y0 L2 L2 (by norm_num)
      have w' := three_le h 2 2 1 V2 L2 (lt_of_lt_of_le L2 (h.l_anti (by norm_num))) (by norm_num)
      have w3 := T (lt_of_lt_of_le V2 (h.v_anti (by norm_num)))
      have w4 := pair_pos h 2 2 L2 V2 (by norm_num)
      have w5 := three_le h 2 2 2 V2 L2 L2 (by norm_num)
      have w6 := pair_pos h 2 2 L2 V2 (by norm_num)
      linarith
    rcases v1.eq_or_lt with V1 | V1
    swap
    · have w := three_le h 0 2 2 y0 L2 L2 (by norm_num)
      have w' := three_le h 1 2 1 V1 L2 (lt_of_lt_of_le L2 (h.l_anti (by norm_num))) (by norm_num)
      have w3 := T V1
      linarith
    have w := three_le h 0 2 2 y0 L2 L2 (by norm_num)
    linarith
  rcases l4.eq_or_lt with L4 | L4
  · rcases v2.eq_or_lt with V2 | V2
    swap
    · have w1 := pair_pos h 3 1 L3 (lt_of_lt_of_le V2 (h.v_anti (by norm_num))) (by norm_num)
      have w2 := pair_pos h 2 2 (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) V2 (by norm_num)
      linarith
    rcases v1.eq_or_lt with V1 | V1
    swap
    · have w := three_le h 0 2 2 y0 (lt_of_lt_of_le L3 (h.l_anti (by norm_num)))
        (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) (by norm_num)
      have w' := three_le h 1 3 2 V1 L3 (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) (by norm_num)
      have w2 := three_le h 0 2 3 y0 (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) L3 (by norm_num)
      have w3 := T V1
      have w6 := pair_pos h 3 1 L3 V1 (by norm_num)
      linarith
    have w := three_le h 0 2 2 y0 (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) (lt_of_lt_of_le L3
        (h.l_anti (by norm_num))) (by norm_num)
    have w2 := three_le h 0 2 3 y0 (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) L3 (by norm_num)
    linarith
  rcases v1.eq_or_lt with V1 | V1
  swap
  · have w1 := pair_pos h 4 0 L4 y0 (by norm_num)
    have w2 := pair_pos h 3 1 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) V1 (by norm_num)
    linarith
  have w := pair_pos h 4 0 L4 y0 (by norm_num)
  have u1 := three_le h 0 1 3 y0 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) (lt_of_lt_of_le L4
      (h.l_anti (by norm_num))) (by norm_num)
  have u2 := three_le h 0 2 2 y0 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) (lt_of_lt_of_le L4
      (h.l_anti (by norm_num))) (by norm_num)
  have fin := q6 ((l 1 + l 2 + l 3) / 3) (by linarith) (by linarith) (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
theorem sparse_seven (h : LowRows 7 r W A l v β) (hs : l 0 ≤ 1 / 2) (h1 : 0 < l 1) :
    ∑ i ∈ Finset.range 7, (l i + v i) ≤ 7 * W := by
  have h3 := h.lt_r
  have hx := h.l0
  have y0 := h.v0
  have vm : v 6 = 0 := h.v_top 6 (by norm_num)
  have la0 := h.l_anti (show 0 ≤ 1 by norm_num)
  have la1 := h.l_anti (show 1 ≤ 2 by norm_num)
  have la2 := h.l_anti (show 2 ≤ 3 by norm_num)
  have la3 := h.l_anti (show 3 ≤ 4 by norm_num)
  have la4 := h.l_anti (show 4 ≤ 5 by norm_num)
  have la5 := h.l_anti (show 5 ≤ 6 by norm_num)
  have va0 := h.v_anti (show 0 ≤ 1 by norm_num)
  have va1 := h.v_anti (show 1 ≤ 2 by norm_num)
  have va2 := h.v_anti (show 2 ≤ 3 by norm_num)
  have va3 := h.v_anti (show 3 ≤ 4 by norm_num)
  have va4 := h.v_anti (show 4 ≤ 5 by norm_num)
  have l0 := h.l_nonneg 0
  have l1 := h.l_nonneg 1
  have l2 := h.l_nonneg 2
  have l3 := h.l_nonneg 3
  have l4 := h.l_nonneg 4
  have l5 := h.l_nonneg 5
  have l6 := h.l_nonneg 6
  have v1 := h.v_nonneg 1
  have v2 := h.v_nonneg 2
  have v3 := h.v_nonneg 3
  have v4 := h.v_nonneg 4
  have v5 := h.v_nonneg 5
  have vl0 := h.v_le_l 0
  have vl1 := h.v_le_l 1
  have vl2 := h.v_le_l 2
  have vl3 := h.v_le_l 3
  have vl4 := h.v_le_l 4
  have vl5 := h.v_le_l 5
  have Cp := copies_le h 6 0 1 (by norm_num) y0 h1 (by norm_num) 7 (by norm_num)
  have hpos : 0 < F (Phi (l 0) (1 - l 0)) r 7 := by
    refine lt_of_lt_of_le ?_ Cp
    positivity
  obtain ⟨q2, qq, q3, q4, qp, qm, q6⟩ := scalar_7 h hs hpos
  have hP : F (Phi (l 0) (1 - l 0)) r 2 ≤ l 0 := by linarith
  have p1 := pair_le h hP 1 5 (by norm_num)
  have p2 := pair_le h hP 2 4 (by norm_num)
  have p3 := pair_le h hP 3 3 (by norm_num)
  have p4 := pair_le h hP 4 2 (by norm_num)
  have p5 := pair_le h hP 5 1 (by norm_num)
  have p6 := pair_le h hP 6 0 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, vm]
  norm_num at Cp
  rcases l2.eq_or_lt with c0 | c0
  · rcases v1.eq_or_lt with b0 | b0
    · linarith
    · have Cm := copies_le h 5 1 1 (by norm_num) b0 h1 (by norm_num) 6 (by norm_num)
      norm_num at Cm
      linarith
  have T : 0 < v 2 → l 2 + v 2 ≤ W := fun q =>
    h.transfer 2 2 3 le_rfl q (by exact_mod_cast h3.le) (by norm_num)
  have L2 := c0
  rcases l3.eq_or_lt with L3 | L3
  · rcases v5.eq_or_lt with V5 | V5
    swap
    · have w1 := pair_pos h 2 4 L2 (lt_of_lt_of_le V5 (h.v_anti (by norm_num))) (by norm_num)
      have w2 := pair_pos h 1 5 (lt_of_lt_of_le L2 (h.l_anti (by norm_num))) V5 (by norm_num)
      linarith
    rcases v2.eq_or_lt with V2 | V2
    swap
    · have w := three_le h 2 2 2 V2 L2 L2 (by norm_num)
      linarith
    rcases v1.eq_or_lt with V1 | V1
    swap
    · have w := word_F h 1 [1, 2, 2] (by simp) V1 (by simp [h1, L2]) (by simp) 4 (by norm_num)
      norm_num at w
      linarith
    have w := copies_le h 3 0 2 (by norm_num) y0 L2 (by norm_num) 4 (by norm_num)
    norm_num at w
    linarith
  rcases l4.eq_or_lt with L4 | L4
  · rcases v4.eq_or_lt with V4 | V4
    swap
    · have w1 := pair_pos h 3 3 L3 (lt_of_lt_of_le V4 (h.v_anti (by norm_num))) (by norm_num)
      have w2 := pair_pos h 2 4 (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) V4 (by norm_num)
      linarith
    rcases v3.eq_or_lt with V3 | V3
    swap
    · have w := three_le h 0 3 3 y0 L3 L3 (by norm_num)
      have w' := three_le h 3 3 2 V3 L3 (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) (by norm_num)
      have w3 := T (lt_of_lt_of_le V3 (h.v_anti (by norm_num)))
      have w4 := pair_pos h 3 3 L3 V3 (by norm_num)
      have w5 := three_le h 3 3 3 V3 L3 L3 (by norm_num)
      have w6 := pair_pos h 3 3 L3 V3 (by norm_num)
      linarith
    rcases v2.eq_or_lt with V2 | V2
    swap
    · have w := three_le h 0 3 3 y0 L3 L3 (by norm_num)
      have w' := three_le h 2 3 2 V2 L3 (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) (by norm_num)
      have w3 := T V2
      linarith
    rcases v1.eq_or_lt with V1 | V1
    swap
    · have w := three_le h 0 3 3 y0 L3 L3 (by norm_num)
      have w' := three_le h 1 3 2 V1 L3 (lt_of_lt_of_le L3 (h.l_anti (by norm_num))) (by norm_num)
      linarith
    have w := three_le h 0 3 3 y0 L3 L3 (by norm_num)
    linarith
  rcases l5.eq_or_lt with L5 | L5
  · rcases v3.eq_or_lt with V3 | V3
    swap
    · have w1 := pair_pos h 4 2 L4 (lt_of_lt_of_le V3 (h.v_anti (by norm_num))) (by norm_num)
      have w2 := pair_pos h 3 3 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) V3 (by norm_num)
      linarith
    rcases v2.eq_or_lt with V2 | V2
    swap
    · have w := three_le h 0 3 3 y0 (lt_of_lt_of_le L4 (h.l_anti (by norm_num)))
        (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) (by norm_num)
      have w' := three_le h 2 4 3 V2 L4 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) (by norm_num)
      have w2 := three_le h 0 3 4 y0 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) L4 (by norm_num)
      have w3 := T V2
      have w6 := pair_pos h 4 2 L4 V2 (by norm_num)
      linarith
    rcases v1.eq_or_lt with V1 | V1
    swap
    · have w := three_le h 0 3 3 y0 (lt_of_lt_of_le L4 (h.l_anti (by norm_num)))
        (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) (by norm_num)
      have w' := three_le h 1 4 3 V1 L4 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) (by norm_num)
      have w2 := three_le h 0 3 4 y0 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) L4 (by norm_num)
      linarith
    have w := three_le h 0 3 3 y0 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) (lt_of_lt_of_le L4
        (h.l_anti (by norm_num))) (by norm_num)
    have w2 := three_le h 0 3 4 y0 (lt_of_lt_of_le L4 (h.l_anti (by norm_num))) L4 (by norm_num)
    linarith
  rcases l6.eq_or_lt with L6 | L6
  · rcases v2.eq_or_lt with V2 | V2
    swap
    · have w1 := pair_pos h 5 1 L5 (lt_of_lt_of_le V2 (h.v_anti (by norm_num))) (by norm_num)
      have w2 := pair_pos h 4 2 (lt_of_lt_of_le L5 (h.l_anti (by norm_num))) V2 (by norm_num)
      linarith
    rcases v1.eq_or_lt with V1 | V1
    swap
    · have w := three_le h 0 3 3 y0 (lt_of_lt_of_le L5 (h.l_anti (by norm_num)))
        (lt_of_lt_of_le L5 (h.l_anti (by norm_num))) (by norm_num)
      have w' := three_le h 1 5 4 V1 L5 (lt_of_lt_of_le L5 (h.l_anti (by norm_num))) (by norm_num)
      have w2 := three_le h 0 3 4 y0 (lt_of_lt_of_le L5 (h.l_anti (by norm_num)))
          (lt_of_lt_of_le L5 (h.l_anti (by norm_num))) (by norm_num)
      have w6 := pair_pos h 5 1 L5 V1 (by norm_num)
      linarith
    have w := three_le h 0 3 3 y0 (lt_of_lt_of_le L5 (h.l_anti (by norm_num))) (lt_of_lt_of_le L5
        (h.l_anti (by norm_num))) (by norm_num)
    have w2 := three_le h 0 3 4 y0 (lt_of_lt_of_le L5 (h.l_anti (by norm_num)))
        (lt_of_lt_of_le L5 (h.l_anti (by norm_num))) (by norm_num)
    linarith
  rcases v1.eq_or_lt with V1 | V1
  swap
  · have w1 := pair_pos h 6 0 L6 y0 (by norm_num)
    have w2 := pair_pos h 5 1 (lt_of_lt_of_le L6 (h.l_anti (by norm_num))) V1 (by norm_num)
    linarith
  have w := pair_pos h 6 0 L6 y0 (by norm_num)
  have u1 := three_le h 0 1 5 y0 (lt_of_lt_of_le L6 (h.l_anti (by norm_num))) (lt_of_lt_of_le L6
      (h.l_anti (by norm_num))) (by norm_num)
  have u2 := three_le h 0 2 4 y0 (lt_of_lt_of_le L6 (h.l_anti (by norm_num))) (lt_of_lt_of_le L6
      (h.l_anti (by norm_num))) (by norm_num)
  have u3 := three_le h 0 3 3 y0 (lt_of_lt_of_le L6 (h.l_anti (by norm_num))) (lt_of_lt_of_le L6
      (h.l_anti (by norm_num))) (by norm_num)
  have fin := q6 ((l 1 + l 2 + l 3 + l 4 + l 5) / 5) (by linarith) (by linarith) (by linarith)
  linarith

end SmallSparse

/-- §12, sparse case, kernels of order 5 and 7. -/
theorem lowCount_five_seven_sparse : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    LowRows p r W A l v β → (p = 5 ∨ p = 7) → l 0 ≤ 1 / 2 → 0 < l 1 →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  rintro p r W A l v β h (rfl | rfl) hd h1
  · exact_mod_cast SmallSparse.sparse_five h hd h1
  · exact_mod_cast SmallSparse.sparse_seven h hd h1

end Erdos361.Paper
end
