module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


/-! # W8T: the scalar core of `lem:cj-doubleprime` (8.63), closed form

Indices `n = 2p`, `p ∈ {7, 11}`; `N = n - t`, `Y = h+x-2+2v`, `W = h+x-3+v`. Two induction lemmas on the sorted costs
`w_0 ≤ w_1 ≤ …` (`prefix_lb`: `(N-1) ∑_{i≤r} w_i ≥ E_r Y`; `third_lb`, `fourth_lb`: `w_i ≥ Y/s` from the threshold
`N_s` on) give two affine lower bounds of `∑_{i<r} d_i`. A convex combination `θ ∈ {0, 1, θ_*}` of them closes each of
the `117 + 422 = 539` triples `(t,k,l)` (`check7`, `check11`: exact rational evaluation, no certificate data). -/

set_option autoImplicit false

namespace Shortcut.W8T.R8Full
open Finset

/-- the sorted costs: monotone, Kneser growth, reflection -/
structure Costs (N : ℕ) (Y : ℝ) (w : ℕ → ℝ) : Prop where
  Y0 : 0 ≤ Y
  zero : w 0 = 0
  mono : ∀ i j, i ≤ j → j ≤ N → w i ≤ w j
  step : ∀ i j, i + j < N → w (i + j - (i % 2) * (j % 2)) ≤ w i + w j
  refl : ∀ i j, i + j = N → Y ≤ w i + w j

namespace Costs
variable {N : ℕ} {Y : ℝ} {w : ℕ → ℝ}

theorem nonneg (C : Costs N Y w) {i : ℕ} (hi : i ≤ N) : 0 ≤ w i := C.zero ▸ C.mono 0 i (Nat.zero_le _) hi

theorem step_even (C : Costs N Y w) {i j : ℕ} (h : i + j < N) (hp : i % 2 = 0 ∨ j % 2 = 0) :
    w (i + j) ≤ w i + w j := by
  have := C.step i j h
  rcases hp with e | e <;> simpa [e] using this

theorem step_odd (C : Costs N Y w) {i j : ℕ} (h : i + j < N) (hi : i % 2 = 1) (hj : j % 2 = 1) :
    w (i + j - 1) ≤ w i + w j := by
  have := C.step i j h
  simpa [hi, hj] using this

/-- pairing a sum with its reflection -/
theorem pair_sum (f : ℕ → ℝ) (n : ℕ) (c : ℝ) (h : ∀ i, i < n → c ≤ f i + f (n - 1 - i)) :
    n * c ≤ 2 * ∑ i ∈ range n, f i := by
  have h1 := Finset.sum_le_sum fun i (hi : i ∈ range n) => h i (mem_range.1 hi)
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect f n, Finset.sum_const, card_range, nsmul_eq_mul] at h1
  linarith

/-- `2⌊r/2⌋⌈r/2⌉` -/
def E (r : ℕ) : ℕ := 2 * (r / 2) * ((r + 1) / 2)

theorem even_sum (C : Costs N Y w) {q : ℕ} (h : 2 * q + 1 < N) :
    q * w (2 * q + 1) ≤ ∑ i ∈ range (2 * q + 1), w i := by
  have h1 := pair_sum w (2 * q + 2) (w (2 * q + 1)) fun i hi => by
    have := C.step_even (i := i) (j := 2 * q + 2 - 1 - i) (by omega) (by omega)
    rwa [show i + (2 * q + 2 - 1 - i) = 2 * q + 1 by omega] at this
  rw [Finset.sum_range_succ] at h1
  push_cast at h1
  linarith

theorem odd_sum (C : Costs N Y w) {q : ℕ} (h : 2 * q < N) :
    ((q : ℝ) - 1) * w (2 * q) ≤ ∑ i ∈ range (2 * q), w i := by
  have h1 := pair_sum (fun a => w (2 * a)) (q + 1) (w (2 * q)) fun a ha => by
    have := C.step_even (i := 2 * a) (j := 2 * (q + 1 - 1 - a)) (by omega) (by omega)
    rwa [show 2 * a + 2 * (q + 1 - 1 - a) = 2 * q by omega] at this
  have h2 : ∀ m, m ≤ q → 2 * ∑ a ∈ range m, w (2 * a) ≤ ∑ i ∈ range (2 * m), w i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have := ih (by omega)
      have := C.mono (2 * m) (2 * m + 1) (by omega) (by omega)
      linarith
  have h3 := h2 q le_rfl
  rw [Finset.sum_range_succ] at h1
  push_cast at h1
  linarith

/-- first induction lemma: the prefix sums -/
theorem prefix_lb (C : Costs N Y w) {r : ℕ} (hr : r + 1 ≤ N) :
    (E r : ℝ) * Y ≤ ((N : ℝ) - 1) * ∑ i ∈ range (r + 1), w i := by
  obtain ⟨j, hj⟩ : ∃ j, r + 1 + j = N := ⟨N - (r + 1), by omega⟩
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  induction j generalizing r with
  | zero =>
    have h1 := pair_sum (fun i => w (i + 1)) r Y fun i hi => C.refl _ _ (by omega)
    rw [Finset.sum_range_succ', C.zero, add_zero]
    have hrN : (N : ℝ) - 1 = r := by rw [← hj]; push_cast; ring
    have hE : (2 * E r : ℝ) ≤ r * r := by
      have : 2 * E r ≤ r * r := by
        unfold E
        rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
        · rw [show 2 * q / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]; nlinarith
        · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega]; nlinarith
      exact_mod_cast this
    rw [hrN]
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r)
    have h3 := mul_le_mul_of_nonneg_right hE C.Y0
    linarith
  | succ j ih =>
    have h1 := ih (r := r + 1) (by omega) (by omega)
    rw [Finset.sum_range_succ] at h1
    have hS0 : 0 ≤ ∑ i ∈ range (r + 1), w i :=
      Finset.sum_nonneg fun i hi => C.nonneg (by have := mem_range.1 hi; omega)
    set S := ∑ i ∈ range (r + 1), w i with hS
    rcases Nat.even_or_odd' r with ⟨q, hq | hq⟩
    · rcases Nat.eq_zero_or_pos q with h0 | h0
      · have : E r = 0 := by simp [E, hq, h0]
        rw [this]; simp only [Nat.cast_zero, zero_mul]; positivity
      have h2 := C.even_sum (q := q) (by omega)
      rw [← hq, ← hS] at h2
      have e1 : E (r + 1) = 2 * q * (q + 1) := by
        unfold E; rw [show (r + 1) / 2 = q by omega, show (r + 1 + 1) / 2 = q + 1 by omega]
      have e0 : E r = 2 * q * q := by
        unfold E; rw [show r / 2 = q by omega, show (r + 1) / 2 = q by omega]
      rw [e1] at h1; rw [e0]
      push_cast at h1 ⊢
      have hq0 : (0 : ℝ) < q := by exact_mod_cast h0
      have h3 := mul_le_mul_of_nonneg_left h1 hq0.le
      have h4 := mul_le_mul_of_nonneg_left h2 hN1
      have : ((q : ℝ) + 1) * (2 * q * q * Y) ≤ (q + 1) * ((N - 1) * S) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    · rcases Nat.eq_zero_or_pos q with h0 | h0
      · have : E r = 0 := by simp [E, hq, h0]
        rw [this]; simp only [Nat.cast_zero, zero_mul]; positivity
      have h2 := C.odd_sum (q := q + 1) (by omega)
      rw [show 2 * (q + 1) = r + 1 by omega, ← hS] at h2
      have e1 : E (r + 1) = 2 * (q + 1) * (q + 1) := by
        unfold E; rw [show (r + 1) / 2 = q + 1 by omega, show (r + 1 + 1) / 2 = q + 1 by omega]
      have e0 : E r = 2 * q * (q + 1) := by
        unfold E; rw [show r / 2 = q by omega, show (r + 1) / 2 = q + 1 by omega]
      rw [e1] at h1; rw [e0]
      push_cast at h1 h2 ⊢
      have hq0 : (0 : ℝ) < q := by exact_mod_cast h0
      have h3 := mul_le_mul_of_nonneg_left h1 hq0.le
      have h4 := mul_le_mul_of_nonneg_left h2 hN1
      have : ((q : ℝ) + 1) * (2 * q * (q + 1) * Y) ≤ (q + 1) * ((N - 1) * S) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)

/-- `i ≥ N_s` -/
def thr (N s i : ℕ) : Bool := decide (N ≤ 2 * s * (i / 2)) || decide (N ≤ 2 * s * ((i - 1) / 2) + 2)

/-- second lemma, `s = 3` -/
theorem third_lb (C : Costs N Y w) (hN : 9 ≤ N) {i : ℕ} (hi : i < N) (h : thr N 3 i = true) : Y ≤ 3 * w i := by
  simp only [thr, Bool.or_eq_true, decide_eq_true_eq] at h
  have h0 := C.nonneg hi.le
  rcases h with h | h
  · obtain ⟨a, ha⟩ : ∃ a, a = i / 2 := ⟨_, rfl⟩
    rw [← ha] at h
    have m1 := C.mono (2 * a) i (by omega) hi.le
    have r1 := C.refl (2 * a) (N - 2 * a) (by omega)
    rcases lt_or_ge (2 * a + 2 * a) N with h4 | h4
    · have s1 := C.step_even h4 (by omega)
      have m2 := C.mono (N - 2 * a) (2 * a + 2 * a) (by omega) h4.le
      linarith
    · have m2 := C.mono (N - 2 * a) (2 * a) (by omega) (by omega)
      linarith
  · obtain ⟨a, ha⟩ : ∃ a, a = (i - 1) / 2 := ⟨_, rfl⟩
    rw [← ha] at h
    have m1 := C.mono (2 * a + 1) i (by omega) hi.le
    have r1 := C.refl (2 * a + 1) (N - (2 * a + 1)) (by omega)
    rcases lt_or_ge (2 * a + 1 + (2 * a + 1)) N with h4 | h4
    · have s1 := C.step_odd h4 (by omega) (by omega)
      have m2 := C.mono (N - (2 * a + 1)) (2 * a + 1 + (2 * a + 1) - 1) (by omega) (by omega)
      linarith
    · have m2 := C.mono (N - (2 * a + 1)) (2 * a + 1) (by omega) (by omega)
      linarith

/-- second lemma, `s = 4` -/
theorem fourth_lb (C : Costs N Y w) (hN : 9 ≤ N) {i : ℕ} (hi : i < N) (h : thr N 4 i = true) : Y ≤ 4 * w i := by
  have h0 := C.nonneg hi.le
  by_cases h3 : thr N 3 i = true
  · linarith [C.third_lb hN hi h3]
  simp only [thr, Bool.or_eq_true, decide_eq_true_eq, not_or] at h h3
  rcases h with h | h
  · obtain ⟨a, ha⟩ : ∃ a, a = i / 2 := ⟨_, rfl⟩
    rw [← ha] at h h3
    have m1 := C.mono (2 * a) i (by omega) hi.le
    have r1 := C.refl (2 * a) (N - 2 * a) (by omega)
    have s1 := C.step_even (i := 2 * a) (j := 2 * a) (by omega) (by omega)
    have s2 := C.step_even (i := 2 * a + 2 * a) (j := 2 * a) (by omega) (by omega)
    have m2 := C.mono (N - 2 * a) (2 * a + 2 * a + 2 * a) (by omega) (by omega)
    linarith
  · obtain ⟨a, ha⟩ : ∃ a, a = (i - 1) / 2 := ⟨_, rfl⟩
    rw [← ha] at h h3
    have m1 := C.mono (2 * a + 1) i (by omega) hi.le
    have r1 := C.refl (2 * a + 1) (N - (2 * a + 1)) (by omega)
    have s1 := C.step_odd (i := 2 * a + 1) (j := 2 * a + 1) (by omega) (by omega) (by omega)
    have s2 := C.step_odd (i := 2 * a + 1 + (2 * a + 1) - 1) (j := 2 * a + 1) (by omega) (by omega) (by omega)
    have m2 := C.mono (N - (2 * a + 1)) (2 * a + 1 + (2 * a + 1) - 1 + (2 * a + 1) - 1) (by omega) (by omega)
    linarith

end Costs

open Costs

/-! ## The two affine bounds of `∑_{i<r} d_i` -/

/-- coefficient of `x` in the prefix bound -/
def x1 (r : ℕ) : ℕ := if r = 2 then 2 else 1
/-- `(N-1)` times the coefficient of `Y` in the prefix bound -/
def y1 (r : ℕ) : ℕ := if r = 2 then 0 else E (r - 1)

/-- the bound used for `d_i` in the segment bound: `0`: `Y/2` (reflection), `1`: `Y/3`, `2`: `W`, `3`: `Y/4`, `4`: `x` -/
def seg (N m r i : ℕ) : ℕ :=
  if N + 1 ≤ i + r then 0 else if thr N 3 i then 1 else if m ≤ i then 2 else if thr N 4 i then 3 else 4

/-- `∑_{i<r} f i` by recursion -/
def sm (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => sm f r + f r

theorem sm_eq (f : ℕ → ℕ) (r : ℕ) : sm f r = ∑ i ∈ range r, f i := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sm, ih, Finset.sum_range_succ]

def cx (c : ℕ) : ℕ := if c = 4 then 1 else 0
def cw (c : ℕ) : ℕ := if c = 2 then 1 else 0
def cy (c : ℕ) : ℕ := if c = 0 then 6 else if c = 1 then 4 else if c = 3 then 3 else 0

def x2 (N m r : ℕ) : ℕ := sm (fun i => cx (seg N m r i)) r
/-- 12 times the coefficient of `Y` -/
def y2 (N m r : ℕ) : ℕ := sm (fun i => cy (seg N m r i)) r
def w2 (N m r : ℕ) : ℕ := sm (fun i => cw (seg N m r i)) r

section bounds
variable {N m l r : ℕ} {Y W x : ℝ} {w d : ℕ → ℝ}

theorem bound1 (C : Costs N Y w) (hN : 9 ≤ N) (dx : ∀ i, i < l → x ≤ d i) (dw : ∀ i, i < l → w i ≤ d i)
    (hr1 : 1 ≤ r) (hrl : r ≤ l) (hrN : r ≤ N) :
    (x1 r : ℝ) * x + (y1 r : ℝ) / ((N : ℝ) - 1) * Y ≤ ∑ i ∈ range r, d i := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (9 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  unfold x1 y1
  split_ifs with h2
  · subst h2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have := dx 0 (by omega); have := dx 1 (by omega)
    push_cast; simp only [zero_div, zero_mul]; linarith
  · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    have h1 := C.prefix_lb (r := q) (by omega)
    rw [Nat.add_sub_cancel, div_mul_eq_mul_div, Finset.sum_range_succ']
    rw [Finset.sum_range_succ', C.zero, add_zero] at h1
    have h3 : (E q : ℝ) * Y / ((N : ℝ) - 1) ≤ ∑ i ∈ range q, w (i + 1) := by
      rw [div_le_iff₀ hN1]; linarith
    have h4 : ∑ i ∈ range q, w (i + 1) ≤ ∑ i ∈ range q, d (i + 1) :=
      Finset.sum_le_sum fun i hi => dw _ (by have := mem_range.1 hi; omega)
    have := dx 0 (by omega)
    push_cast; linarith

theorem bound2 (C : Costs N Y w) (hN : 9 ≤ N) (dx : ∀ i, i < l → x ≤ d i) (dw : ∀ i, i < l → w i ≤ d i)
    (dW : ∀ i, m ≤ i → i < l → W ≤ d i) (hrl : r ≤ l) (hrN : r ≤ N) :
    (x2 N m r : ℝ) * x + (y2 N m r : ℝ) / 12 * Y + (w2 N m r : ℝ) * W ≤ ∑ i ∈ range r, d i := by
  -- the reflected part
  have hrefl : ∑ i ∈ range r, (if N + 1 ≤ i + r then w i else 0) =
      ∑ i ∈ range r, (if N + 1 ≤ i + r then w (N - i) else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun i => N - i) (fun i => N - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, mem_range] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_filter, mem_range] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_filter, mem_range] at hi; omega
    · intro i hi; simp only [Finset.mem_filter, mem_range] at hi; omega
    · intro i hi; simp only [Finset.mem_filter, mem_range] at hi
      rw [show N - (N - i) = i by omega]
  have hpt : ∀ i ∈ range r, (cx (seg N m r i) : ℝ) * x + (cy (seg N m r i) : ℝ) / 12 * Y +
      (cw (seg N m r i) : ℝ) * W ≤ d i + ((if N + 1 ≤ i + r then w (N - i) else 0) -
        (if N + 1 ≤ i + r then w i else 0)) / 2 := by
    intro i hi
    rw [mem_range] at hi
    have a1 := dx i (by omega)
    have a2 := dw i (by omega)
    unfold seg
    split_ifs with h1 h2 h3 h4
    · have := C.refl i (N - i) (by omega)
      norm_num [cx, cy, cw]; linarith
    · have := C.third_lb hN (by omega) h2
      norm_num [cx, cy, cw]; linarith
    · have := dW i h3 (by omega)
      norm_num [cx, cy, cw]; linarith
    · have := C.fourth_lb hN (by omega) h4
      norm_num [cx, cy, cw]; linarith
    · norm_num [cx, cy, cw]; linarith
  have hs := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, hrefl] at hs
  simp only [x2, y2, w2, sm_eq]
  push_cast
  linarith

end bounds

/-! ## The check -/

/-- break points `(h, g_p(h))` of `g_p(h) = max(p(1-h/4), max_j (j - j(j-1)h/(2(p-1))))` on `[3, p-1]` -/
def knots (p : ℕ) : List (ℚ × ℚ) :=
  if p = 7 then [(3, 7/4), (60/19, 28/19), (6, 1)]
  else [(3, 11/4), (140/43, 88/43), (10/3, 2), (5, 3/2), (10, 1)]

/-- the test `U(θ) ≤ 0` for the weights `c0, cx, cv` and the combined coefficients `X, Y, W` -/
def test (p : ℕ) (c0 cx cv X Y W : ℚ) : Bool :=
  let M := max 0 (max (cv - 2 * Y - W) (2 / 3 * (cx - X - Y - W)))
  decide (0 ≤ Y + W) && (knots p).all fun g => decide (c0 + 2 * Y + 3 * W + M ≤ (Y + W) * g.1 + 12 * g.2)

def mix (θ a b : ℚ) : ℚ := (1 - θ) * a + θ * b

/-- one triple: `θ = 0`, `θ = 1`, or the kink `r_x(θ) = 0` -/
def check (p t k l : ℕ) : Bool :=
  let N := 2 * p - t
  let m := 2 * p + 2 - k - l
  let et : ℚ := (y1 t : ℚ) / ((N : ℚ) - 1)
  let ek : ℚ := (y1 k : ℚ) / ((N : ℚ) - 1)
  let el : ℚ := (y1 l : ℚ) / ((N : ℚ) - 1)
  let μ : ℚ := max 0 ((3 * t - 2 * (ek + 2 * el)) / (t + 2 * et))
  let X1 : ℚ := μ * x1 t + x1 k + 2 * x1 l
  let Y1 : ℚ := μ * et + ek + 2 * el
  let X2 : ℚ := μ * x2 N m t + x2 N m k + 2 * x2 N m l
  let Y2 : ℚ := μ * ((y2 N m t : ℚ) / 12) + (y2 N m k : ℚ) / 12 + 2 * ((y2 N m l : ℚ) / 12)
  let W2 : ℚ := μ * w2 N m t + w2 N m k + 2 * w2 N m l
  let c0 : ℚ := k + 2 * l + μ * t
  let cx : ℚ := (8 * l + 2 * p + 1 - 2 * t) / 6 - μ * t / 2
  let cv : ℚ := (3 - μ) * t
  let a := cx - X1 - Y1
  let b := cx - X2 - Y2 - W2
  let θ := a / (a - b)
  test p c0 cx cv X1 Y1 0 || test p c0 cx cv X2 Y2 W2 ||
    (decide (0 ≤ θ) && decide (θ ≤ 1) && test p c0 cx cv (mix θ X1 X2) (mix θ Y1 Y2) (mix θ 0 W2))

/-- the triples `1 ≤ t ≤ k ≤ l ≤ 2p+1-2t`, `k+l ≤ 2p` -/
def cases (p : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' 1 p).flatMap fun t => (List.range' t (p + 1 - t)).flatMap fun k =>
    (List.range' k (min (2 * p - k) (2 * p + 1 - 2 * t) + 1 - k)).map fun l => (t, k, l)

theorem mem_cases {p t k l : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ k) (h3 : k ≤ l) (h4 : l ≤ 2 * p + 1 - 2 * t)
    (h5 : k + l ≤ 2 * p) : (t, k, l) ∈ cases p := by
  simp only [cases, List.mem_flatMap, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  exact ⟨t, ⟨h1, by omega⟩, k, ⟨h2, by omega⟩, l, ⟨h3, by omega⟩, rfl, rfl, rfl⟩

theorem check7 : ((cases 7).all fun c => check 7 c.1 c.2.1 c.2.2) = true := by decide +kernel
theorem check11 : ((cases 11).all fun c => check 11 c.1 c.2.1 c.2.2) = true := by decide +kernel

theorem all_cases {p : ℕ} (h : ((cases p).all fun c => check p c.1 c.2.1 c.2.2) = true) {t k l : ℕ}
    (hc : (t, k, l) ∈ cases p) : check p t k l = true := by
  rw [List.all_eq_true] at h
  exact h (t, k, l) hc

theorem check_true {p : ℕ} (hp : p = 7 ∨ p = 11) {t k l : ℕ} (hc : (t, k, l) ∈ cases p) : check p t k l = true := by
  have h : ((cases p).all fun c => check p c.1 c.2.1 c.2.2) = true := by
    rcases hp with e | e <;> rw [e]
    · exact check7
    · exact check11
  exact all_cases h hc

/-! ## Soundness -/

theorem affine {a b h1 h2 h K : ℝ} (e1 : K ≤ a * h1 + b) (e2 : K ≤ a * h2 + b) (l1 : h1 ≤ h) (l2 : h ≤ h2) :
    K ≤ a * h + b := by
  rcases le_total 0 a with ha | ha <;> nlinarith

/-- minimum at the break points -/
theorem knots_sound {p : ℕ} (hp : p = 7 ∨ p = 11) {a K : ℚ} (ha : 0 ≤ a)
    (hK : ∀ g ∈ knots p, K ≤ a * g.1 + 12 * g.2) {h B : ℝ} (h3 : 3 ≤ h) (hB1 : 1 - h / 4 ≤ B)
    (hB2 : ∀ j : ℕ, 1 ≤ j → j < p → (j : ℝ) - j * (j - 1) * h / (2 * (p - 1)) ≤ p * B) :
    (K : ℝ) ≤ a * h + 12 * (p * B) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have cast : ∀ u v : ℚ, K ≤ a * u + 12 * v → (K : ℝ) ≤ a * u + 12 * v := fun u v h => by exact_mod_cast h
  rcases hp with rfl | rfl
  · simp only [knots, ite_true, List.forall_mem_cons] at hK
    obtain ⟨k1, k2, k3, -⟩ := hK
    have k1 := cast _ _ k1; have k2 := cast _ _ k2; have k3 := cast _ _ k3
    have b1 := hB2 1 (by norm_num) (by norm_num)
    have b2 := hB2 2 (by norm_num) (by norm_num)
    push_cast at k1 k2 k3 b1 b2 ⊢
    rcases le_total h (60 / 19) with c | c
    · have := affine (a := a - 21) (b := 84) (K := K) (by linarith) (by linarith) h3 c
      linarith
    rcases le_total h 6 with c' | c'
    · have := affine (a := a - 2) (b := 24) (K := K) (by linarith) (by linarith) c c'
      linarith
    · nlinarith
  · simp only [knots, show ¬ (11 = 7) by norm_num, ite_false, List.forall_mem_cons] at hK
    obtain ⟨k1, k2, k3, k4, k5, -⟩ := hK
    have k1 := cast _ _ k1; have k2 := cast _ _ k2; have k3 := cast _ _ k3; have k4 := cast _ _ k4
    have k5 := cast _ _ k5
    have b1 := hB2 1 (by norm_num) (by norm_num)
    have b2 := hB2 2 (by norm_num) (by norm_num)
    have b3 := hB2 3 (by norm_num) (by norm_num)
    have b4 := hB2 4 (by norm_num) (by norm_num)
    push_cast at k1 k2 k3 k4 k5 b1 b2 b3 b4 ⊢
    rcases le_total h (140 / 43) with c | c
    · have := affine (a := a - 33) (b := 132) (K := K) (by linarith) (by linarith) h3 c
      linarith
    rcases le_total h (10 / 3) with c' | c'
    · have := affine (a := a - 36 / 5) (b := 48) (K := K) (by linarith) (by linarith) c c'
      linarith
    rcases le_total h 5 with d | d
    · have := affine (a := a - 18 / 5) (b := 36) (K := K) (by linarith) (by linarith) c' d
      linarith
    rcases le_total h 10 with d' | d'
    · have := affine (a := a - 6 / 5) (b := 24) (K := K) (by linarith) (by linarith) d d'
      linarith
    · nlinarith

theorem test_sound {p : ℕ} (hp : p = 7 ∨ p = 11) {c0 cx cv X Y W : ℚ} (ht : test p c0 cx cv X Y W = true)
    {h x v B : ℝ} (h3 : 3 ≤ h) (hx : 0 ≤ x) (hv : 0 ≤ v) (hxv : v + 3 / 2 * x ≤ 1) (hB1 : 1 - h / 4 ≤ B)
    (hB2 : ∀ j : ℕ, 1 ≤ j → j < p → (j : ℝ) - j * (j - 1) * h / (2 * (p - 1)) ≤ p * B) :
    (c0 : ℝ) + cx * x + cv * v - (X * x + Y * (h + x - 2 + 2 * v) + W * (h + x - 3 + v)) - 12 * (p * B) ≤ 0 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨h0, hk⟩ := ht
  have h1 := knots_sound hp h0 hk h3 hB1 hB2
  set M : ℚ := max 0 (max (cv - 2 * Y - W) (2 / 3 * (cx - X - Y - W))) with hM
  have m0 : (0 : ℝ) ≤ M := by exact_mod_cast le_max_left _ _
  have m1 : (cv : ℝ) - 2 * Y - W ≤ M := by
    have : cv - 2 * Y - W ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    exact_mod_cast this
  have m2 : 2 / 3 * ((cx : ℝ) - X - Y - W) ≤ M := by
    have : 2 / 3 * (cx - X - Y - W) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have h : ((2 / 3 * (cx - X - Y - W) : ℚ) : ℝ) ≤ M := Rat.cast_le.2 this
    push_cast at h
    exact h
  push_cast at h1
  have e1 := mul_le_mul_of_nonneg_right m1 hv
  have e2 := mul_le_mul_of_nonneg_right m2 hx
  have e3 := mul_le_mul_of_nonneg_left hxv m0
  linarith

/-- **scalar core of `lem:cj-doubleprime`**: `R ≤ 0` -/
theorem doubleprime_core {p : ℕ} (hp : p = 7 ∨ p = 11) {t k l : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ k) (h3 : k ≤ l)
    (h4 : l + 2 * t ≤ 2 * p + 1) (h5 : k + l ≤ 2 * p) {h x v B : ℝ} {w d : ℕ → ℝ} (hh : 3 ≤ h) (hx : 0 ≤ x)
    (hv : 0 ≤ v) (C : Costs (2 * p - t) (h + x - 2 + 2 * v) w) (dx : ∀ i, i < l → x ≤ d i)
    (dw : ∀ i, i < l → w i ≤ d i) (dW : ∀ i, 2 * p + 2 - k - l ≤ i → i < l → h + x - 3 + v ≤ d i)
    (dsum : ∑ i ∈ range t, d i ≤ t * (1 - v - x / 2)) (hB1 : 1 - h / 4 ≤ B)
    (hB2 : ∀ j : ℕ, 1 ≤ j → j < p → (j : ℝ) - j * (j - 1) * h / (2 * (p - 1)) ≤ p * B) :
    (k : ℝ) + 2 * l + (8 * l + 2 * p + 1 - 2 * t) / 6 * x + 3 * t * v - ∑ i ∈ range k, d i
      - 2 * ∑ i ∈ range l, d i - 12 * (p * B) ≤ 0 := by
  have hck := check_true hp (mem_cases h1 h2 h3 (by omega) h5)
  have hN : 9 ≤ 2 * p - t := by rcases hp with rfl | rfl <;> omega
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast h1
  have hxv : v + 3 / 2 * x ≤ 1 := by
    have e1 : (t : ℝ) * x ≤ ∑ i ∈ range t, d i := by
      have := Finset.card_nsmul_le_sum (range t) d x fun i hi => dx i (by have := mem_range.1 hi; omega)
      simpa using this
    have : (t : ℝ) * x ≤ t * (1 - v - x / 2) := e1.trans dsum
    have := le_of_mul_le_mul_left this (by linarith)
    linarith
  have at1 := bound1 C hN dx dw h1 (by omega) (by omega)
  have ak1 := bound1 C hN dx dw (r := k) (by omega) (by omega) (by omega)
  have al1 := bound1 C hN dx dw (r := l) (by omega) (by omega) (by omega)
  have at2 := bound2 (r := t) C hN dx dw dW (by omega) (by omega)
  have ak2 := bound2 (r := k) C hN dx dw dW (by omega) (by omega)
  have al2 := bound2 (r := l) C hN dx dw dW (by omega) (by omega)
  unfold check at hck
  extract_lets N m et ek el μ X1 Y1 X2 Y2 W2 c0 cx cv a b θ at hck
  have hμ : (0 : ℝ) ≤ μ := by
    have : 0 ≤ μ := le_max_left _ _
    exact_mod_cast this
  have hD1 : (X1 : ℝ) * x + Y1 * (h + x - 2 + 2 * v) ≤
      μ * ∑ i ∈ range t, d i + ∑ i ∈ range k, d i + 2 * ∑ i ∈ range l, d i := by
    have := mul_le_mul_of_nonneg_left at1 hμ
    simp only [X1, Y1, et, ek, el, N]
    push_cast
    linarith
  have hD2 : (X2 : ℝ) * x + Y2 * (h + x - 2 + 2 * v) + W2 * (h + x - 3 + v) ≤
      μ * ∑ i ∈ range t, d i + ∑ i ∈ range k, d i + 2 * ∑ i ∈ range l, d i := by
    have := mul_le_mul_of_nonneg_left at2 hμ
    simp only [X2, Y2, W2, N, m]
    push_cast
    linarith
  have hsum := mul_le_mul_of_nonneg_left dsum hμ
  -- it is enough to bound the form with any of the three coefficient vectors
  have fin : ∀ X Y W : ℚ, test p c0 cx cv X Y W = true →
      (X : ℝ) * x + Y * (h + x - 2 + 2 * v) + W * (h + x - 3 + v) ≤
        μ * ∑ i ∈ range t, d i + ∑ i ∈ range k, d i + 2 * ∑ i ∈ range l, d i →
      (k : ℝ) + 2 * l + (8 * l + 2 * p + 1 - 2 * t) / 6 * x + 3 * t * v - ∑ i ∈ range k, d i
        - 2 * ∑ i ∈ range l, d i - 12 * (p * B) ≤ 0 := by
    intro X Y W ht hD
    have := test_sound hp ht hh hx hv hxv hB1 hB2
    simp only [c0, cx, cv] at this
    push_cast at this
    linarith
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
  rcases hck with (hc | hc) | ⟨⟨t0, t1⟩, hc⟩
  · exact fin _ _ _ hc (by push_cast; linarith)
  · exact fin _ _ _ hc hD2
  · refine fin _ _ _ hc ?_
    have t0' : (0 : ℝ) ≤ θ := by exact_mod_cast t0
    have t1' : (θ : ℝ) ≤ 1 := by exact_mod_cast t1
    have e1 := mul_le_mul_of_nonneg_left hD1 (sub_nonneg.2 t1')
    have e2 := mul_le_mul_of_nonneg_left hD2 t0'
    simp only [mix]
    push_cast
    linarith

end Shortcut.W8T.R8Full

#print axioms Shortcut.W8T.R8Full.doubleprime_core
