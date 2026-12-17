module
public import Erdos361.Paper.Window.Average

@[expose] public section


/-!
# §5: the single band and the low corners

* `low_windows`: (Z1) for `b₀, b₁, b₂` copies of three windows, in the form used everywhere;
* `single_band`: one window, `d ≤ 2a`;
* `low_corners`: the corners `n/((n-1)(n-2))`, `n ≥ 7`.  In the unit `L = (n-1)(n-2)` the corner
  is `n` and the bound is `1`.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window

variable {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

/-- (Z1) for `b₀` windows at `x`, `b₁` at `y`, `b₂` at `z`. -/
theorem low_windows (h : Win L a G T) (b₀ b₁ b₂ : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    b₀ * (G x - G (x - a)) + b₁ * (G y - G (y - a)) + b₂ * (G z - G (z - a)) ≤
      max a (b₀ * x + b₁ * y + b₂ * z - L) := by
  have := h.Z1 (List.replicate b₀ x ++ List.replicate b₁ y ++ List.replicate b₂ z) (by
    intro t ht
    simp only [List.mem_append, List.mem_replicate] at ht
    rcases ht with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> assumption)
  simpa only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    nsmul_eq_mul] using this

/-- The single band bound: `G d = W(d)` for `d ≤ 2a`. -/
theorem single_band (h : Win L a G T) {d : ℝ} {r : ℕ} (hr : 2 ≤ r) (h0 : 0 ≤ d)
    (hda : d ≤ 2 * a) : G d ≤ max (L / (r * (r + 1))) (d - L / r) := by
  have hL := h.L_pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have e : L / r - L / (r + 1) = L / (r * (r + 1)) := by field_simp; ring
  rcases le_total d a with hd | hd
  · rw [h.low hd]
    exact le_max_of_le_left (by positivity)
  rcases le_total a (L / (r + 1)) with hc | hc
  · have h1 := low_windows h r 0 0 h0 le_rfl le_rfl
    rw [h.low (by linarith : d - a ≤ a)] at h1
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at h1
    rcases le_max_iff.mp h1 with h2 | h2
    · refine le_max_of_le_left ?_
      have : G d ≤ a / r := by rw [le_div_iff₀ hr0]; linarith
      refine this.trans ((div_le_div_of_nonneg_right hc hr0.le).trans_eq ?_)
      rw [div_div, mul_comm]
    · refine le_max_of_le_right ?_
      refine le_of_mul_le_mul_left (h2.trans_eq ?_) hr0
      field_simp
  · have h1 := h.center (t := 0) (c := L / r) h.time_zero hr (by field_simp; ring) hd
    rw [h.low le_rfl, sub_zero] at h1
    exact h1.trans (max_le_max (by linarith) le_rfl)

private theorem low_div {c d H : ℝ} (hk : c * H ≤ d) (h0 : 0 < c) (hd : d ≤ c) : H ≤ 1 :=
  le_of_mul_le_mul_left (by linarith : c * H ≤ c * 1) h0

/-- `N ≥ 3`, with `n = p + 3`. -/
private theorem low_many (h : Win L a G T) {p N : ℕ} (hp : 4 ≤ p) (hL : L = (p + 2) * (p + 1))
    (hN : 3 ≤ N) (h1 : N * a ≤ p + 3) (h2 : (p : ℝ) + 3 ≤ (N + 1) * a) : G (p + 3) ≤ 1 := by
  have ha := h.a_pos
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have z := h.z2 N p (p + 3) a (by omega) (by omega) h1 h2 (by rw [hL]; linarith) le_rfl
    (by linarith)
  have rf := h.refl 2
  rw [show L - 2 = p * (p + 3) by rw [hL]; ring] at rf
  rw [h.low le_rfl, mul_zero, add_zero] at z
  have hH := h.nonneg (p + 3)
  set H := G (p + 3)
  have key : ∀ c : ℝ, 1 / (N : ℝ) ≤ c →
      (p * (p + 1) / 2 + p * (p - 1) * (1 / 2 - c)) * H ≤
        p * (p + 1) / 2 + p - 1 + G 2 - G (p * a) := by
    intro c hc
    have i1 : (p * (p + 1) / 2 + p * (p - 1) * (1 / 2 - c) : ℝ) ≤ p * (p - (p - 1) / N) := by
      have : (p : ℝ) * (p - 1) * (1 / N) ≤ p * (p - 1) * c :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith) (by linarith))
      have e : (p : ℝ) * (p - (p - 1) / N) = p * p - p * (p - 1) * (1 / N) := by ring
      rw [e]; linarith
    have := mul_le_mul_of_nonneg_right i1 hH
    rw [hL] at rf
    linarith
  rcases lt_or_ge (p * a) 2 with hpa | hpa
  · -- many windows
    have hN13 : (13 : ℝ) ≤ N := by
      have : (12 : ℝ) < N := by
        by_contra hc
        have : ((N : ℝ) + 1) * a ≤ 13 * a := by gcongr; linarith
        nlinarith
      exact_mod_cast this
    have k := key (1 / 13) (one_div_le_one_div_of_le (by norm_num) hN13)
    have l := h.lip hpa.le
    have pa : 0 ≤ (p : ℝ) * a := by positivity
    exact low_div k (by nlinarith) (by nlinarith)
  have m := h.mono hpa
  rcases le_or_gt 4 N with hN4 | hN4
  · have k := key (1 / 4) (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN4))
    exact low_div k (by nlinarith) (by nlinarith)
  obtain rfl : N = 3 := by omega
  have k := key (1 / 3) (by norm_num)
  norm_num at h1 h2
  rcases le_or_gt 6 p with hp6 | hp6
  · have : (6 : ℝ) ≤ p := by exact_mod_cast hp6
    exact low_div k (by nlinarith) (by nlinarith)
  rcases le_or_gt 2 a with h2a | h2a
  · rw [h.low h2a] at k
    have m2 : H ≤ G (p * a) := h.mono (by nlinarith)
    have k' : (p * (p + 1) / 2 + p * (p - 1) * (1 / 2 - 1 / 3) + 1) * H ≤
        p * (p + 1) / 2 + p - 1 := by linarith
    exact low_div k' (by nlinarith) (by nlinarith)
  obtain rfl : p = 4 := by
    by_contra hne
    obtain rfl : p = 5 := by omega
    norm_num at h2; linarith
  norm_num at h1 h2 hL
  have w := low_windows h 2 2 2 (x := 7) (y := 7 - a) (z := 7 - a - a) (by norm_num)
    (by linarith) (by linarith)
  rw [h.low (by linarith : 7 - a - a - a ≤ a), max_eq_left (by norm_num; linarith)] at w
  have : H = G 7 := by norm_num [H]
  norm_num at w
  linarith

/-- `N = 2`, long windows, with `n = p + 4`. -/
private theorem low_two_long (h : Win L a G T) {p : ℕ} (hp : 3 ≤ p) (hL : L = (p + 3) * (p + 2))
    (h1 : 2 * a ≤ p + 4) (h2 : (p : ℝ) + 6 ≤ 3 * a) (h3 : 2 * ((p : ℝ) + 4) ≤ 5 * a) :
    G (p + 4) ≤ 1 := by
  have ha := h.a_pos
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have z := h.z2 2 p (p + 4) a le_rfl (by omega) (by norm_num; linarith) (by norm_num; linarith)
    (by rw [hL]; linarith) le_rfl (by norm_num; linarith)
  have rf := h.refl (p + 6)
  rw [show L - (p + 6) = p * (p + 4) by rw [hL]; ring] at rf
  rw [h.low le_rfl, mul_zero, add_zero] at z
  have w := h.win_a (x := p + 4) (y := p + 4 - a) (by linarith) (by linarith)
    (by rw [hL]; nlinarith)
  rw [h.low (by linarith : (p : ℝ) + 4 - a - a ≤ a)] at w
  have tele : ∀ i : ℕ, i * G (p + 4) ≤ G ((3 + i : ℕ) * a) - G (3 * a) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hi : (0 : ℝ) ≤ i * a := by positivity
      have := h.wmono_a (x := p + 4 + (p + 4 - a)) (y := ((3 + (i + 1) : ℕ) : ℝ) * a)
        (by push_cast; linarith)
      rw [show ((3 + (i + 1) : ℕ) : ℝ) * a - a = (3 + i : ℕ) * a by push_cast; ring] at this
      push_cast at this ih ⊢
      linarith
  have t := tele (p - 3)
  rw [show 3 + (p - 3) = p by omega, Nat.cast_sub hp] at t
  have m := h.mono h2
  rw [hL] at rf
  push_cast at z t
  have k : ((p : ℝ) * (p - (p - 1) / 2) + (p - 3)) * G (p + 4) ≤
      (p + 3) * (p + 2) / 2 - (p + 6) := by linarith
  exact low_div k (by nlinarith) (by nlinarith)

/-- `N = 2`, `n ≥ 10`, `a ≤ 2n/5`. -/
private theorem low_two_large (h : Win L a G T) {n : ℕ} (hn : 10 ≤ n)
    (hL : L = ((n : ℝ) - 1) * (n - 2)) (h1 : (n : ℝ) ≤ 3 * a) (h2 : 5 * a ≤ 2 * n) :
    G n ≤ 1 := by
  have ha := h.a_pos
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨q, q1, q2, q3⟩ : ∃ q : ℕ, 2 * n ≤ 5 * q ∧ 5 * q ≤ 2 * n + 4 ∧
      5 * n * q + 8 * n ≤ 3 * (n * n) + 6 := by
    refine ⟨(2 * n + 4) / 5, by omega, by omega, ?_⟩
    rcases lt_or_ge n 12 with hc | hc
    · interval_cases n <;> norm_num
    · have : 5 * ((2 * n + 4) / 5) ≤ 2 * n + 4 := by omega
      nlinarith
  have q1' : 2 * (n : ℝ) ≤ 5 * q := by exact_mod_cast q1
  have q3' : 5 * (n : ℝ) * q + 8 * n ≤ 3 * (n * n) + 6 := by exact_mod_cast q3
  have w := low_windows h q q 0 (x := n) (y := n - a) (z := 0) (by linarith) (by linarith) le_rfl
  have hq : (0 : ℝ) ≤ q := by positivity
  rw [h.low (by linarith : (n : ℝ) - a - a ≤ a), max_eq_left (by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ q + 1)
    rw [hL]; push_cast; linarith)] at w
  push_cast at w
  have : (q : ℝ) * G n ≤ q * 1 := by linarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- `n = 7`, `8/3 ≤ a ≤ 3`. -/
private theorem low_seven (h : Win L a G T) (hL : L = 30) (h1 : 8 ≤ 3 * a) (h2 : a ≤ 3) :
    G 7 ≤ 1 := by
  subst hL
  have z3 := h.z2 2 3 7 4 le_rfl (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num) (by linarith) (by norm_num; linarith)
  have z2 := h.z2 2 2 7 a le_rfl (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num) le_rfl (by norm_num; linarith)
  norm_num at z3 z2
  rw [h.low le_rfl] at z2
  have r9 := h.refl 9
  have r8 := h.refl 8
  have r14 := h.refl 14
  norm_num at r9 r8 r14
  have l4 := h.low (by linarith : 4 - a ≤ a)
  have l7 := h.low (by linarith : 7 - a - a ≤ a)
  have w12 := h.win_a (x := 8) (y := 4) (by norm_num) (by norm_num) (by linarith)
  norm_num at w12
  have m12 := h.mono (by linarith : 9 ≤ 12 - a)
  have m2 := h.mono (by linarith : 8 - a ≤ 2 * a)
  have an := h.anchor 1 1 (u := 4) (v := 7 - a) (by norm_num; linarith) (by norm_num; linarith)
  norm_num at an
  rw [h.low le_rfl, show 4 + (7 - a) = 11 - a by ring] at an
  have d := h.dilate (by linarith : 8 ≤ 11 - a) 2 0
  norm_num at d
  have w14 := h.win_a (x := 7) (y := 7) (by norm_num) (by norm_num) (by linarith)
  have w22 := h.win_a (x := 14) (y := 8) (by norm_num) (by norm_num) (by linarith)
  have v15 := h.win_a (x := 7) (y := 7 - a) (by norm_num) (by linarith) (by linarith)
  have v22 := h.win_a (x := 7 + (7 - a)) (y := 8) (by linarith) (by norm_num) (by linarith)
  norm_num at w14 w22
  rw [show 7 + (7 - a) + 8 - a = 2 * (11 - a) by ring,
    show 7 + (7 - a) + 8 = 22 - a by ring] at v22
  linarith

/-- The corner `n` in the unit `L = (n-1)(n-2)`. -/
private theorem low_corner (h : Win L a G T) {n : ℕ} (hn : 7 ≤ n)
    (hL : L = ((n : ℝ) - 1) * (n - 2)) : G n ≤ 1 := by
  have ha := h.a_pos
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total (n : ℝ) (2 * a) with hc | hc
  · have s := single_band h (r := n - 2) (by omega) (by linarith) hc
    rw [Nat.cast_sub (by omega)] at s
    have e1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have e2 : (n : ℝ) - 2 ≠ 0 := by linarith
    refine s.trans (max_le (le_of_eq ?_) (le_of_eq ?_))
    · rw [hL]; push_cast
      rw [show (n : ℝ) - 2 + 1 = n - 1 by ring]; field_simp
    · rw [hL]; push_cast; field_simp; ring
  rcases le_total (3 * a) n with h3 | h3
  · set N := ⌊(n : ℝ) / a⌋₊
    have n1 : (N : ℝ) * a ≤ n := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
    have n2 : (n : ℝ) ≤ (N + 1) * a := ((div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)).le
    have n3 : 3 ≤ N := Nat.le_floor (by rw [le_div_iff₀ ha]; exact_mod_cast h3)
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 3 := ⟨n - 3, by omega⟩
    push_cast at *
    exact low_many h (by omega) (by rw [hL]; ring) n3 n1 n2
  by_cases hl : (n : ℝ) + 2 ≤ 3 * a ∧ 2 * (n : ℝ) ≤ 5 * a
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
    push_cast at *
    exact low_two_long h (by omega) (by rw [hL]; ring) hc (by linarith) hl.2
  rcases le_or_gt 10 n with h10 | h10
  · have : (10 : ℝ) ≤ n := by exact_mod_cast h10
    refine low_two_large h h10 hL h3 ?_
    by_contra hh
    exact hl ⟨by linarith, by linarith⟩
  have W : ∀ b c : ℕ, b * (n : ℝ) + c * (n - a) ≤ L + a →
      b * (G n - G (n - a)) + c * G (n - a) ≤ a := by
    intro b c hbc
    have := low_windows h b c 0 (x := n) (y := n - a) (z := 0) (by linarith) (by linarith) le_rfl
    rw [h.low (by linarith : (n : ℝ) - a - a ≤ a), max_eq_left (by push_cast; linarith)] at this
    push_cast at this
    linarith
  obtain rfl | rfl | rfl : n = 7 ∨ n = 8 ∨ n = 9 := by omega
  · norm_num at hL h3 hc hl W ⊢
    rcases le_total a (5 / 2) with c | c
    · have w1 := W 3 2 (by norm_num; linarith)
      have w2 := W 0 6 (by norm_num; linarith)
      norm_num at w1 w2
      linarith
    rcases le_total (3 * a) 8 with c' | c'
    · have w1 := W 4 1 (by norm_num; linarith)
      have w2 := W 0 6 (by norm_num; linarith)
      norm_num at w1 w2
      linarith
    · refine low_seven h hL c' ?_
      by_contra hh
      linarith [hl (by linarith)]
  · norm_num at hL h3 hc hl W ⊢
    have hh : 3 * a ≤ 10 := by
      by_contra hh
      linarith [hl (by linarith)]
    rcases le_total a (16 / 5) with c | c
    · have w1 := W 4 2 (by norm_num; linarith)
      have w2 := W 0 8 (by norm_num; linarith)
      norm_num at w1 w2
      linarith
    · have w1 := W 2 6 (by norm_num; linarith)
      have w2 := W 5 1 (by norm_num; linarith)
      norm_num at w1 w2
      linarith
  · norm_num at hL h3 hc hl W ⊢
    have hh : 3 * a ≤ 11 := by
      by_contra hh
      linarith [hl (by linarith)]
    rcases le_total a (16 / 5) with c | c
    · have w1 := W 4 3 (by norm_num; linarith)
      have w2 := W 3 4 (by norm_num; linarith)
      norm_num at w1 w2
      linarith
    · have w1 := W 4 4 (by norm_num; linarith)
      norm_num at w1
      linarith

/-- **All low corners.** -/
theorem low_corners (h : Win L a G T) : LowCorners L G := by
  intro n hn
  have hL := h.L_pos
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : (0 : ℝ) < ((n : ℝ) - 1) * (n - 2) := mul_pos (by linarith) (by linarith)
  have hc : 0 < ((n : ℝ) - 1) * (n - 2) / L := div_pos hM hL
  have := low_corner (h.scale hc) hn (div_mul_cancel₀ _ hL.ne')
  change ((n : ℝ) - 1) * (n - 2) / L * G (n / (((n : ℝ) - 1) * (n - 2) / L)) ≤ 1 at this
  rw [show (n : ℝ) / (((n : ℝ) - 1) * (n - 2) / L) = L * (n / ((n - 1) * (n - 2))) by
    rw [div_div_eq_mul_div]; ring] at this
  rw [mul_one_div, le_div_iff₀ hM]
  rw [div_mul_eq_mul_div, div_le_one hL] at this
  linarith

end Erdos361.Paper.Window
end
