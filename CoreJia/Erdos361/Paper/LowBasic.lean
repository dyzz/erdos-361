module
public import Erdos361.Paper.NumBasic
public import Erdos361.Paper.Statements

@[expose] public section


/-!
# Small cutoffs: the bottom layer alone, orders two and three (numerical part)

Paper (E361_Unified), §10:
* "底层独占时的短反射", the numerical end: `lowCount_bottom`;
* "二阶核", the case `I = 1`: `lowRows_two_word`;
* "三阶核": `lowCount_three`;
* the two scalar comparisons `H + 2x ≤ 3W + (r-2)/2`, `H + 3x ≤ 6W + (r-3)/2` used in §§10–12:
  `phi_add_two_le`, `phi_add_three_le`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract

namespace Erdos361.Paper

/-! ## Short reflection against the budget -/

/-- The value of the short reflection bound at the corner `r = n + 2/(n+3)` of the two budget
lines, after clearing denominators: `p k (p-3) + (pk-n-1)(pk-n-2) ≥ 0`. -/
private theorem low_corner (p k n : ℕ) (hp : 3 ≤ p) :
    0 ≤ (p : ℝ) * k * (p - 3) + (p * k - n - 1) * (p * k - n - 2) := by
  have h1 : (0 : ℤ) ≤ ((p : ℤ) * k - n - 1) * (p * k - n - 2) := by
    rcases le_or_gt ((p : ℤ) * k - n - 1) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
    · exact mul_nonneg h.le (by linarith [Int.add_one_le_iff.mpr h])
  have h2 : (0 : ℝ) ≤ ((p : ℝ) * k - n - 1) * (p * k - n - 2) := by exact_mod_cast h1
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h4 : 0 ≤ (p : ℝ) * k * (p - 3) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- The short reflection bound with parameter `k` is at most `p W`. -/
private theorem low_short_le {r W : ℝ} (hW : 2 * (r * envelope (1 / r)) ≤ W) (p k n : ℕ)
    (hp : 3 ≤ p) (hk : 1 ≤ k) (hn : 1 ≤ n) (h : (n : ℝ) ≤ r) (h' : r ≤ (n : ℝ) + 1)
    (hs : (n : ℝ) + 1 ≤ p * p * (k * (k + 1))) :
    2 * (2 * (k : ℝ) - r / p) / (k * (k + 1)) ≤ p * W := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) < p := by linarith
  have hK : (0 : ℝ) < (k : ℝ) * (k + 1) := by positivity
  have hr : 0 < r := by linarith
  have a := Num.W_ge_line hr hW n hn h h'
  have b := Num.W_ge_const hW n hn h h'
  have hc := low_corner p k n hp
  -- excess at the corner
  have e0 : (2 * (2 * (k : ℝ) - (n + 2 / (n + 3)) / p)) / (k * (k + 1)) ≤ p * (2 / ((n : ℝ) + 3)) := by
    have e : (p : ℝ) * (2 / ((n : ℝ) + 3)) -
        (2 * (2 * (k : ℝ) - (n + 2 / (n + 3)) / p)) / (k * (k + 1)) =
        2 * ((p : ℝ) * k * (p - 3) + (p * k - n - 1) * (p * k - n - 2)) /
          (p * (k * (k + 1)) * (n + 3)) := by
      field_simp; ring
    have : 0 ≤ 2 * ((p : ℝ) * k * (p - 3) + (p * k - n - 1) * (p * k - n - 2)) /
          (p * (k * (k + 1)) * (n + 3)) := by positivity
    linarith
  -- the bound is affine in `r`
  have e1 : 2 * (2 * (k : ℝ) - r / p) / (k * (k + 1)) =
      (2 * (2 * (k : ℝ) - (n + 2 / (n + 3)) / p)) / (k * (k + 1)) +
        (n + 2 / (n + 3) - r) * (2 / (p * (k * (k + 1)))) := by
    field_simp; ring
  have hslope : 0 ≤ 2 / ((p : ℝ) * (k * (k + 1))) := by positivity
  rw [e1]
  rcases le_total ((n : ℝ) + 2 / (n + 3)) r with c | c
  · have h1 := mul_nonneg (sub_nonneg.mpr c) hslope
    have h2 := mul_le_mul_of_nonneg_left b hp0.le
    linarith
  · have h1 : 2 / ((p : ℝ) * (k * (k + 1))) ≤ p * (2 / ((n : ℝ) + 1)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr c)
    have h3 := mul_le_mul_of_nonneg_left a hp0.le
    have e2 : (p : ℝ) * (2 - 2 * r / (n + 1)) =
        p * (2 / ((n : ℝ) + 3)) + (n + 2 / (n + 3) - r) * (p * (2 / ((n : ℝ) + 1))) := by
      field_simp; ring
    linarith

/-- `P_p(d) ≥ d/p`, so `p W ≥ 2` when the prime staircase is paid. -/
private theorem low_active {p : ℕ} {r W : ℝ} (hp : 2 ≤ p) (hr : 0 < r)
    (h : 2 * (r * stair p (1 / r)) ≤ W) : 2 ≤ p * W := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1 : 1 / r ≤ ∑ j ∈ Finset.range (p - 1), max 0 (1 / r - (j : ℝ) / (p - 1 : ℕ)) := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j : ℕ => max 0 (1 / r - (j : ℝ) / (p - 1 : ℕ)))
      (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr (by omega : 0 < p - 1)))
    simp
  have h2 : 1 / r / p ≤ stair p (1 / r) := div_le_div_of_nonneg_right h1 hp0.le
  have h3 := mul_le_mul_of_nonneg_left h2 hr.le
  have e : r * (1 / r / p) = 1 / p := by field_simp
  have h4 := mul_le_mul_of_nonneg_left (h.trans' (by linarith : 2 * (1 / (p : ℝ)) ≤ _)) hp0.le
  have e' : (p : ℝ) * (2 * (1 / p)) = 2 := by field_simp
  linarith

/-- §10: only the bottom layers are present and `p ≥ 3`. -/
theorem lowCount_bottom {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ} (h : LowRows p r W A l v β)
    (hp : 3 ≤ p) (h1 : l 1 = 0) : ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  have hsum : ∑ i ∈ Finset.range p, (l i + v i) = l 0 + v 0 := by
    refine Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) fun i _ hi => ?_
    have a : l i ≤ 0 := h1 ▸ h.l_anti (by omega : 1 ≤ i)
    linarith [h.l_nonneg i, h.v_nonneg i, h.v_le_l i]
  rw [hsum]
  have h3 := h.lt_r
  have hr : 0 < r := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  by_cases hA : A
  swap
  · linarith [low_active (by omega) hr (h.active hA), h.l_le_one 0, h.v_le_l 0]
  have n1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr.le
  have n2 : r ≤ (⌊r⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one r).le
  have n3 : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rcases le_total r p with c | c
  · have hs : (⌊r⌋₊ : ℝ) + 1 ≤ p * p * (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)) := by
      push_cast; nlinarith
    have key := low_short_le h.env p 1 ⌊r⌋₊ hp le_rfl n3 n1 n2 hs
    have e : 2 * (2 * ((1 : ℕ) : ℝ) - r / p) / (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)) = 2 - r / p := by
      push_cast; ring
    rw [e] at key
    have q1 : r / p ≤ 1 := (div_le_one hp0).mpr c
    have := h.short hA
    rw [max_eq_right (by linarith)] at this
    linarith
  · by_contra hcon
    push Not at hcon
    have s := h.short_low hA hp c hcon
    have q : r < ((⌊r / p⌋₊ : ℝ) + 1) * p := (div_lt_iff₀ hp0).mp (Nat.lt_floor_add_one (r / p))
    have q0 : (0 : ℝ) ≤ ⌊r / p⌋₊ := by positivity
    have hs : (⌊r⌋₊ : ℝ) + 1 ≤
        p * p * (((⌊r / p⌋₊ + 1 : ℕ) : ℝ) * (((⌊r / p⌋₊ + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      set k : ℝ := (⌊r / p⌋₊ : ℝ) + 1
      have k1 : 1 ≤ k := by linarith
      have : (3 : ℝ) * 2 * (k * p) ≤ p * (k + 1) * (k * p) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hp' (by linarith) (by norm_num) (by linarith)) (by positivity)
      nlinarith
    have key := low_short_le h.env p (⌊r / p⌋₊ + 1) ⌊r⌋₊ hp (by omega) n3 n1 n2 hs
    push_cast at key
    rw [show ((⌊r / p⌋₊ : ℝ) + 1 + 1) = (⌊r / p⌋₊ : ℝ) + 2 by ring] at key
    linarith

/-! ## The two scalar comparisons -/

/-- `Φ_x(1-x) = k - k(k+1)x/2` with some `k ≥ 2`, for `0 < x ≤ 1/2`. -/
private theorem low_phi_exists {x : ℝ} (hx : 0 < x) (h : x ≤ 1 / 2) :
    ∃ k : ℕ, 2 ≤ k ∧ Phi x (1 - x) = k - x * (k * (k + 1) / 2) := by
  obtain ⟨k, -, h2, h3⟩ := Num.phi_one_exists hx (by linarith)
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
    have hx2 : x = 1 / 2 := by nlinarith
    refine ⟨2, le_rfl, ?_⟩
    rw [Num.phi_third (by linarith) h]; push_cast; ring
  · exact ⟨k, hk, h3⟩

/-- `Φ_x(1-x) + c x ≤ k - k(k+1)w/2 + c w` for some `k`, if `w ≤ x ≤ 1/2` and `c ≤ 3`. -/
private theorem low_phi_mono {x w c : ℝ} (hx : 0 < x) (h : x ≤ 1 / 2) (hw : w ≤ x) (hc : c ≤ 3) :
    ∃ k : ℕ, Phi x (1 - x) + c * x ≤ k - w * (k * (k + 1) / 2) + c * w := by
  obtain ⟨k, hk, e⟩ := low_phi_exists hx h
  refine ⟨k, ?_⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 ≤ (x - w) * ((k : ℝ) * (k + 1) / 2 - c) :=
    mul_nonneg (by linarith) (by nlinarith)
  rw [e]; linarith

/-- `n = ⌊r⌋ ≥ 4`: the budget constant and the bound of `low_phi_mono` at `w = 2/(n+3)`. -/
private theorem low_phi_large {r W x c : ℝ} (hW : 2 * (r * envelope (1 / r)) ≤ W) (h4 : 4 ≤ r)
    (hx : W < x) (h : x ≤ 1 / 2) (hc : c ≤ 3) :
    ∃ n : ℝ, 4 ≤ n ∧ n ≤ r ∧ 2 / (n + 3) ≤ W ∧
      Phi x (1 - x) + c * x ≤ ((n + 2) ^ 2 / 4 + 2 * c) / (n + 3) := by
  have n1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
  have n2 : r ≤ (⌊r⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one r).le
  have n3 : 4 ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast h4)
  have b := Num.W_ge_const hW ⌊r⌋₊ (by omega) n1 n2
  have n4 : (4 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast n3
  refine ⟨⌊r⌋₊, n4, n1, b, ?_⟩
  generalize (⌊r⌋₊ : ℝ) = n at *
  have hw : 0 < 2 / (n + 3) := by apply div_pos <;> linarith
  obtain ⟨k, hk⟩ := low_phi_mono (by linarith) h (by linarith : 2 / (n + 3) ≤ x) hc
  refine hk.trans ?_
  have hn : 0 < n + 3 := by linarith
  have e : (k : ℝ) - 2 / (n + 3) * (k * (k + 1) / 2) + c * (2 / (n + 3)) =
      (k * (n + 2 - k) + 2 * c) / (n + 3) := by field_simp; ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hn.le
  nlinarith [sq_nonneg (n + 2 - 2 * (k : ℝ))]

/-- §10: `H_x + 2x ≤ 3W + (r-2)/2` for `W < x ≤ 1/2`, `r > 3`. -/
theorem phi_add_two_le {r W x : ℝ} (hr : 3 < r) (hW : 2 * (r * envelope (1 / r)) ≤ W)
    (hx : W < x) (h : x ≤ 1 / 2) : Phi x (1 - x) + 2 * x ≤ 3 * W + (r - 2) / 2 := by
  rcases le_total r 4 with h4 | h4
  · obtain ⟨a, -, c⟩ := Num.W_three hr.le h4 hW
    rw [Num.phi_third (by linarith) h]; linarith
  · obtain ⟨n, n4, n1, b, e⟩ := low_phi_large hW h4 hx h (by norm_num : (2 : ℝ) ≤ 3)
    have hn : 0 < n + 3 := by linarith
    have : ((n + 2) ^ 2 / 4 + 2 * 2) / (n + 3) ≤ 3 * (2 / (n + 3)) + (n - 2) / 2 := by
      rw [div_le_iff₀ hn, show (3 * (2 / (n + 3)) + (n - 2) / 2) * (n + 3) =
        6 + (n - 2) * (n + 3) / 2 by field_simp; ring]
      nlinarith
    linarith

/-- §10: `H_x + 3x ≤ 6W + (r-3)/2` for `W < x ≤ 1/2`, `r > 3`. -/
theorem phi_add_three_le {r W x : ℝ} (hr : 3 < r) (hW : 2 * (r * envelope (1 / r)) ≤ W)
    (hx : W < x) (h : x ≤ 1 / 2) : Phi x (1 - x) + 3 * x ≤ 6 * W + (r - 3) / 2 := by
  rcases le_total r 4 with h4 | h4
  · obtain ⟨a, -, c⟩ := Num.W_three hr.le h4 hW
    rw [Num.phi_third (by linarith) h]; linarith
  · obtain ⟨n, n4, n1, b, e⟩ := low_phi_large hW h4 hx h (le_refl (3 : ℝ))
    have hn : 0 < n + 3 := by linarith
    have : ((n + 2) ^ 2 / 4 + 2 * 3) / (n + 3) ≤ 6 * (2 / (n + 3)) + (n - 3) / 2 := by
      rw [div_le_iff₀ hn, show (6 * (2 / (n + 3)) + (n - 3) / 2) * (n + 3) =
        12 + (n - 3) * (n + 3) / 2 by field_simp; ring]
      nlinarith
    linarith

/-! ## Words of two and three layers -/

/-- (L) for a positive complementary pair: `V_j + L_i ≤ H_x - (r-2)/2`. -/
private theorem low_pair {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ} (h : LowRows p r W A l v β)
    {i j : ℕ} (hj : 0 < v j) (hi : 0 < l i) (hm : p - 1 ≤ j + i) :
    v j + l i ≤ Phi (l 0) (1 - l 0) - (r - 2) / 2 := by
  have a := h.word j [i] (by simp) hj (by simpa using hi) (by simpa using hm)
  have := h.lt_r
  norm_num at a
  rw [max_eq_left (by linarith)] at a
  linarith

/-- (L) for `X_i, X_i, Y_j`: `V_j + 2 L_i ≤ H_x - (r-3)/2`. -/
private theorem low_triple {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ} (h : LowRows p r W A l v β)
    {i j : ℕ} (hj : 0 < v j) (hi : 0 < l i) (hm : p - 1 ≤ j + (i + i)) :
    v j + 2 * l i ≤ Phi (l 0) (1 - l 0) - (r - 3) / 2 := by
  have a := h.word j [i, i] (by simp) hj (by simpa using hi) (by simpa using hm)
  have := h.lt_r
  norm_num at a
  rw [max_eq_left (by linarith)] at a
  linarith

private theorem low_W_nonneg {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ}
    (h : LowRows p r W A l v β) : 0 ≤ W := by
  have h3 := h.lt_r
  exact (Num.W_ge_const h.env ⌊r⌋₊ (Nat.le_floor (by norm_num; linarith))
    (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one r).le).trans' (by positivity)

/-! ## Order two -/

/-- §10, order two, the case `I = 1`. -/
theorem lowRows_two_word {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ} (h : LowRows 2 r W A l v β)
    (h1 : 0 < l 1) : ∑ i ∈ Finset.range 2, (l i + v i) ≤ 2 * W := by
  have v1 : v 1 = 0 := h.v_top 1 (by norm_num)
  have a := low_pair h h.v0 h1 (by norm_num)
  have h3 := h.lt_r
  have hW := low_W_nonneg h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rcases le_total (1 / 2) (l 0) with hx | hx
  · rw [Num.phi_dense hx (h.l_le_one 0)] at a
    rcases le_total r 4 with h4 | h4
    · linarith [(Num.W_three h3.le h4 h.env).1]
    · linarith
  · linarith [phi_add_two_le h3 h.env h.l0 hx, h.l0]

/-! ## Order three -/

private theorem low_three_pos {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ} (h : LowRows 3 r W A l v β)
    (h1 : 0 < l 1) : l 0 + v 0 + (l 1 + v 1) + l 2 ≤ 3 * W := by
  have h3 := h.lt_r
  have l0 := h.l0
  have l01 := h.l_anti (by norm_num : 0 ≤ 1)
  have v0l := h.v_le_l 0
  have t := low_triple h h.v0 h1 (by norm_num)
  have p20 : 0 < l 2 → v 0 + l 2 ≤ _ := fun h2 => low_pair h h.v0 h2 (by norm_num)
  have p11 : 0 < v 1 → v 1 + l 1 ≤ _ := fun h2 => low_pair h h2 h1 (by norm_num)
  have v0 := h.v0
  rcases le_total (1 / 2) (l 0) with hx | hx
  · rw [Num.phi_dense hx (h.l_le_one 0)] at t p20 p11
    have l2 : l 2 = 0 := by
      by_contra hne
      have := lt_of_le_of_ne (h.l_nonneg 2) (Ne.symm hne)
      linarith [p20 this]
    have v1 : v 1 = 0 := by
      by_contra hne
      have := lt_of_le_of_ne (h.v_nonneg 1) (Ne.symm hne)
      linarith [p11 this]
    linarith [(Num.W_three h3.le (by linarith) h.env).2.2]
  · have b2 := phi_add_two_le h3 h.env h.l0 hx
    have b3 := phi_add_three_le h3 h.env h.l0 hx
    rcases (h.l_nonneg 2).eq_or_lt with l2 | l2 <;> rcases (h.v_nonneg 1).eq_or_lt with v1 | v1
    · linarith
    · linarith [p11 v1]
    · linarith [p20 l2]
    · linarith [p11 v1, p20 l2]

/-- §10, the kernel of order three (numerical part). -/
theorem lowCount_three : LowCount (· = 3) := by
  rintro p r W A l v β rfl h
  rcases (h.l_nonneg 1).eq_or_lt with h1 | h1
  · exact lowCount_bottom h le_rfl h1.symm
  · have v2 : v 2 = 0 := h.v_top 2 (by norm_num)
    have := low_three_pos h h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    linarith

end Erdos361.Paper
end
