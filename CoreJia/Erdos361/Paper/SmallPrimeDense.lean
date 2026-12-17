module
public import Erdos361.Paper.NumBasic

@[expose] public section


/-!
# Kernels of order 5 and 7, dense case (E361_Unified §12, first half)

`p ∈ {5, 7}`, `3 < r`, `x = l 0 > 1/2`, `l 1 > 0`.  We extract finitely many linear rows (the words
of formula (L), the centred reflections (R), the short reflection and the lower bounds for the
budget) and close every case of the supports `I = max {i : l i > 0}`, `J = max {j : v j > 0}`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract

namespace Erdos361.Paper

namespace SmallDense

variable {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ}

/-- Formula (L) in the dense range, for a word of `k ≤ r` layers. -/
theorem word_le (h : LowRows p r W A l v β) (hd : 1 / 2 < l 0) (j : ℕ) (w : List ℕ) (hw : w ≠ [])
    (hj : 0 < v j) (hi : ∀ i ∈ w, 0 < l i) (hm : p - 1 ≤ j + w.sum)
    (hk : (w.length : ℝ) + 1 ≤ r) :
    l 0 + v j + (w.map l).sum ≤ 1 + ((w.length : ℝ) + 1 - r) / 2 := by
  have := h.word j w hw hj hi hm
  rw [Num.phi_dense hd.le (h.l_le_one 0), max_eq_left (by linarith)] at this
  linarith

/-- Formula (L) in the dense range, for a word of `k ≥ r` layers. -/
theorem word_ge (h : LowRows p r W A l v β) (hd : 1 / 2 < l 0) (j : ℕ) (w : List ℕ) (hw : w ≠ [])
    (hj : 0 < v j) (hi : ∀ i ∈ w, 0 < l i) (hm : p - 1 ≤ j + w.sum)
    (hk : r ≤ (w.length : ℝ) + 1) :
    l 0 + v j + (w.map l).sum ≤ 1 + ((w.length : ℝ) + 1 - r) := by
  have := h.word j w hw hj hi hm
  rw [Num.phi_dense hd.le (h.l_le_one 0), max_eq_right (by linarith)] at this
  linarith

/-- The three alternatives of (R). -/
theorem center_cases (h : LowRows p r W A l v β) (hd : 1 / 2 < l 0) (n i j : ℕ) (hn : 2 ≤ n)
    (hi : 0 < l i) (hj : 0 < v j) (hm : p - 1 ≤ n * i + j) :
    n * l i + v j ≤ 2 - 2 * l 0 ∨ n * l i + v j ≤ n + 1 - r ∨
      2 * (n * l i) + v j ≤ 2 - 2 * l 0 + (n + 1 - r) := by
  have := h.center hd n i j hn hi hj hm
  rcases max_cases (0 : ℝ) (2 - 2 * l 0 - n * l i) with ⟨e, _⟩ | ⟨e, _⟩ <;>
  rcases max_cases (0 : ℝ) (n + 1 - r - n * l i) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] at this
  · linarith
  · right; left; linarith
  · left; linarith
  · right; right; linarith

/-- The budget and the sum `z = x + y`: either `z ≤ max 1 (2 - r/p)` (short reflection), or the prime
staircase is paid. -/
theorem budget (h : LowRows p r W A l v β) (hp : 3 ≤ p) :
    (l 0 + v 0 ≤ 1 ∨ l 0 + v 0 ≤ 2 - r / p) ∧ A ∨
      (2 ≤ p * W ∧ 2 * (2 - r / (p - 1 : ℕ)) ≤ p * W) := by
  by_cases hA : A
  · exact .inl ⟨le_max_iff.mp (h.short hA), hA⟩
  right
  have hr : 0 < r := by linarith [h.lt_r]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hm0 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have h1 := h.active hA
  have h2 : (∑ j ∈ Finset.range 2, max 0 (1 / r - (j : ℝ) / (p - 1 : ℕ))) ≤
      ∑ j ∈ Finset.range (p - 1), max 0 (1 / r - (j : ℝ) / (p - 1 : ℕ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => le_max_left _ _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_div, sub_zero, zero_add] at h2
  have h3 := le_max_right (0 : ℝ) (1 / r)
  have h4 := le_max_right (0 : ℝ) (1 / r - 1 / (p - 1 : ℕ))
  have h5 := le_max_left (0 : ℝ) (1 / r - 1 / (p - 1 : ℕ))
  have h6 : 2 * (r * ∑ j ∈ Finset.range (p - 1), max 0 (1 / r - (j : ℝ) / (p - 1 : ℕ))) ≤ p * W := by
    have := mul_le_mul_of_nonneg_left h1 hp0.le
    unfold stair at this
    refine le_trans (le_of_eq ?_) this
    field_simp
  have e1 : r * (1 / r) = 1 := by field_simp
  constructor
  · have := mul_le_mul_of_nonneg_left (show 1 / r ≤ ∑ j ∈ Finset.range (p - 1),
      max 0 (1 / r - (j : ℝ) / (p - 1 : ℕ)) by linarith) hr.le
    linarith
  · have := mul_le_mul_of_nonneg_left (show 1 / r + (1 / r - 1 / (p - 1 : ℕ)) ≤
      ∑ j ∈ Finset.range (p - 1), max 0 (1 / r - (j : ℝ) / (p - 1 : ℕ)) by linarith) hr.le
    have e2 : r * (1 / r + (1 / r - 1 / (p - 1 : ℕ))) = 2 - r / (p - 1 : ℕ) := by
      field_simp; ring
    linarith

/-- Budget lines, band by band. -/
theorem bands (h : LowRows p r W A l v β) (h8 : r ≤ 8) :
    (r ≤ 4 ∧ 2 - r / 2 ≤ W ∧ (28 - r) / 69 ≤ W) ∨
    (4 ≤ r ∧ r ≤ 5 ∧ 2 - 2 * r / 5 ≤ W ∧ r / 15 ≤ W) ∨
    (5 ≤ r ∧ r ≤ 6 ∧ 1 / 4 ≤ W) ∨ (6 ≤ r ∧ r ≤ 7 ∧ 2 / 9 ≤ W) ∨ (7 ≤ r ∧ 1 / 5 ≤ W) := by
  have h3 := h.lt_r
  have hr : 0 < r := by linarith
  rcases le_total r 4 with h4 | h4
  · obtain ⟨a, b, -⟩ := Num.W_three h3.le h4 h.env
    exact .inl ⟨h4, a, b⟩
  rcases le_total r 5 with h5 | h5
  · have a := Num.W_ge_line hr h.env 4 (by norm_num) (by exact_mod_cast h4) (by norm_num; exact h5)
    have b := Num.W_ge_band hr h.env 4 (by norm_num; exact h5)
    norm_num at a b
    exact .inr (.inl ⟨h4, h5, by linarith, by linarith⟩)
  rcases le_total r 6 with h6 | h6
  · have a := Num.W_ge_const h.env 5 (by norm_num) (by exact_mod_cast h5) (by norm_num; exact h6)
    norm_num at a
    exact .inr (.inr (.inl ⟨h5, h6, by linarith⟩))
  rcases le_total r 7 with h7 | h7
  · have a := Num.W_ge_const h.env 6 (by norm_num) (by exact_mod_cast h6) (by norm_num; exact h7)
    norm_num at a
    exact .inr (.inr (.inr (.inl ⟨h6, h7, by linarith⟩)))
  · have a := Num.W_ge_const h.env 7 (by norm_num) (by exact_mod_cast h7) (by norm_num; exact h8)
    norm_num at a
    exact .inr (.inr (.inr (.inr ⟨h7, by linarith⟩)))

theorem pos_of_lt {f : ℕ → ℝ} (hf : Antitone f) {i j : ℕ} (hij : i ≤ j) (h : 0 < f j) : 0 < f i :=
  h.trans_le (hf hij)

/-- Two complementary positive layers are impossible. -/
theorem no_pair (h : LowRows p r W A l v β) (hd : 1 / 2 < l 0) {i j : ℕ} (hi : 0 < l i)
    (hj : 0 < v j) (hm : p - 1 ≤ i + j) : False := by
  have := word_le h hd j [i] (by simp) hj (by simpa using hi) (by simpa using by omega)
    (by simp; linarith [h.lt_r])
  simp at this
  linarith [h.lt_r]

theorem dense_five (h : LowRows 5 r W A l v β) (hd : 1 / 2 < l 0) (h1 : 0 < l 1) :
    ∑ i ∈ Finset.range 5, (l i + v i) ≤ 5 * W := by
  have h3 := h.lt_r
  have y0 := h.v0
  have l4 : l 4 = 0 := le_antisymm
    (not_lt.mp fun q => no_pair h hd q y0 (by norm_num)) (h.l_nonneg 4)
  have v4 := h.v_top 4 (by norm_num)
  have v3 : v 3 = 0 := le_antisymm
    (not_lt.mp fun q => no_pair h hd h1 q (by norm_num)) (h.v_nonneg 3)
  have v2 : v 2 = 0 := le_antisymm
    (not_lt.mp fun q => no_pair h hd (q.trans_le (h.v_le_l 2)) q (by norm_num)) (h.v_nonneg 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, l4, v4, v3, v2]
  have x1 := h.l_le_one 0
  have yx := h.v_le_l 0
  have ba := h.v_le_l 1
  have b0 := h.v_nonneg 1
  have a1 := h.l_anti (show 0 ≤ 1 by norm_num)
  have ca := h.l_anti (show 1 ≤ 2 by norm_num)
  have ec := h.l_anti (show 2 ≤ 3 by norm_num)
  have c0 := h.l_nonneg 2
  have e0 := h.l_nonneg 3
  have hr6 : r < 6 := by
    by_contra q
    have := word_le h hd 0 [1, 1, 1, 1] (by simp) y0 (by simpa using h1) (by simp)
      (by norm_num; linarith)
    norm_num at this
    linarith
  have hB := budget h (by norm_num)
  have hb := bands h (by linarith)
  norm_num at hB
  rcases c0.eq_or_lt with c0 | c0
  · have e0 : l 3 = 0 := by linarith
    rw [← c0, e0]
    rcases b0.eq_or_lt with b0 | b0
    · have R := center_cases h hd 4 1 0 (by norm_num) h1 y0 (by norm_num)
      rw [← b0]
      norm_num at R
      rcases R with R | R | R <;> rcases hB with ⟨hB | hB, -⟩ | ⟨hB, hB'⟩ <;>
        rcases hb with hb | hb | hb | hb | hb <;> linarith
    · have T := h.transfer 1 1 3 le_rfl b0 (by exact_mod_cast h3.le) (by norm_num)
      have R := center_cases h hd 3 1 1 (by norm_num) h1 b0 (by norm_num)
      norm_num at R
      rcases hB with ⟨hB | hB, -⟩ | ⟨hB, hB'⟩
      · rcases hb with hb | hb | hb | hb | hb <;> linarith
      · rcases hb with hb | hb | hb | hb | hb <;> linarith
      · rcases R with R | R | R <;> linarith
  · have R := word_le h hd 0 [2, 2] (by simp) y0 (by simpa using c0) (by simp) (by norm_num; linarith)
    norm_num at R
    have hW : 28 / 79 ≤ W := (Num.W_three h3.le (by linarith) h.env).2.2
    rcases b0.eq_or_lt with b0 | b0
    · -- `Θ ≤ s + ℓ₁ + 2ℓ₂`
      have R' := center_cases h hd 4 1 0 (by norm_num) h1 y0 (by norm_num)
      rw [← b0]
      norm_num at R'
      rcases R' with R' | R' | R' <;> linarith
    · have e0 : l 3 = 0 := le_antisymm
        (not_lt.mp fun q => no_pair h hd q b0 (by norm_num)) e0
      have R' := word_le h hd 1 [1, 2] (by simp) b0 (by simp [h1, c0]) (by simp)
        (by norm_num; linarith)
      norm_num at R'
      rw [e0]
      linarith

theorem dense_seven (h : LowRows 7 r W A l v β) (hd : 1 / 2 < l 0) (h1 : 0 < l 1) :
    ∑ i ∈ Finset.range 7, (l i + v i) ≤ 7 * W := by
  have h3 := h.lt_r
  have y0 := h.v0
  have l6 : l 6 = 0 := le_antisymm
    (not_lt.mp fun q => no_pair h hd q y0 (by norm_num)) (h.l_nonneg 6)
  have v6 := h.v_top 6 (by norm_num)
  have v5 : v 5 = 0 := le_antisymm
    (not_lt.mp fun q => no_pair h hd h1 q (by norm_num)) (h.v_nonneg 5)
  have v3 : v 3 = 0 := le_antisymm
    (not_lt.mp fun q => no_pair h hd (q.trans_le (h.v_le_l 3)) q (by norm_num)) (h.v_nonneg 3)
  have v4 : v 4 = 0 := le_antisymm
    (by rw [← v3]; exact h.v_anti (by norm_num)) (h.v_nonneg 4)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, l6, v6, v5, v4, v3]
  have x1 := h.l_le_one 0
  have yx := h.v_le_l 0
  have ba := h.v_le_l 1
  have dc := h.v_le_l 2
  have db := h.v_anti (show 1 ≤ 2 by norm_num)
  have b0 := h.v_nonneg 1
  have d0 := h.v_nonneg 2
  have a1 := h.l_anti (show 0 ≤ 1 by norm_num)
  have ca := h.l_anti (show 1 ≤ 2 by norm_num)
  have ec := h.l_anti (show 2 ≤ 3 by norm_num)
  have fe := h.l_anti (show 3 ≤ 4 by norm_num)
  have gf := h.l_anti (show 4 ≤ 5 by norm_num)
  have c0 := h.l_nonneg 2
  have e0 := h.l_nonneg 3
  have f0 := h.l_nonneg 4
  have g0 := h.l_nonneg 5
  have hr8 : r < 8 := by
    by_contra q
    have := word_le h hd 0 [1, 1, 1, 1, 1, 1] (by simp) y0 (by simpa using h1) (by simp)
      (by norm_num; linarith)
    norm_num at this
    linarith
  have hB := budget h (by norm_num)
  have hb := bands h (by linarith)
  norm_num at hB
  have Ra := center_cases h hd 6 1 0 (by norm_num) h1 y0 (by norm_num)
  norm_num at Ra
  rcases c0.eq_or_lt with c0 | c0
  · -- only the first layer
    have e0 : l 3 = 0 := by linarith
    have f0 : l 4 = 0 := by linarith
    have g0 : l 5 = 0 := by linarith
    have d0 : v 2 = 0 := by linarith
    rw [← c0, e0, f0, g0, d0]
    rcases b0.eq_or_lt with b0 | b0
    · rw [← b0]
      rcases Ra with R | R | R <;> rcases hB with ⟨hB | hB, -⟩ | ⟨hB, hB'⟩ <;>
        rcases hb with hb | hb | hb | hb | hb <;> linarith
    · by_cases hr : 5 ≤ r
      · have T := h.transfer 1 1 5 le_rfl b0 (by exact_mod_cast hr) (by norm_num)
        have R := center_cases h hd 5 1 1 (by norm_num) h1 b0 (by norm_num)
        norm_num at R
        rcases hB with ⟨hB | hB, -⟩ | ⟨hB, hB'⟩
        · rcases hb with hb | hb | hb | hb | hb <;> linarith
        · rcases hb with hb | hb | hb | hb | hb <;> linarith
        · rcases R with R | R | R <;> linarith
      · have R := center_cases h hd 5 1 1 (by norm_num) h1 b0 (by norm_num)
        norm_num at R
        rcases R with R | R | R <;> rcases hB with ⟨hB | hB, -⟩ | ⟨hB, hB'⟩ <;>
          rcases hb with hb | hb | hb | hb | hb <;> linarith
  have Rc := center_cases h hd 3 2 0 (by norm_num) c0 y0 (by norm_num)
  norm_num at Rc
  rcases e0.eq_or_lt with e0 | e0
  · -- two layers
    have f0 : l 4 = 0 := by linarith
    have g0 : l 5 = 0 := by linarith
    rw [← e0, f0, g0]
    rcases le_total r 4 with r4 | r4
    · have hb : 2 - r / 2 ≤ W ∧ (28 - r) / 69 ≤ W := by
        have := Num.W_three h3.le r4 h.env; exact ⟨this.1, this.2.1⟩
      rcases b0.eq_or_lt with b0 | b0
      · have d0 : v 2 = 0 := by linarith
        rw [← b0, d0]
        rcases Ra with R | R | R <;> rcases Rc with R' | R' | R' <;>
          rcases hB with ⟨hB | hB, -⟩ | ⟨hB, hB'⟩ <;> linarith
      have Rb := center_cases h hd 5 1 1 (by norm_num) h1 b0 (by norm_num)
      norm_num at Rb
      rcases d0.eq_or_lt with d0 | d0
      · rw [← d0]
        have R := word_ge h hd 1 [1, 2, 2] (by simp) b0 (by simp [h1, c0]) (by simp)
          (by norm_num; linarith)
        norm_num at R
        rcases Rb with Rb | Rb | Rb <;>
          rcases hB with ⟨hB | hB, -⟩ | ⟨hB, hB'⟩ <;> linarith
      · have R := word_le h hd 2 [2, 2] (by simp) d0 (by simp [c0]) (by simp)
          (by norm_num; linarith)
        norm_num at R
        rcases Rb with Rb | Rb | Rb <;>
          rcases hB with ⟨hB | hB, -⟩ | ⟨hB, hB'⟩ <;> linarith
    · have d0 : v 2 = 0 := by
        refine le_antisymm (not_lt.mp fun d0 => ?_) d0
        have R := word_le h hd 2 [2, 2] (by simp) d0 (by simp [c0]) (by simp)
          (by norm_num; linarith)
        norm_num at R
        linarith
      rw [d0]
      have R := word_le h hd 0 [2, 2, 2] (by simp) y0 (by simp [c0]) (by simp)
          (by norm_num; linarith)
      norm_num at R
      -- `s + 3ℓ₂ ≤ (6 - r)/2`, hence `r < 5` and `7W ≥ 2`
      have hW : 2 ≤ 7 * W := by
        rcases hb with hb | hb | hb | hb | hb <;> linarith
      rcases b0.eq_or_lt with b0 | b0
      · rw [← b0]; linarith
      · have R' := word_le h hd 1 [1, 2, 2] (by simp) b0 (by simp [h1, c0]) (by simp)
          (by norm_num; linarith)
        norm_num at R'
        linarith
  -- at least three layers
  have R3 := word_le h hd 0 [3, 3] (by simp) y0 (by simpa using e0) (by simp)
    (by norm_num; linarith)
  norm_num at R3
  have hW : 28 / 79 ≤ W := (Num.W_three h3.le (by linarith) h.env).2.2
  rcases d0.eq_or_lt with d0 | d0
  · -- `Θ ≤ (s + 2ℓ₃) + ℓ₂ + (ℓ₁ + v₁ + ℓ₅) < 7/3`
    have hc : l 2 ≤ 1 / 3 := by rcases Rc with Rc | Rc | Rc <;> linarith
    have hab : l 1 + v 1 + l 5 ≤ 1 := by
      rcases g0.eq_or_lt with g0 | g0
      · rw [← g0]
        rcases b0.eq_or_lt with b0 | b0
        · rw [← b0]
          rcases Ra with Ra | Ra | Ra <;> linarith
        · have Rb := center_cases h hd 5 1 1 (by norm_num) h1 b0 (by norm_num)
          norm_num at Rb
          rcases Rb with Rb | Rb | Rb <;> linarith
      · have b0 : v 1 = 0 := le_antisymm
          (not_lt.mp fun q => no_pair h hd g0 q (by norm_num)) b0
        have R5 := word_le h hd 0 [1, 5] (by simp) y0 (by simp [h1, g0]) (by simp)
          (by norm_num; linarith)
        norm_num at R5
        rw [b0]
        linarith
    rw [← d0]
    linarith
  · have f0 : l 4 = 0 := le_antisymm
      (not_lt.mp fun q => no_pair h hd q d0 (by norm_num)) f0
    have g0 : l 5 = 0 := by linarith
    rw [f0, g0]
    have Rd := center_cases h hd 4 1 2 (by norm_num) h1 d0 (by norm_num)
    norm_num at Rd
    have R := word_le h hd 1 [2, 3] (by simp) (d0.trans_le db) (by simp [c0, e0]) (by simp)
      (by norm_num; linarith)
    norm_num at R
    rcases Rd with Rd | Rd | Rd <;> linarith

end SmallDense

/-- §12, dense case, kernels of order 5 and 7. -/
theorem lowCount_five_seven_dense : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    LowRows p r W A l v β → (p = 5 ∨ p = 7) → 1 / 2 < l 0 → 0 < l 1 →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  rintro p r W A l v β h (rfl | rfl) hd h1
  · exact_mod_cast SmallDense.dense_five h hd h1
  · exact_mod_cast SmallDense.dense_seven h hd h1

end Erdos361.Paper
end
