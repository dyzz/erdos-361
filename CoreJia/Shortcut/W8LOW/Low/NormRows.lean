module
public import Shortcut.W8LOW.Low.Norm
public import Shortcut.W8LOW.P8.Defs

@[expose] public section


/-!
# Normalisation inputs of `prop:cj-unirec` (part 2: the 11 parameter rows)

For each row `(Q_0, H, B, L)` of the table of `prop:cj-unirec` we record its range (as `d`-interval `[dlo, dhi]`,
i.e. `h = 1/d ∈ [1/dhi, 1/dlo]`) and the condition on `ℓ` the budget uses, and prove that an unpaid model in that
range satisfies the hypothesis of `Low.normalise`: either `H ≤ h` and `B d < score`, or `h < H`,
`B = 1 - H/(⌊H⌋+1)` and `d - 1/(⌊H⌋+1) < score`.

The budget lower bounds are those of the paper: eq:cj-unirec-S (rows 1, 2), `P_7(d)/d ≥ (2-h/6)/7` (rows 3–5),
eq:cj-Slow and `P_ℓ(d)/d ≥ (3-3h/(ℓ-1))/ℓ` (rows 6–8), eq:cj-Slow (rows 9–11).
-/

set_option autoImplicit false

noncomputable section

open Set Finset

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

/-- rows of `prop:cj-unirec` with their `d`-range `(dlo, dhi)` and `ℓ`-range `(ℓlo, ℓhi)` (`ℓhi = 0`: none) -/
def rowsR : List ((ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)) :=
  [((22, 252/73, 27/146, 11), (2/7, 73/252), (8, 0)),
   ((22, 7/2, 14/79, 11), (1/4, 2/7), (8, 0)),
   ((14, 252/73, 4/21, 7), (1/4, 73/252), (7, 7)),
   ((14, 4, 5/28, 7), (2/9, 1/4), (7, 7)),
   ((14, 9/2, 1/6, 7), (1/5, 2/9), (7, 7)),
   ((24, 17/4, 3/20, 11), (1/5, 1/4), (11, 11)),
   ((24, 175/41, 6/41, 13), (1/5, 1/4), (13, 13)),
   ((24, 30/7, 1/7, 17), (1/5, 1/4), (17, 0)),
   ((24, 42/8, 1/8, 11), (1/6, 1/5), (8, 0)),
   ((25, 56/9, 1/9, 11), (1/7, 1/6), (8, 0)),
   ((25, 72/10, 1/10, 11), (1/8, 1/7), (8, 0))]

theorem rowsR_mem {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR) : x.1 ∈ rows := by
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rows]

/-- the hypothesis `hF` of `normalise` -/
def NormHyp (d F H B : ℝ) : Prop :=
  (H ≤ 1 / d ∧ B * d < F) ∨ (1 / d < H ∧ B = 1 - H / ((⌊H⌋₊ : ℝ) + 1) ∧ d - 1 / ((⌊H⌋₊ : ℝ) + 1) < F)

theorem le_inv_of {d H : ℝ} (hd : 0 < d) (h : d * H ≤ 1) : H ≤ 1 / d := by
  rw [le_div_iff₀ hd]; linarith

theorem inv_lt_of {d H : ℝ} (hd : 0 < d) (h : 1 < d * H) : 1 / d < H := by
  rw [div_lt_iff₀ hd]; linarith

theorem floor_eq' {x : ℝ} {n : ℕ} (h1 : (n : ℝ) ≤ x) (h2 : x < n + 1) : ⌊x⌋₊ = n :=
  (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h1)).mpr ⟨h1, h2⟩

variable {q ℓ : ℕ} [NeZero q]

theorem stair_three (ℓ : ℕ) (hℓ : 4 ≤ ℓ) (d : ℝ) :
    (3 * d - 3 / ((ℓ : ℝ) - 1)) / ℓ ≤ stair ℓ d := by
  have h := stair_ge ℓ 3 (by omega) (by omega) d
  have hc : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hc] at h
  convert h using 2
  push_cast; ring

theorem stair_two (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (d : ℝ) :
    (2 * d - 1 / ((ℓ : ℝ) - 1)) / ℓ ≤ stair ℓ d := by
  have h := stair_ge ℓ 2 (by omega) (by omega) d
  have hc : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hc] at h
  convert h using 2
  push_cast; ring

/-- **budget rows of `prop:cj-unirec`**: an unpaid model in the range of a row satisfies `NormHyp` -/
theorem row_norm (X : Model q ℓ) {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hd1 : (x.2.1.1 : ℝ) ≤ X.d) (hd2 : X.d ≤ (x.2.1.2 : ℝ)) (hl1 : x.2.2.1 ≤ ℓ)
    (hl2 : x.2.2.2 = 0 ∨ ℓ ≤ x.2.2.2) (hu : X.bound < X.score X.d) :
    NormHyp X.d (X.score X.d) (x.1.2.1 : ℝ) (x.1.2.2.1 : ℝ) := by
  have hd := X.positive
  have hE := env_le_bound X
  have hS := stair_le_bound X
  set d := X.d
  set F := X.score X.d
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold NormHyp
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hd1 hd2 hl1 hl2 ⊢ <;> push_cast at hd1 hd2 ⊢
  · -- row 1: `ℓ > 7`, `h ∈ [252/73, 7/2]`
    have h7 := env_ge_U7 (d := d) (by linarith)
    rw [min_eq_right (by linarith)] at h7
    left
    exact ⟨le_inv_of hd (by linarith), by linarith⟩
  · -- row 2: `h ∈ [7/2, 4]`
    have h7 := env_ge_U7 (d := d) (by linarith)
    rw [min_eq_left hd2] at h7
    have hb := env_ge_band 3 (d := d) (by norm_num; linarith)
    norm_num at hb
    left
    refine ⟨le_inv_of hd (by linarith), ?_⟩
    rcases le_total d (79 / 280) with h | h <;> linarith
  · -- row 3: `ℓ = 7`, `h ∈ [252/73, 4]`
    have hℓ : ℓ = 7 := by omega
    subst hℓ
    have hs := stair_two 7 (by norm_num) d
    norm_num at hs
    left
    exact ⟨le_inv_of hd (by linarith), by linarith⟩
  · have hℓ : ℓ = 7 := by omega
    subst hℓ
    have hs := stair_two 7 (by norm_num) d
    norm_num at hs
    left
    exact ⟨le_inv_of hd (by linarith), by linarith⟩
  · have hℓ : ℓ = 7 := by omega
    subst hℓ
    have hs := stair_two 7 (by norm_num) d
    norm_num at hs
    left
    exact ⟨le_inv_of hd (by linarith), by linarith⟩
  · -- row 6: `ℓ = 11`, `h ∈ [4,5]`, `H = 17/4`
    have hℓ : ℓ = 11 := by omega
    subst hℓ
    have hs := stair_three 11 (by norm_num) d
    have hb := env_ge_band 4 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 4) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hs hb hg
    have hfl : ⌊(17 / 4 : ℝ)⌋₊ = 4 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (17 / 4)) 1 with h | h
    · left
      refine ⟨le_inv_of hd h, ?_⟩
      rcases le_total d (2 / 9) with h' | h' <;> linarith
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · -- row 7: `ℓ = 13`, `H = 175/41`
    have hℓ : ℓ = 13 := by omega
    subst hℓ
    have hs := stair_three 13 (by norm_num) d
    have hb := env_ge_band 4 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 4) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hs hb hg
    have hfl : ⌊(175 / 41 : ℝ)⌋₊ = 4 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (175 / 41)) 1 with h | h
    · left
      refine ⟨le_inv_of hd h, ?_⟩
      rcases le_total d (41 / 180) with h' | h' <;> linarith
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · -- row 8: `ℓ ≥ 17`, `H = 30/7`
    have hb := env_ge_band 4 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 4) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(30 / 7 : ℝ)⌋₊ = 4 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (30 / 7)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · -- rows 9–11: `r ≤ h ≤ r+1`, `H = (r+1)(r+2)/(r+3)`, `B = 1/(r+3)`
    have hb := env_ge_band 5 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 5) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(42 / 8 : ℝ)⌋₊ = 5 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (42 / 8)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · have hb := env_ge_band 6 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 6) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(56 / 9 : ℝ)⌋₊ = 6 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (56 / 9)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · have hb := env_ge_band 7 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 7) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(72 / 10 : ℝ)⌋₊ = 7 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (72 / 10)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩

/-- `⌊H⌋ ≤ h` on the range of each row -/
theorem row_floor (X : Model q ℓ) {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hd2 : X.d ≤ (x.2.1.2 : ℝ)) : (⌊((x.1.2.1 : ℚ) : ℝ)⌋₊ : ℝ) ≤ 1 / X.d := by
  have hd := X.positive
  set d := X.d
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hd2 ⊢ <;> push_cast at hd2 ⊢
  · rw [floor_eq' (n := 3) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 3) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 3) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 5) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 6) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 7) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.row_norm
#print axioms Shortcut.W8LOW.Low.row_floor
