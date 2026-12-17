module
public import Leanify.Extension.Rows

/-! A rectangle of supports uses the lower endpoints for guarded rows
and the upper endpoints for zero tails. All coefficients are checked by Lean. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
namespace Leanify.Extension

private theorem cellRectB7_0 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 7 d L V I R) (h : 5 ≤ I ∧ 2 ≤ R ∧ I ≤ 6 ∧ R ≤ 5) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 6 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 5 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.half 2 2 (by omega) (by decide)
  have t4 := hr.Lmon 4
  have t5 := hr.Lmon 5
  have t6 := hr.half 2 6 (by omega) (by decide)
  have t7 := hr.contain 0
  have t8 := hr.word2 0 3 3 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.pair 1 5 (by omega) (by omega) (by decide)
  have t10 := hr.Vmon 2
  have t11 := hr.pair 2 4 (by omega) (by omega) (by decide)
  have t12 := hr.Vmon 3
  have t13 := hr.contain 4
  have t14 := hr.contain 5
  have zL := hlz 7 (by decide)
  have zV := hvz 6 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, zL, zV]

private theorem cellRectB7_1 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 7 d L V I R) (h : 4 ≤ I ∧ 2 ≤ R ∧ I ≤ 4 ∧ R ≤ 4) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 4 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 4 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.Lmon 0
  have t2 := hr.cut 2 3 2 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.cut 2 3 3 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.contain 0
  have t5 := hr.word2 1 1 4 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.word2 1 2 3 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.Vmon 2
  have t8 := hr.pair 2 4 (by omega) (by omega) (by decide)
  have t9 := hr.contain 3
  have t10 := hr.contain 4
  have zL := hlz 5 (by decide)
  have zV := hvz 5 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, zL, zV]

private theorem cellRectB7_2 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 7 d L V I R) (h : 5 ≤ I ∧ 0 ≤ R ∧ I ≤ 6 ∧ R ≤ 1) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 6 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 1 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.half 0 3 (by omega) (by decide)
  have t4 := hr.half 0 5 (by omega) (by decide)
  have t5 := hr.half 0 6 (by omega) (by decide)
  have t6 := hr.Vmon 0
  have t7 := hr.word2 0 1 5 (by omega) (by omega) (by omega) (by decide)
  have t8 := hr.word2 0 2 4 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 0 3 3 (by omega) (by omega) (by omega) (by decide)
  have zL := hlz 7 (by decide)
  have zV := hvz 2 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, zL, zV]

private theorem cellRectB7_3 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 7 d L V I R) (h : 3 ≤ I ∧ 1 ≤ R ∧ I ≤ 3 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 3 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.cut 1 5 1 (by omega) (by decide) (by decide) (by decide)
  have t2 := hr.cut 1 3 2 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.contain 0
  have t4 := hr.word2 0 3 3 (by omega) (by omega) (by omega) (by decide)
  have t5 := hr.Vmon 1
  have t6 := hr.word2 1 2 3 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.contain 2
  have t8 := hr.contain 3
  have zL := hlz 4 (by decide)
  have zV := hvz 4 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, zL, zV]

private theorem cellRectB7_4 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 7 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 4 ∧ R ≤ 1) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 4 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 1 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.cut 0 3 3 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.half 0 4 (by omega) (by decide)
  have t4 := hr.cut 0 3 4 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.safeBM 0 2
  have t6 := hr.safeBM 1 1
  have zL := hlz 5 (by decide)
  have zV := hvz 2 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith only [t0, t1, t2, t3, t4, t5, t6, zL, zV]

private theorem cellRectB7_5 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 7 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 2 ∧ R ≤ 2) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 2 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 2 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.cut 0 3 2 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.safeBM 0 1
  have t4 := hr.safeBM 0 2
  have t5 := hr.contain 1
  have t6 := hr.safeBM 1 1
  have t7 := hr.safeBM 2 1
  have zL := hlz 3 (by decide)
  have zV := hvz 3 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, zL, zV]

theorem extArithB_7 : ExtArithB 7 := by
  intro d L V I R hr
  have hi : I ≤ 6 := hr.hI
  have hri : R ≤ I := hr.hRI
  have hmr : R < 6 := hr.hRm
  by_cases h2 : I ≤ 4
  · by_cases h4 : I ≤ 2
    · exact cellRectB7_5 hr (by omega)
    · by_cases h6 : I ≤ 3
      · by_cases h8 : R ≤ 1
        · exact cellRectB7_4 hr (by omega)
        · exact cellRectB7_3 hr (by omega)
      · by_cases h8 : R ≤ 1
        · exact cellRectB7_4 hr (by omega)
        · exact cellRectB7_1 hr (by omega)
  · by_cases h4 : R ≤ 1
    · exact cellRectB7_2 hr (by omega)
    · exact cellRectB7_0 hr (by omega)
end Leanify.Extension
