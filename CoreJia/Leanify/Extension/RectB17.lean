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

private theorem cellRectB17_0 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 17 d L V I R) (h : 14 ≤ I ∧ 5 ≤ R ∧ I ≤ 16 ∧ R ≤ 15) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 16 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 15 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.cut 5 3 4 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.half 5 6 (by omega) (by decide)
  have t8 := hr.half 5 8 (by omega) (by decide)
  have t9 := hr.Lmon 11
  have t10 := hr.Lmon 12
  have t11 := hr.Lmon 13
  have t12 := hr.Lmon 14
  have t13 := hr.Lmon 15
  have t14 := hr.word2 0 7 9 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 1 5 10 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.pair 2 14 (by omega) (by omega) (by decide)
  have t17 := hr.pair 3 13 (by omega) (by omega) (by decide)
  have t18 := hr.pair 4 12 (by omega) (by omega) (by decide)
  have t19 := hr.Vmon 5
  have t20 := hr.pair 5 11 (by omega) (by omega) (by decide)
  have t21 := hr.Vmon 6
  have t22 := hr.Vmon 7
  have t23 := hr.Vmon 8
  have t24 := hr.Vmon 9
  have t25 := hr.Vmon 10
  have t26 := hr.contain 12
  have t27 := hr.Vmon 12
  have t28 := hr.Vmon 13
  have t29 := hr.Vmon 14
  have zL := hlz 17 (by decide)
  have zV := hvz 16 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, zL, zV]

private theorem cellRectB17_1 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 17 d L V I R) (h : 11 ≤ I ∧ 5 ≤ R ∧ I ≤ 13 ∧ R ≤ 13) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 13 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 13 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 11
  have t5 := hr.Lmon 12
  have t6 := hr.half 5 13 (by omega) (by decide)
  have t7 := hr.contain 0
  have t8 := hr.word2 0 6 10 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 0 7 9 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 0 8 8 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 1 5 10 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 1 6 9 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 2 3 11 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 2 5 9 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 2 7 7 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 3 3 10 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 3 4 9 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 4 4 8 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 4 6 6 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.Vmon 5
  have t21 := hr.pair 5 11 (by omega) (by omega) (by decide)
  have t22 := hr.Vmon 6
  have t23 := hr.Vmon 7
  have t24 := hr.Vmon 8
  have t25 := hr.Vmon 9
  have t26 := hr.contain 10
  have t27 := hr.contain 11
  have t28 := hr.contain 12
  have t29 := hr.Vmon 12
  have zL := hlz 14 (by decide)
  have zV := hvz 14 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, zL, zV]

private theorem cellRectB17_2 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 17 d L V I R) (h : 10 ≤ I ∧ 4 ≤ R ∧ I ≤ 16 ∧ R ≤ 4) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 16 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 4 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.half 4 6 (by omega) (by decide)
  have t5 := hr.half 4 7 (by omega) (by decide)
  have t6 := hr.Lmon 10
  have t7 := hr.Lmon 11
  have t8 := hr.Lmon 12
  have t9 := hr.half 4 13 (by omega) (by decide)
  have t10 := hr.half 4 14 (by omega) (by decide)
  have t11 := hr.half 4 15 (by omega) (by decide)
  have t12 := hr.half 4 16 (by omega) (by decide)
  have t13 := hr.word2 0 7 9 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 0 8 8 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 1 5 10 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 1 7 8 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 2 4 10 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 2 5 9 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 2 7 7 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 3 3 10 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 3 4 9 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 4 2 10 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 4 3 9 (by omega) (by omega) (by omega) (by decide)
  have zL := hlz 17 (by decide)
  have zV := hvz 5 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, zL, zV]

private theorem cellRectB17_3 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 17 d L V I R) (h : 10 ≤ I ∧ 3 ≤ R ∧ I ≤ 10 ∧ R ≤ 10) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 10 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 10 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.word2 0 7 9 (by omega) (by omega) (by omega) (by decide)
  have t5 := hr.word2 0 8 8 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.word2 1 5 10 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.word2 1 7 8 (by omega) (by omega) (by omega) (by decide)
  have t8 := hr.word2 2 4 10 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 2 6 8 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.Vmon 3
  have t11 := hr.word2 3 3 10 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 3 4 9 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 3 5 8 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 3 6 7 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.Vmon 4
  have t16 := hr.contain 5
  have t17 := hr.contain 6
  have t18 := hr.safeBM 6 5
  have t19 := hr.contain 7
  have t20 := hr.contain 8
  have t21 := hr.contain 9
  have t22 := hr.safeBM 9 2
  have t23 := hr.contain 10
  have zL := hlz 11 (by decide)
  have zV := hvz 11 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, zL, zV]

private theorem cellRectB17_4 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 17 d L V I R) (h : 12 ≤ I ∧ 0 ≤ R ∧ I ≤ 16 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 16 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.Lmon 2
  have t4 := hr.cut 0 3 7 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.half 0 8 (by omega) (by decide)
  have t6 := hr.half 0 9 (by omega) (by decide)
  have t7 := hr.half 0 13 (by omega) (by decide)
  have t8 := hr.half 0 14 (by omega) (by decide)
  have t9 := hr.half 0 15 (by omega) (by decide)
  have t10 := hr.half 0 16 (by omega) (by decide)
  have t11 := hr.Vmon 0
  have t12 := hr.word2 0 4 12 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 0 5 11 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 0 6 10 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 0 7 9 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.Vmon 1
  have t17 := hr.safeBM 1 3
  have t18 := hr.Vmon 2
  have zL := hlz 17 (by decide)
  have zV := hvz 4 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, zL, zV]

private theorem cellRectB17_5 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 17 d L V I R) (h : 9 ≤ I ∧ 1 ≤ R ∧ I ≤ 9 ∧ R ≤ 9) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 9 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 9 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.half 1 9 (by omega) (by decide)
  have t4 := hr.contain 0
  have t5 := hr.word2 0 8 8 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.Vmon 1
  have t7 := hr.word2 1 6 9 (by omega) (by omega) (by omega) (by decide)
  have t8 := hr.word2 1 7 8 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.wordk 1 4 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.Vmon 2
  have t11 := hr.safeBM 3 7
  have t12 := hr.contain 4
  have t13 := hr.safeBM 4 6
  have t14 := hr.safeBM 5 5
  have t15 := hr.contain 6
  have t16 := hr.safeBM 7 3
  have t17 := hr.contain 8
  have t18 := hr.contain 9
  have zL := hlz 10 (by decide)
  have zV := hvz 10 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, zL, zV]

private theorem cellRectB17_6 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 17 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 8 ∧ R ≤ 8) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 8 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 8 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.contain 0
  have t3 := hr.safeBM 1 8
  have t4 := hr.safeBM 2 7
  have t5 := hr.safeBM 3 6
  have t6 := hr.safeBM 4 5
  have t7 := hr.safeBM 5 4
  have t8 := hr.safeBM 6 3
  have t9 := hr.safeBM 7 2
  have t10 := hr.safeBM 8 1
  have zL := hlz 9 (by decide)
  have zV := hvz 9 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, zL, zV]

private theorem cellRectB17_7 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 17 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 11 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 11 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.cut 0 5 5 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.cut 0 3 6 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.cut 0 3 7 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.cut 0 3 8 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.cut 0 3 9 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.cut 0 3 10 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.L_nonneg 11
  have t9 := hr.cut 0 3 11 (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.safeBM 0 4
  have t11 := hr.safeBM 1 3
  have t12 := hr.safeBM 2 2
  have t13 := hr.safeBM 3 1
  have zL := hlz 12 (by decide)
  have zV := hvz 4 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, zL, zV]

theorem extArithB_17 : ExtArithB 17 := by
  intro d L V I R hr
  have hi : I ≤ 16 := hr.hI
  have hri : R ≤ I := hr.hRI
  have hmr : R < 16 := hr.hRm
  by_cases h2 : I ≤ 9
  · by_cases h4 : I ≤ 8
    · exact cellRectB17_6 hr (by omega)
    · by_cases h6 : R ≤ 4
      · by_cases h8 : R ≤ 0
        · exact cellRectB17_7 hr (by omega)
        · exact cellRectB17_5 hr (by omega)
      · exact cellRectB17_5 hr (by omega)
  · by_cases h4 : R ≤ 4
    · by_cases h6 : I ≤ 11
      · by_cases h8 : R ≤ 1
        · exact cellRectB17_7 hr (by omega)
        · by_cases h10 : R ≤ 2
          · exact cellRectB17_7 hr (by omega)
          · by_cases h12 : R ≤ 3
            · exact cellRectB17_7 hr (by omega)
            · exact cellRectB17_2 hr (by omega)
      · by_cases h8 : R ≤ 3
        · exact cellRectB17_4 hr (by omega)
        · exact cellRectB17_2 hr (by omega)
    · by_cases h6 : I ≤ 13
      · by_cases h8 : I ≤ 10
        · exact cellRectB17_3 hr (by omega)
        · exact cellRectB17_1 hr (by omega)
      · exact cellRectB17_0 hr (by omega)
end Leanify.Extension
