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

private theorem cellRectA17_0 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 15 ≤ I ∧ 5 ≤ R ∧ I ≤ 16 ∧ R ≤ 15) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 16 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 15 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.Lmon 4
  have t7 := hr.cut 5 3 5 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.half 5 7 (by omega) (by decide)
  have t9 := hr.half 5 8 (by omega) (by decide)
  have t10 := hr.half 5 9 (by omega) (by decide)
  have t11 := hr.Lmon 11
  have t12 := hr.Lmon 12
  have t13 := hr.Lmon 13
  have t14 := hr.Lmon 14
  have t15 := hr.Lmon 15
  have t16 := hr.word2 0 6 10 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.pair 1 15 (by omega) (by omega) (by decide)
  have t18 := hr.pair 2 14 (by omega) (by omega) (by decide)
  have t19 := hr.pair 3 13 (by omega) (by omega) (by decide)
  have t20 := hr.pair 4 12 (by omega) (by omega) (by decide)
  have t21 := hr.Vmon 5
  have t22 := hr.pair 5 11 (by omega) (by omega) (by decide)
  have t23 := hr.Vmon 6
  have t24 := hr.Vmon 7
  have t25 := hr.Vmon 8
  have t26 := hr.Vmon 9
  have t27 := hr.Vmon 10
  have t28 := hr.contain 11
  have t29 := hr.Vmon 11
  have t30 := hr.Vmon 12
  have t31 := hr.contain 14
  have t32 := hr.contain 15
  have zL := hlz 17 (by decide)
  have zV := hvz 16 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, zL, zV]

private theorem cellRectA17_1 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 12 ≤ I ∧ 5 ≤ R ∧ I ≤ 14 ∧ R ≤ 14) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 14 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 14 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.half 5 6 (by omega) (by decide)
  have t5 := hr.Lmon 11
  have t6 := hr.Lmon 12
  have t7 := hr.Lmon 13
  have t8 := hr.word2 0 7 9 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 0 8 8 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 1 3 12 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 1 5 10 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 1 7 8 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 2 4 10 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 2 5 9 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 3 3 10 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 3 4 9 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 3 5 8 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.pair 4 12 (by omega) (by omega) (by decide)
  have t19 := hr.Vmon 5
  have t20 := hr.pair 5 11 (by omega) (by omega) (by decide)
  have t21 := hr.Vmon 6
  have t22 := hr.Vmon 7
  have t23 := hr.Vmon 8
  have t24 := hr.Vmon 9
  have t25 := hr.contain 10
  have t26 := hr.safeBM 10 5
  have t27 := hr.contain 11
  have t28 := hr.Vmon 11
  have t29 := hr.Vmon 12
  have t30 := hr.Vmon 13
  have t31 := hr.safeBM 14 1
  have zL := hlz 15 (by decide)
  have zV := hvz 15 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, zL, zV]

private theorem cellRectA17_2 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 11 ≤ I ∧ 5 ≤ R ∧ I ≤ 11 ∧ R ≤ 11) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 11 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 11 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.contain 0
  have t4 := hr.word2 0 7 9 (by omega) (by omega) (by omega) (by decide)
  have t5 := hr.word2 1 6 9 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.word2 1 7 8 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.contain 2
  have t8 := hr.word2 2 4 10 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 2 6 8 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 2 7 7 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 3 3 10 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 3 5 8 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 4 2 10 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 4 3 9 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.Vmon 5
  have t16 := hr.pair 5 11 (by omega) (by omega) (by decide)
  have t17 := hr.contain 7
  have t18 := hr.safeBM 7 5
  have t19 := hr.contain 8
  have t20 := hr.safeBM 8 4
  have t21 := hr.contain 9
  have t22 := hr.contain 10
  have t23 := hr.safeBM 10 2
  have t24 := hr.contain 11
  have zL := hlz 12 (by decide)
  have zV := hvz 12 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, zL, zV]

private theorem cellRectA17_3 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 11 ≤ I ∧ 4 ≤ R ∧ I ≤ 16 ∧ R ≤ 4) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 16 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 4 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.half 4 6 (by omega) (by decide)
  have t4 := hr.half 4 7 (by omega) (by decide)
  have t5 := hr.half 4 8 (by omega) (by decide)
  have t6 := hr.Lmon 11
  have t7 := hr.Lmon 12
  have t8 := hr.half 4 13 (by omega) (by decide)
  have t9 := hr.half 4 14 (by omega) (by decide)
  have t10 := hr.half 4 15 (by omega) (by decide)
  have t11 := hr.half 4 16 (by omega) (by decide)
  have t12 := hr.word2 0 5 11 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 0 7 9 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 0 8 8 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 1 4 11 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 2 3 11 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 2 5 9 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 3 2 11 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 3 3 10 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 4 1 11 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 4 2 10 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 4 3 9 (by omega) (by omega) (by omega) (by decide)
  have zL := hlz 17 (by decide)
  have zV := hvz 5 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, zL, zV]

private theorem cellRectA17_4 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 10 ≤ I ∧ 3 ≤ R ∧ I ≤ 10 ∧ R ≤ 10) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 10 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 10 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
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

private theorem cellRectA17_5 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 12 ≤ I ∧ 0 ≤ R ∧ I ≤ 16 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 16 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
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

private theorem cellRectA17_6 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 9 ≤ I ∧ 1 ≤ R ∧ I ≤ 9 ∧ R ≤ 9) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 9 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 9 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.Lmon 2
  have t4 := hr.word2 0 7 9 (by omega) (by omega) (by omega) (by decide)
  have t5 := hr.word2 0 8 8 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.Vmon 1
  have t7 := hr.word2 1 6 9 (by omega) (by omega) (by omega) (by decide)
  have t8 := hr.word2 1 7 8 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.wordk 1 4 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.safeBM 2 8
  have t11 := hr.contain 3
  have t12 := hr.safeBM 3 7
  have t13 := hr.contain 4
  have t14 := hr.safeBM 5 5
  have t15 := hr.contain 6
  have t16 := hr.safeBM 6 4
  have t17 := hr.safeBM 7 3
  have t18 := hr.safeBM 8 2
  have t19 := hr.contain 9
  have zL := hlz 10 (by decide)
  have zV := hvz 10 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, zL, zV]

private theorem cellRectA17_7 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 8 ≤ I ∧ 0 ≤ R ∧ I ≤ 8 ∧ R ≤ 8) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 8 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 8 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.Lmon 0
  have t1 := hr.cut 0 4 5 (by omega) (by decide) (by decide) (by decide)
  have t2 := hr.cut 0 3 6 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.Vmon 0
  have t4 := hr.word2 0 8 8 (by omega) (by omega) (by omega) (by decide)
  have t5 := hr.wordk 0 3 6 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.wordk 0 4 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.wordk 0 6 3 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.safeBM 1 8
  have t9 := hr.safeBM 2 7
  have t10 := hr.contain 3
  have t11 := hr.contain 4
  have t12 := hr.safeBM 4 5
  have t13 := hr.safeBM 5 4
  have t14 := hr.contain 6
  have t15 := hr.safeBM 7 2
  have t16 := hr.contain 8
  have t17 := hr.safeBM 8 1
  have zL := hlz 9 (by decide)
  have zV := hvz 9 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, zL, zV]

private theorem cellRectA17_8 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 11 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 11 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.boxL 0
  have t1 := hr.cut 0 5 5 (by omega) (by decide) (by decide) (by decide)
  have t2 := hr.bm 5 7
  have t3 := hr.cut 0 5 6 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.cut 0 3 7 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.cut 0 3 8 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.cut 0 3 9 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.cut 0 4 9 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.cut 0 5 10 (by omega) (by decide) (by decide) (by decide)
  have t9 := hr.cut 0 5 11 (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.safeBM 0 4
  have t11 := hr.safeBM 1 3
  have t12 := hr.safeBM 2 2
  have t13 := hr.safeBM 3 1
  have zL := hlz 12 (by decide)
  have zV := hvz 4 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, zL, zV]

private theorem cellRectA17_9 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 17 d L V I R) (h : 4 ≤ I ∧ 0 ≤ R ∧ I ≤ 7 ∧ R ≤ 7) :
    ∑ a ∈ Finset.range 17, (L a + V a) ≤ 17 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 7 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 7 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.cut 0 4 5 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.cut 0 5 5 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.cut 0 3 6 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.safeBM 0 7
  have t6 := hr.wordk 0 4 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.wordk 0 6 3 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.safeBM 1 7
  have t9 := hr.safeBM 2 6
  have t10 := hr.contain 3
  have t11 := hr.contain 4
  have t12 := hr.contain 5
  have t13 := hr.contain 6
  have t14 := hr.safeBM 6 2
  have t15 := hr.contain 7
  have t16 := hr.safeBM 7 1
  have zL := hlz 8 (by decide)
  have zV := hvz 8 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, zL, zV]

theorem extArithA_17 : ExtArithA 17 := by
  intro d L V I R hr
  have hi : I ≤ 16 := hr.hI
  have hri : R ≤ I := hr.hRI
  have hmr : R < 16 := hr.hRm
  by_cases h2 : I ≤ 11
  · by_cases h4 : I ≤ 7
    · by_cases h6 : I ≤ 3
      · exact cellRectA17_8 hr (by omega)
      · exact cellRectA17_9 hr (by omega)
    · by_cases h6 : I ≤ 9
      · by_cases h8 : I ≤ 8
        · exact cellRectA17_7 hr (by omega)
        · by_cases h10 : R ≤ 4
          · by_cases h12 : R ≤ 0
            · exact cellRectA17_8 hr (by omega)
            · exact cellRectA17_6 hr (by omega)
          · exact cellRectA17_6 hr (by omega)
      · by_cases h8 : I ≤ 10
        · by_cases h10 : R ≤ 4
          · by_cases h12 : R ≤ 1
            · exact cellRectA17_8 hr (by omega)
            · by_cases h14 : R ≤ 2
              · exact cellRectA17_8 hr (by omega)
              · exact cellRectA17_4 hr (by omega)
          · exact cellRectA17_4 hr (by omega)
        · by_cases h10 : R ≤ 4
          · by_cases h12 : R ≤ 3
            · exact cellRectA17_8 hr (by omega)
            · exact cellRectA17_3 hr (by omega)
          · exact cellRectA17_2 hr (by omega)
  · by_cases h4 : R ≤ 4
    · by_cases h6 : R ≤ 3
      · exact cellRectA17_5 hr (by omega)
      · exact cellRectA17_3 hr (by omega)
    · by_cases h6 : I ≤ 14
      · exact cellRectA17_1 hr (by omega)
      · exact cellRectA17_0 hr (by omega)
end Leanify.Extension
