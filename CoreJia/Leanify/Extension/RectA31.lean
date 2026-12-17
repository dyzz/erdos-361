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

private theorem cellRectA31_0 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 30 ≤ I ∧ 13 ≤ R ∧ I ≤ 30 ∧ R ≤ 29) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 30 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 29 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.Lmon 4
  have t7 := hr.cut 13 3 6 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.cut 13 3 7 (by omega) (by decide) (by decide) (by decide)
  have t9 := hr.cut 13 3 8 (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.half 13 9 (by omega) (by decide)
  have t11 := hr.half 13 10 (by omega) (by decide)
  have t12 := hr.half 13 11 (by omega) (by decide)
  have t13 := hr.half 13 12 (by omega) (by decide)
  have t14 := hr.half 13 13 (by omega) (by decide)
  have t15 := hr.Lmon 18
  have t16 := hr.Lmon 19
  have t17 := hr.Lmon 20
  have t18 := hr.Lmon 21
  have t19 := hr.Lmon 22
  have t20 := hr.Lmon 23
  have t21 := hr.Lmon 24
  have t22 := hr.Lmon 25
  have t23 := hr.Lmon 26
  have t24 := hr.Lmon 27
  have t25 := hr.L_nonneg 30
  have t26 := hr.pair 0 30 (by omega) (by omega) (by decide)
  have t27 := hr.word2 0 3 27 (by omega) (by omega) (by omega) (by decide)
  have t28 := hr.word2 0 14 16 (by omega) (by omega) (by omega) (by decide)
  have t29 := hr.word2 0 15 15 (by omega) (by omega) (by omega) (by decide)
  have t30 := hr.pair 1 29 (by omega) (by omega) (by decide)
  have t31 := hr.pair 2 28 (by omega) (by omega) (by decide)
  have t32 := hr.Vmon 3
  have t33 := hr.pair 3 27 (by omega) (by omega) (by decide)
  have t34 := hr.pair 5 25 (by omega) (by omega) (by decide)
  have t35 := hr.pair 6 24 (by omega) (by omega) (by decide)
  have t36 := hr.pair 7 23 (by omega) (by omega) (by decide)
  have t37 := hr.pair 8 22 (by omega) (by omega) (by decide)
  have t38 := hr.Vmon 9
  have t39 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t40 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t41 := hr.Vmon 12
  have t42 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t43 := hr.Vmon 13
  have t44 := hr.pair 13 17 (by omega) (by omega) (by decide)
  have t45 := hr.Vmon 14
  have t46 := hr.Vmon 15
  have t47 := hr.Vmon 16
  have t48 := hr.Vmon 17
  have t49 := hr.Vmon 18
  have t50 := hr.Vmon 19
  have t51 := hr.Vmon 20
  have t52 := hr.contain 21
  have t53 := hr.Vmon 21
  have t54 := hr.contain 23
  have t55 := hr.contain 24
  have t56 := hr.contain 25
  have t57 := hr.contain 26
  have t58 := hr.Vmon 26
  have t59 := hr.contain 28
  have t60 := hr.Vmon 28
  have zL := hlz 31 (by decide)
  have zV := hvz 30 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58 t59 t60
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, zL, zV]

private theorem cellRectA31_1 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 29 ≤ I ∧ 14 ≤ R ∧ I ≤ 29 ∧ R ≤ 29) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 29 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 29 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.Lmon 4
  have t7 := hr.cut 14 3 6 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.cut 14 3 7 (by omega) (by decide) (by decide) (by decide)
  have t9 := hr.half 14 8 (by omega) (by decide)
  have t10 := hr.half 14 9 (by omega) (by decide)
  have t11 := hr.half 14 10 (by omega) (by decide)
  have t12 := hr.half 14 11 (by omega) (by decide)
  have t13 := hr.half 14 12 (by omega) (by decide)
  have t14 := hr.half 14 13 (by omega) (by decide)
  have t15 := hr.half 14 14 (by omega) (by decide)
  have t16 := hr.Lmon 16
  have t17 := hr.Lmon 17
  have t18 := hr.Lmon 18
  have t19 := hr.Lmon 19
  have t20 := hr.Lmon 20
  have t21 := hr.Lmon 28
  have t22 := hr.word2 0 2 28 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 0 4 26 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 0 15 15 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.pair 1 29 (by omega) (by omega) (by decide)
  have t26 := hr.pair 2 28 (by omega) (by omega) (by decide)
  have t27 := hr.Vmon 3
  have t28 := hr.pair 3 27 (by omega) (by omega) (by decide)
  have t29 := hr.pair 4 26 (by omega) (by omega) (by decide)
  have t30 := hr.pair 5 25 (by omega) (by omega) (by decide)
  have t31 := hr.pair 6 24 (by omega) (by omega) (by decide)
  have t32 := hr.pair 7 23 (by omega) (by omega) (by decide)
  have t33 := hr.pair 8 22 (by omega) (by omega) (by decide)
  have t34 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t35 := hr.pair 10 20 (by omega) (by omega) (by decide)
  have t36 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t37 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t38 := hr.pair 13 17 (by omega) (by omega) (by decide)
  have t39 := hr.Vmon 14
  have t40 := hr.pair 14 16 (by omega) (by omega) (by decide)
  have t41 := hr.Vmon 15
  have t42 := hr.Vmon 16
  have t43 := hr.Vmon 17
  have t44 := hr.Vmon 18
  have t45 := hr.Vmon 19
  have t46 := hr.Vmon 20
  have t47 := hr.contain 21
  have t48 := hr.Vmon 21
  have t49 := hr.Vmon 22
  have t50 := hr.Vmon 23
  have t51 := hr.Vmon 24
  have t52 := hr.Vmon 25
  have t53 := hr.Vmon 26
  have t54 := hr.contain 27
  have t55 := hr.contain 28
  have t56 := hr.contain 29
  have t57 := hr.safeBM 29 1
  have zL := hlz 30 (by decide)
  have zV := hvz 30 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, zL, zV]

private theorem cellRectA31_2 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 28 ≤ I ∧ 13 ≤ R ∧ I ≤ 28 ∧ R ≤ 28) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 28 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 28 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.Lmon 4
  have t7 := hr.Lmon 5
  have t8 := hr.Lmon 6
  have t9 := hr.Lmon 7
  have t10 := hr.cut 13 3 8 (by omega) (by decide) (by decide) (by decide)
  have t11 := hr.half 13 9 (by omega) (by decide)
  have t12 := hr.half 13 10 (by omega) (by decide)
  have t13 := hr.half 13 11 (by omega) (by decide)
  have t14 := hr.half 13 12 (by omega) (by decide)
  have t15 := hr.half 13 13 (by omega) (by decide)
  have t16 := hr.Lmon 17
  have t17 := hr.Lmon 18
  have t18 := hr.Lmon 19
  have t19 := hr.Lmon 20
  have t20 := hr.Lmon 21
  have t21 := hr.Lmon 22
  have t22 := hr.Lmon 23
  have t23 := hr.Lmon 24
  have t24 := hr.Lmon 25
  have t25 := hr.Lmon 26
  have t26 := hr.word2 0 3 27 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.word2 0 14 16 (by omega) (by omega) (by omega) (by decide)
  have t28 := hr.word2 0 15 15 (by omega) (by omega) (by omega) (by decide)
  have t29 := hr.word2 1 13 16 (by omega) (by omega) (by omega) (by decide)
  have t30 := hr.word2 1 14 15 (by omega) (by omega) (by omega) (by decide)
  have t31 := hr.pair 2 28 (by omega) (by omega) (by decide)
  have t32 := hr.pair 3 27 (by omega) (by omega) (by decide)
  have t33 := hr.pair 4 26 (by omega) (by omega) (by decide)
  have t34 := hr.pair 5 25 (by omega) (by omega) (by decide)
  have t35 := hr.pair 6 24 (by omega) (by omega) (by decide)
  have t36 := hr.pair 7 23 (by omega) (by omega) (by decide)
  have t37 := hr.pair 8 22 (by omega) (by omega) (by decide)
  have t38 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t39 := hr.pair 10 20 (by omega) (by omega) (by decide)
  have t40 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t41 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t42 := hr.Vmon 13
  have t43 := hr.pair 13 17 (by omega) (by omega) (by decide)
  have t44 := hr.Vmon 14
  have t45 := hr.Vmon 15
  have t46 := hr.Vmon 16
  have t47 := hr.Vmon 17
  have t48 := hr.Vmon 18
  have t49 := hr.Vmon 19
  have t50 := hr.contain 20
  have t51 := hr.Vmon 20
  have t52 := hr.Vmon 21
  have t53 := hr.Vmon 22
  have t54 := hr.Vmon 23
  have t55 := hr.Vmon 24
  have t56 := hr.Vmon 25
  have t57 := hr.contain 27
  have t58 := hr.Vmon 27
  have zL := hlz 29 (by decide)
  have zV := hvz 29 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54 t55 t56 t57 t58
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, zL, zV]

private theorem cellRectA31_3 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 27 ≤ I ∧ 13 ≤ R ∧ I ≤ 27 ∧ R ≤ 27) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 27 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 27 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.cut 13 3 6 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.cut 13 3 7 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.cut 13 3 8 (by omega) (by decide) (by decide) (by decide)
  have t9 := hr.half 13 9 (by omega) (by decide)
  have t10 := hr.half 13 10 (by omega) (by decide)
  have t11 := hr.half 13 11 (by omega) (by decide)
  have t12 := hr.half 13 12 (by omega) (by decide)
  have t13 := hr.Lmon 17
  have t14 := hr.Lmon 18
  have t15 := hr.Lmon 19
  have t16 := hr.Lmon 25
  have t17 := hr.word2 0 3 27 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 0 4 26 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 0 5 25 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 0 6 24 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 0 15 15 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 1 13 16 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 1 14 15 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 2 12 16 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 2 13 15 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 2 14 14 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.pair 3 27 (by omega) (by omega) (by decide)
  have t28 := hr.pair 4 26 (by omega) (by omega) (by decide)
  have t29 := hr.pair 5 25 (by omega) (by omega) (by decide)
  have t30 := hr.pair 6 24 (by omega) (by omega) (by decide)
  have t31 := hr.pair 7 23 (by omega) (by omega) (by decide)
  have t32 := hr.pair 8 22 (by omega) (by omega) (by decide)
  have t33 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t34 := hr.pair 10 20 (by omega) (by omega) (by decide)
  have t35 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t36 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t37 := hr.Vmon 13
  have t38 := hr.pair 13 17 (by omega) (by omega) (by decide)
  have t39 := hr.Vmon 14
  have t40 := hr.Vmon 15
  have t41 := hr.Vmon 16
  have t42 := hr.Vmon 17
  have t43 := hr.Vmon 18
  have t44 := hr.contain 19
  have t45 := hr.contain 20
  have t46 := hr.Vmon 20
  have t47 := hr.Vmon 21
  have t48 := hr.Vmon 22
  have t49 := hr.Vmon 23
  have t50 := hr.contain 24
  have t51 := hr.Vmon 24
  have t52 := hr.contain 25
  have t53 := hr.contain 26
  have t54 := hr.contain 27
  have zL := hlz 28 (by decide)
  have zV := hvz 28 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51 t52 t53 t54
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, zL, zV]

private theorem cellRectA31_4 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 26 ≤ I ∧ 12 ≤ R ∧ I ≤ 26 ∧ R ≤ 26) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 26 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 26 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.Lmon 4
  have t7 := hr.Lmon 5
  have t8 := hr.Lmon 6
  have t9 := hr.cut 12 3 7 (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.cut 12 3 8 (by omega) (by decide) (by decide) (by decide)
  have t11 := hr.half 12 9 (by omega) (by decide)
  have t12 := hr.half 12 10 (by omega) (by decide)
  have t13 := hr.half 12 11 (by omega) (by decide)
  have t14 := hr.word2 0 5 25 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 0 6 24 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 0 13 17 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 0 14 16 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 1 12 17 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 1 13 16 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 1 14 15 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 2 11 17 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 2 14 14 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 3 12 15 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 3 13 14 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.pair 4 26 (by omega) (by omega) (by decide)
  have t26 := hr.pair 5 25 (by omega) (by omega) (by decide)
  have t27 := hr.pair 6 24 (by omega) (by omega) (by decide)
  have t28 := hr.pair 7 23 (by omega) (by omega) (by decide)
  have t29 := hr.pair 8 22 (by omega) (by omega) (by decide)
  have t30 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t31 := hr.pair 10 20 (by omega) (by omega) (by decide)
  have t32 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t33 := hr.Vmon 12
  have t34 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t35 := hr.Vmon 13
  have t36 := hr.Vmon 14
  have t37 := hr.Vmon 15
  have t38 := hr.Vmon 16
  have t39 := hr.Vmon 17
  have t40 := hr.contain 18
  have t41 := hr.Vmon 18
  have t42 := hr.Vmon 19
  have t43 := hr.Vmon 20
  have t44 := hr.Vmon 21
  have t45 := hr.Vmon 22
  have t46 := hr.Vmon 23
  have t47 := hr.contain 24
  have t48 := hr.contain 25
  have t49 := hr.Vmon 25
  have zL := hlz 27 (by decide)
  have zV := hvz 27 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, zL, zV]

private theorem cellRectA31_5 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 25 ≤ I ∧ 12 ≤ R ∧ I ≤ 25 ∧ R ≤ 25) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 25 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 25 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.cut 12 3 6 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.cut 12 3 8 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.half 12 9 (by omega) (by decide)
  have t8 := hr.half 12 10 (by omega) (by decide)
  have t9 := hr.Lmon 18
  have t10 := hr.Lmon 19
  have t11 := hr.word2 0 5 25 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 0 6 24 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 0 7 23 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 0 8 22 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 0 13 17 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 1 12 17 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 1 14 15 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 2 4 24 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 2 13 15 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 3 10 17 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 3 11 16 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 3 12 15 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 4 10 16 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 4 11 15 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 4 12 14 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 4 13 13 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.pair 5 25 (by omega) (by omega) (by decide)
  have t28 := hr.pair 6 24 (by omega) (by omega) (by decide)
  have t29 := hr.pair 7 23 (by omega) (by omega) (by decide)
  have t30 := hr.pair 8 22 (by omega) (by omega) (by decide)
  have t31 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t32 := hr.pair 10 20 (by omega) (by omega) (by decide)
  have t33 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t34 := hr.Vmon 12
  have t35 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t36 := hr.word2 12 8 10 (by omega) (by omega) (by omega) (by decide)
  have t37 := hr.Vmon 13
  have t38 := hr.Vmon 14
  have t39 := hr.Vmon 15
  have t40 := hr.Vmon 16
  have t41 := hr.contain 18
  have t42 := hr.contain 19
  have t43 := hr.contain 20
  have t44 := hr.Vmon 20
  have t45 := hr.Vmon 21
  have t46 := hr.contain 22
  have t47 := hr.safeBM 22 4
  have t48 := hr.contain 23
  have t49 := hr.contain 24
  have t50 := hr.contain 25
  have zL := hlz 26 (by decide)
  have zV := hvz 26 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, zL, zV]

private theorem cellRectA31_6 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 24 ≤ I ∧ 12 ≤ R ∧ I ≤ 24 ∧ R ≤ 24) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 24 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 24 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.half 12 9 (by omega) (by decide)
  have t7 := hr.half 12 10 (by omega) (by decide)
  have t8 := hr.Lmon 19
  have t9 := hr.Lmon 20
  have t10 := hr.contain 0
  have t11 := hr.word2 0 6 24 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 0 7 23 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 0 8 22 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 0 14 16 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 1 5 24 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 1 6 23 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 1 7 22 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 1 12 17 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 1 14 15 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 2 11 17 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 2 13 15 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 3 5 22 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 3 11 16 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 3 12 15 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 4 4 22 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 4 5 21 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.word2 4 11 15 (by omega) (by omega) (by omega) (by decide)
  have t28 := hr.word2 4 13 13 (by omega) (by omega) (by omega) (by decide)
  have t29 := hr.word2 5 8 17 (by omega) (by omega) (by omega) (by decide)
  have t30 := hr.word2 5 12 13 (by omega) (by omega) (by omega) (by decide)
  have t31 := hr.pair 6 24 (by omega) (by omega) (by decide)
  have t32 := hr.pair 7 23 (by omega) (by omega) (by decide)
  have t33 := hr.pair 8 22 (by omega) (by omega) (by decide)
  have t34 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t35 := hr.pair 10 20 (by omega) (by omega) (by decide)
  have t36 := hr.Vmon 11
  have t37 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t38 := hr.Vmon 12
  have t39 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t40 := hr.word2 12 5 13 (by omega) (by omega) (by omega) (by decide)
  have t41 := hr.Vmon 13
  have t42 := hr.Vmon 14
  have t43 := hr.Vmon 15
  have t44 := hr.contain 17
  have t45 := hr.contain 18
  have t46 := hr.Vmon 18
  have t47 := hr.contain 20
  have t48 := hr.contain 21
  have t49 := hr.contain 22
  have t50 := hr.contain 23
  have t51 := hr.contain 24
  have zL := hlz 25 (by decide)
  have zV := hvz 25 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47 t48 t49 t50 t51
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, zL, zV]

private theorem cellRectA31_7 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 23 ≤ I ∧ 12 ≤ R ∧ I ≤ 23 ∧ R ≤ 23) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 23 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 23 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.half 12 9 (by omega) (by decide)
  have t7 := hr.half 12 10 (by omega) (by decide)
  have t8 := hr.contain 0
  have t9 := hr.word2 0 7 23 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 0 13 17 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 0 14 16 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 1 6 23 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 1 12 17 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 1 13 16 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 1 14 15 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 2 5 23 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 2 6 22 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 2 11 17 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 3 4 23 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 3 5 22 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 3 6 21 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 4 5 21 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 4 11 15 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 4 12 14 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 5 8 17 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 6 7 17 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.word2 6 12 12 (by omega) (by omega) (by omega) (by decide)
  have t28 := hr.pair 7 23 (by omega) (by omega) (by decide)
  have t29 := hr.pair 8 22 (by omega) (by omega) (by decide)
  have t30 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t31 := hr.pair 10 20 (by omega) (by omega) (by decide)
  have t32 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t33 := hr.Vmon 12
  have t34 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t35 := hr.Vmon 13
  have t36 := hr.Vmon 14
  have t37 := hr.Vmon 15
  have t38 := hr.contain 16
  have t39 := hr.contain 17
  have t40 := hr.contain 18
  have t41 := hr.Vmon 18
  have t42 := hr.Vmon 19
  have t43 := hr.Vmon 20
  have t44 := hr.contain 21
  have t45 := hr.contain 22
  have t46 := hr.contain 23
  have zL := hlz 24 (by decide)
  have zV := hvz 24 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, zL, zV]

private theorem cellRectA31_8 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 21 ≤ I ∧ 12 ≤ R ∧ I ≤ 22 ∧ R ≤ 22) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 22 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 22 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.Lmon 3
  have t6 := hr.Lmon 4
  have t7 := hr.half 12 9 (by omega) (by decide)
  have t8 := hr.Lmon 18
  have t9 := hr.Lmon 19
  have t10 := hr.Lmon 20
  have t11 := hr.Lmon 21
  have t12 := hr.contain 0
  have t13 := hr.contain 1
  have t14 := hr.contain 2
  have t15 := hr.word2 2 7 21 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 3 10 17 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 3 12 15 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 3 13 14 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 4 5 21 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 4 12 14 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 4 13 13 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 5 8 17 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 5 10 15 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 6 7 17 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 6 8 16 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 7 6 17 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.word2 7 11 12 (by omega) (by omega) (by omega) (by decide)
  have t28 := hr.word2 8 5 17 (by omega) (by omega) (by omega) (by decide)
  have t29 := hr.word2 8 6 16 (by omega) (by omega) (by omega) (by decide)
  have t30 := hr.word2 8 7 15 (by omega) (by omega) (by omega) (by decide)
  have t31 := hr.word2 8 10 12 (by omega) (by omega) (by omega) (by decide)
  have t32 := hr.word2 8 11 11 (by omega) (by omega) (by omega) (by decide)
  have t33 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t34 := hr.pair 10 20 (by omega) (by omega) (by decide)
  have t35 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t36 := hr.Vmon 12
  have t37 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t38 := hr.Vmon 13
  have t39 := hr.Vmon 14
  have t40 := hr.Vmon 15
  have t41 := hr.Vmon 16
  have t42 := hr.contain 17
  have t43 := hr.contain 18
  have t44 := hr.Vmon 18
  have t45 := hr.Vmon 19
  have t46 := hr.Vmon 20
  have t47 := hr.contain 22
  have zL := hlz 23 (by decide)
  have zV := hvz 23 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43 t44 t45 t46 t47
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, zL, zV]

private theorem cellRectA31_9 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 25 ≤ I ∧ 5 ≤ R ∧ I ≤ 30 ∧ R ≤ 12) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 30 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 12 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.cut 5 3 10 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.cut 5 3 11 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.half 5 13 (by omega) (by decide)
  have t8 := hr.half 5 14 (by omega) (by decide)
  have t9 := hr.half 5 15 (by omega) (by decide)
  have t10 := hr.half 5 16 (by omega) (by decide)
  have t11 := hr.half 5 17 (by omega) (by decide)
  have t12 := hr.half 5 19 (by omega) (by decide)
  have t13 := hr.Lmon 25
  have t14 := hr.Lmon 26
  have t15 := hr.Lmon 27
  have t16 := hr.Lmon 28
  have t17 := hr.word2 0 6 24 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 0 9 21 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 0 10 20 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 0 12 18 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 1 5 24 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 1 7 22 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 1 11 18 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 2 4 24 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 2 5 23 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 2 8 20 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.word2 3 4 23 (by omega) (by omega) (by omega) (by decide)
  have t28 := hr.word2 3 5 22 (by omega) (by omega) (by omega) (by decide)
  have t29 := hr.word2 4 4 22 (by omega) (by omega) (by omega) (by decide)
  have t30 := hr.word2 4 7 19 (by omega) (by omega) (by omega) (by decide)
  have t31 := hr.Vmon 5
  have t32 := hr.pair 5 25 (by omega) (by omega) (by decide)
  have t33 := hr.word2 5 6 19 (by omega) (by omega) (by omega) (by decide)
  have t34 := hr.word2 5 7 18 (by omega) (by omega) (by omega) (by decide)
  have t35 := hr.word2 5 8 17 (by omega) (by omega) (by omega) (by decide)
  have t36 := hr.word2 5 12 13 (by omega) (by omega) (by omega) (by decide)
  have t37 := hr.Vmon 6
  have t38 := hr.Vmon 7
  have t39 := hr.Vmon 8
  have t40 := hr.Vmon 9
  have t41 := hr.Vmon 10
  have t42 := hr.Vmon 11
  have t43 := hr.safeBM 11 2
  have zL := hlz 31 (by decide)
  have zV := hvz 13 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42 t43
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, zL, zV]

private theorem cellRectA31_10 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 21 ≤ I ∧ 10 ≤ R ∧ I ≤ 29 ∧ R ≤ 13) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 29 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 13 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.bm 2 28
  have t5 := hr.bm 3 27
  have t6 := hr.half 10 10 (by omega) (by decide)
  have t7 := hr.Lmon 20
  have t8 := hr.Lmon 21
  have t9 := hr.Lmon 22
  have t10 := hr.Lmon 23
  have t11 := hr.Lmon 24
  have t12 := hr.Lmon 25
  have t13 := hr.Lmon 26
  have t14 := hr.Lmon 27
  have t15 := hr.Lmon 28
  have t16 := hr.word2 0 9 21 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 0 11 19 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 0 12 18 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 0 13 17 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 0 14 16 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 1 8 21 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 1 10 19 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 1 14 15 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 2 7 21 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 2 9 19 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 2 10 18 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.word2 3 6 21 (by omega) (by omega) (by omega) (by decide)
  have t28 := hr.word2 4 5 21 (by omega) (by omega) (by omega) (by decide)
  have t29 := hr.word2 4 8 18 (by omega) (by omega) (by omega) (by decide)
  have t30 := hr.word2 5 4 21 (by omega) (by omega) (by omega) (by decide)
  have t31 := hr.word2 5 9 16 (by omega) (by omega) (by omega) (by decide)
  have t32 := hr.word2 6 3 21 (by omega) (by omega) (by omega) (by decide)
  have t33 := hr.word2 6 5 19 (by omega) (by omega) (by omega) (by decide)
  have t34 := hr.word2 7 5 18 (by omega) (by omega) (by omega) (by decide)
  have t35 := hr.word2 7 11 12 (by omega) (by omega) (by omega) (by decide)
  have t36 := hr.word2 8 4 18 (by omega) (by omega) (by omega) (by decide)
  have t37 := hr.word2 8 7 15 (by omega) (by omega) (by omega) (by decide)
  have t38 := hr.pair 9 21 (by omega) (by omega) (by decide)
  have t39 := hr.Vmon 10
  have t40 := hr.pair 10 20 (by omega) (by omega) (by decide)
  have t41 := hr.Vmon 11
  have t42 := hr.Vmon 12
  have zL := hlz 30 (by decide)
  have zV := hvz 14 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38 t39 t40 t41 t42
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, zL, zV]

private theorem cellRectA31_11 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 19 ≤ I ∧ 12 ≤ R ∧ I ≤ 20 ∧ R ≤ 20) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 20 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 20 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.half 12 9 (by omega) (by decide)
  have t6 := hr.Lmon 19
  have t7 := hr.contain 0
  have t8 := hr.contain 1
  have t9 := hr.contain 2
  have t10 := hr.word2 2 9 19 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 2 13 15 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 3 11 16 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 3 12 15 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 3 13 14 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 4 7 19 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 4 9 17 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 5 10 15 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 5 12 13 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 6 5 19 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 6 8 16 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 7 6 17 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 8 5 17 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 8 8 14 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 9 7 14 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 9 10 11 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 10 4 16 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.pair 11 19 (by omega) (by omega) (by decide)
  have t28 := hr.Vmon 12
  have t29 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t30 := hr.Vmon 13
  have t31 := hr.Vmon 14
  have t32 := hr.contain 15
  have t33 := hr.contain 16
  have t34 := hr.contain 17
  have t35 := hr.contain 18
  have t36 := hr.Vmon 18
  have t37 := hr.Vmon 19
  have t38 := hr.contain 20
  have zL := hlz 21 (by decide)
  have zV := hvz 21 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, zL, zV]

private theorem cellRectA31_12 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 18 ≤ I ∧ 12 ≤ R ∧ I ≤ 18 ∧ R ≤ 18) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 18 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 18 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.contain 0
  have t6 := hr.contain 1
  have t7 := hr.contain 2
  have t8 := hr.Vmon 2
  have t9 := hr.word2 3 10 17 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 3 11 16 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 3 13 14 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.contain 4
  have t13 := hr.word2 4 10 16 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.safeBM 5 14
  have t15 := hr.word2 5 9 16 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 5 12 13 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 6 7 17 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 6 8 16 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 6 9 15 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.safeBM 7 12
  have t21 := hr.word2 7 6 17 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 8 6 16 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 8 7 15 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 9 4 17 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 9 5 16 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 10 3 17 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.word2 10 6 14 (by omega) (by omega) (by omega) (by decide)
  have t28 := hr.word2 11 3 16 (by omega) (by omega) (by omega) (by decide)
  have t29 := hr.word2 11 8 11 (by omega) (by omega) (by omega) (by decide)
  have t30 := hr.Vmon 12
  have t31 := hr.pair 12 18 (by omega) (by omega) (by decide)
  have t32 := hr.contain 14
  have t33 := hr.safeBM 14 5
  have t34 := hr.contain 15
  have t35 := hr.safeBM 15 4
  have t36 := hr.contain 16
  have t37 := hr.contain 17
  have t38 := hr.contain 18
  have zL := hlz 19 (by decide)
  have zV := hvz 19 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35 t36 t37 t38
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, zL, zV]

private theorem cellRectA31_13 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 20 ≤ I ∧ 4 ≤ R ∧ I ≤ 30 ∧ R ≤ 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 30 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 4 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.Lmon 2
  have t4 := hr.Lmon 3
  have t5 := hr.bm 4 5
  have t6 := hr.bm 5 5
  have t7 := hr.cut 4 3 9 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.half 4 13 (by omega) (by decide)
  have t9 := hr.half 4 14 (by omega) (by decide)
  have t10 := hr.half 4 15 (by omega) (by decide)
  have t11 := hr.half 4 16 (by omega) (by decide)
  have t12 := hr.half 4 17 (by omega) (by decide)
  have t13 := hr.Lmon 20
  have t14 := hr.Lmon 21
  have t15 := hr.Lmon 22
  have t16 := hr.half 4 23 (by omega) (by decide)
  have t17 := hr.half 4 24 (by omega) (by decide)
  have t18 := hr.half 4 25 (by omega) (by decide)
  have t19 := hr.half 4 26 (by omega) (by decide)
  have t20 := hr.half 4 27 (by omega) (by decide)
  have t21 := hr.half 4 28 (by omega) (by decide)
  have t22 := hr.half 4 29 (by omega) (by decide)
  have t23 := hr.safeBM 0 5
  have t24 := hr.word2 0 10 20 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 0 11 19 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 0 12 18 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.word2 1 9 20 (by omega) (by omega) (by omega) (by decide)
  have t28 := hr.word2 1 10 19 (by omega) (by omega) (by omega) (by decide)
  have t29 := hr.word2 1 11 18 (by omega) (by omega) (by omega) (by decide)
  have t30 := hr.word2 1 12 17 (by omega) (by omega) (by omega) (by decide)
  have t31 := hr.word2 2 8 20 (by omega) (by omega) (by omega) (by decide)
  have t32 := hr.word2 3 7 20 (by omega) (by omega) (by omega) (by decide)
  have t33 := hr.word2 4 6 20 (by omega) (by omega) (by omega) (by decide)
  have zL := hlz 31 (by decide)
  have zV := hvz 5 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, zL, zV]

private theorem cellRectA31_14 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 17 ≤ I ∧ 9 ≤ R ∧ I ≤ 17 ∧ R ≤ 17) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 17 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 17 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.Lmon 2
  have t4 := hr.contain 0
  have t5 := hr.Vmon 0
  have t6 := hr.word2 1 13 16 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.word2 2 12 16 (by omega) (by omega) (by omega) (by decide)
  have t8 := hr.word2 2 14 14 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 3 13 14 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 4 10 16 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 4 11 15 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 4 13 13 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 5 9 16 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 6 7 17 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 6 12 12 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 7 8 15 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 8 5 17 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 8 6 16 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.word2 8 7 15 (by omega) (by omega) (by omega) (by decide)
  have t20 := hr.word2 8 11 11 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.Vmon 9
  have t22 := hr.word2 9 4 17 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 9 5 16 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 9 10 11 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.wordk 9 3 7 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t26 := hr.Vmon 10
  have t27 := hr.contain 11
  have t28 := hr.contain 12
  have t29 := hr.safeBM 12 6
  have t30 := hr.contain 13
  have t31 := hr.safeBM 13 5
  have t32 := hr.contain 14
  have t33 := hr.contain 15
  have t34 := hr.contain 16
  have t35 := hr.contain 17
  have zL := hlz 18 (by decide)
  have zV := hvz 18 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, zL, zV]

private theorem cellRectA31_15 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 26 ≤ I ∧ 0 ≤ R ∧ I ≤ 30 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 30 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.Lmon 2
  have t4 := hr.cut 0 4 9 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.cut 0 3 10 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.cut 0 3 11 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.cut 0 3 12 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.cut 0 3 13 (by omega) (by decide) (by decide) (by decide)
  have t9 := hr.cut 0 3 14 (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.half 0 15 (by omega) (by decide)
  have t11 := hr.half 0 16 (by omega) (by decide)
  have t12 := hr.half 0 17 (by omega) (by decide)
  have t13 := hr.half 0 18 (by omega) (by decide)
  have t14 := hr.half 0 19 (by omega) (by decide)
  have t15 := hr.half 0 20 (by omega) (by decide)
  have t16 := hr.half 0 21 (by omega) (by decide)
  have t17 := hr.half 0 27 (by omega) (by decide)
  have t18 := hr.half 0 28 (by omega) (by decide)
  have t19 := hr.half 0 29 (by omega) (by decide)
  have t20 := hr.Vmon 0
  have t21 := hr.word2 0 4 26 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 0 5 25 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 0 6 24 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 0 7 23 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 0 8 22 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 0 9 21 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.Vmon 1
  have t28 := hr.Vmon 2
  have t29 := hr.safeBM 3 1
  have zL := hlz 31 (by decide)
  have zV := hvz 4 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, zL, zV]

private theorem cellRectA31_16 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 15 ≤ I ∧ 0 ≤ R ∧ I ≤ 24 ∧ R ≤ 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 24 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 9 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.bm 1 24
  have t3 := hr.bm 2 23
  have t4 := hr.bm 3 22
  have t5 := hr.Lmon 4
  have t6 := hr.Lmon 5
  have t7 := hr.Lmon 6
  have t8 := hr.Lmon 7
  have t9 := hr.Lmon 8
  have t10 := hr.Lmon 9
  have t11 := hr.bm 11 14
  have t12 := hr.bm 12 13
  have t13 := hr.Lmon 15
  have t14 := hr.Lmon 16
  have t15 := hr.Lmon 17
  have t16 := hr.Lmon 18
  have t17 := hr.Lmon 19
  have t18 := hr.Lmon 20
  have t19 := hr.Lmon 21
  have t20 := hr.Lmon 22
  have t21 := hr.Lmon 23
  have t22 := hr.half 0 24 (by omega) (by decide)
  have t23 := hr.Vmon 0
  have t24 := hr.word2 0 15 15 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.Vmon 1
  have t26 := hr.safeBM 1 9
  have t27 := hr.safeBM 3 7
  have t28 := hr.safeBM 4 6
  have t29 := hr.safeBM 5 5
  have t30 := hr.Vmon 6
  have t31 := hr.safeBM 6 4
  have t32 := hr.Vmon 7
  have t33 := hr.Vmon 8
  have t34 := hr.safeBM 9 1
  have zL := hlz 25 (by decide)
  have zV := hvz 10 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, zL, zV]

private theorem cellRectA31_17 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 16 ≤ I ∧ 9 ≤ R ∧ I ≤ 16 ∧ R ≤ 16) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 16 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 16 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.Lmon 2
  have t4 := hr.contain 0
  have t5 := hr.Vmon 0
  have t6 := hr.word2 2 12 16 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.word2 2 13 15 (by omega) (by omega) (by omega) (by decide)
  have t8 := hr.wordk 2 4 7 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t9 := hr.wordk 2 7 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.word2 3 11 16 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 3 13 14 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 4 12 14 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 4 13 13 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 5 9 16 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 5 10 15 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.wordk 5 5 5 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t17 := hr.word2 6 9 15 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.wordk 6 3 8 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t19 := hr.wordk 6 4 6 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t20 := hr.word2 7 10 13 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 7 11 12 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 8 8 14 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 8 9 13 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.Vmon 9
  have t25 := hr.word2 9 5 16 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.word2 9 10 11 (by omega) (by omega) (by omega) (by decide)
  have t27 := hr.wordk 9 7 3 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t28 := hr.contain 10
  have t29 := hr.contain 11
  have t30 := hr.contain 12
  have t31 := hr.contain 13
  have t32 := hr.safeBM 13 4
  have t33 := hr.contain 14
  have t34 := hr.contain 15
  have t35 := hr.contain 16
  have zL := hlz 17 (by decide)
  have zV := hvz 17 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 t34 t35
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, zL, zV]

private theorem cellRectA31_18 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 15 ≤ I ∧ 0 ≤ R ∧ I ≤ 20 ∧ R ≤ 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 20 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 11 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 19
  have t2 := hr.bm 3 18
  have t3 := hr.bm 9 12
  have t4 := hr.cut 0 3 12 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.cut 0 3 13 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.cut 0 3 14 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.Lmon 15
  have t8 := hr.Lmon 16
  have t9 := hr.Lmon 17
  have t10 := hr.half 0 18 (by omega) (by decide)
  have t11 := hr.half 0 20 (by omega) (by decide)
  have t12 := hr.safeBM 0 12
  have t13 := hr.word2 0 15 15 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.wordk 0 3 10 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t15 := hr.safeBM 1 11
  have t16 := hr.safeBM 2 10
  have t17 := hr.contain 3
  have t18 := hr.safeBM 3 9
  have t19 := hr.safeBM 4 8
  have t20 := hr.safeBM 5 7
  have t21 := hr.safeBM 6 6
  have t22 := hr.safeBM 7 5
  have t23 := hr.safeBM 8 4
  have t24 := hr.safeBM 9 3
  have t25 := hr.contain 10
  have t26 := hr.safeBM 11 1
  have zL := hlz 21 (by decide)
  have zV := hvz 12 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, zL, zV]

private theorem cellRectA31_19 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 15 ≤ I ∧ 9 ≤ R ∧ I ≤ 15 ∧ R ≤ 15) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 15 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 15 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.bm 2 2
  have t4 := hr.contain 0
  have t5 := hr.contain 1
  have t6 := hr.word2 2 13 15 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.word2 2 14 14 (by omega) (by omega) (by omega) (by decide)
  have t8 := hr.wordk 2 4 7 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t9 := hr.word2 3 12 15 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.wordk 3 3 9 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t11 := hr.contain 4
  have t12 := hr.word2 4 12 14 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 4 13 13 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 5 10 15 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.wordk 5 5 5 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t16 := hr.word2 6 10 14 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.wordk 6 3 8 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t18 := hr.wordk 6 4 6 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t19 := hr.wordk 6 6 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t20 := hr.word2 7 8 15 (by omega) (by omega) (by omega) (by decide)
  have t21 := hr.word2 7 10 13 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 7 11 12 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 8 9 13 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.word2 8 11 11 (by omega) (by omega) (by omega) (by decide)
  have t25 := hr.word2 9 10 11 (by omega) (by omega) (by omega) (by decide)
  have t26 := hr.wordk 9 7 3 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t27 := hr.contain 10
  have t28 := hr.contain 11
  have t29 := hr.contain 12
  have t30 := hr.contain 13
  have t31 := hr.contain 14
  have t32 := hr.safeBM 14 2
  have t33 := hr.contain 15
  have zL := hlz 16 (by decide)
  have zV := hvz 16 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, zL, zV]

private theorem cellRectA31_20 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 25 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 25 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.boxL 0
  have t1 := hr.Lmon 4
  have t2 := hr.Lmon 5
  have t3 := hr.bm 6 20
  have t4 := hr.bm 7 19
  have t5 := hr.cut 0 4 8 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.bm 8 18
  have t7 := hr.bm 9 17
  have t8 := hr.cut 0 3 10 (by omega) (by decide) (by decide) (by decide)
  have t9 := hr.cut 0 3 11 (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.cut 0 3 12 (by omega) (by decide) (by decide) (by decide)
  have t11 := hr.cut 0 3 13 (by omega) (by decide) (by decide) (by decide)
  have t12 := hr.cut 0 3 14 (by omega) (by decide) (by decide) (by decide)
  have t13 := hr.half 0 15 (by omega) (by decide)
  have t14 := hr.half 0 16 (by omega) (by decide)
  have t15 := hr.half 0 18 (by omega) (by decide)
  have t16 := hr.half 0 20 (by omega) (by decide)
  have t17 := hr.half 0 21 (by omega) (by decide)
  have t18 := hr.half 0 22 (by omega) (by decide)
  have t19 := hr.cut 0 3 22 (by omega) (by decide) (by decide) (by decide)
  have t20 := hr.half 0 23 (by omega) (by decide)
  have t21 := hr.half 0 24 (by omega) (by decide)
  have t22 := hr.half 0 25 (by omega) (by decide)
  have t23 := hr.safeBM 0 4
  have t24 := hr.safeBM 1 3
  have t25 := hr.safeBM 2 2
  have t26 := hr.safeBM 3 1
  have zL := hlz 26 (by decide)
  have zV := hvz 4 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, zL, zV]

private theorem cellRectA31_21 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 14 ≤ I ∧ 8 ≤ R ∧ I ≤ 14 ∧ R ≤ 14) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 14 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 14 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.bm 1 3
  have t3 := hr.bm 2 2
  have t4 := hr.contain 0
  have t5 := hr.contain 1
  have t6 := hr.safeBM 1 6
  have t7 := hr.safeBM 2 6
  have t8 := hr.word2 2 14 14 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.wordk 2 4 7 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t10 := hr.wordk 2 7 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t11 := hr.word2 3 13 14 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.wordk 3 3 9 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t13 := hr.contain 4
  have t14 := hr.word2 4 12 14 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 4 13 13 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 5 11 14 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.wordk 5 5 5 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t18 := hr.word2 6 10 14 (by omega) (by omega) (by omega) (by decide)
  have t19 := hr.wordk 6 3 8 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t20 := hr.wordk 6 4 6 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t21 := hr.word2 7 10 13 (by omega) (by omega) (by omega) (by decide)
  have t22 := hr.word2 7 11 12 (by omega) (by omega) (by omega) (by decide)
  have t23 := hr.word2 8 10 12 (by omega) (by omega) (by omega) (by decide)
  have t24 := hr.contain 9
  have t25 := hr.contain 10
  have t26 := hr.contain 11
  have t27 := hr.safeBM 11 3
  have t28 := hr.contain 12
  have t29 := hr.safeBM 12 3
  have t30 := hr.contain 13
  have t31 := hr.contain 14
  have zL := hlz 15 (by decide)
  have zV := hvz 15 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, zL, zV]

private theorem cellRectA31_22 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 10 ≤ I ∧ 3 ≤ R ∧ I ≤ 13 ∧ R ≤ 13) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 13 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 13 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.Lmon 10
  have t1 := hr.cut 3 5 12 (by omega) (by decide) (by decide) (by decide)
  have t2 := hr.contain 0
  have t3 := hr.safeBM 0 11
  have t4 := hr.wordk 0 3 10 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.wordk 0 4 8 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.wordk 0 5 6 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.wordk 0 6 5 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.safeBM 1 13
  have t9 := hr.safeBM 2 12
  have t10 := hr.wordk 2 7 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t11 := hr.safeBM 3 11
  have t12 := hr.wordk 3 3 9 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t13 := hr.wordk 3 4 7 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t14 := hr.wordk 3 7 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t15 := hr.contain 4
  have t16 := hr.contain 5
  have t17 := hr.contain 6
  have t18 := hr.contain 7
  have t19 := hr.safeBM 7 7
  have t20 := hr.contain 8
  have t21 := hr.contain 9
  have t22 := hr.contain 10
  have t23 := hr.Vmon 10
  have t24 := hr.safeBM 11 3
  have t25 := hr.safeBM 12 2
  have t26 := hr.safeBM 13 1
  have zL := hlz 14 (by decide)
  have zV := hvz 14 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, zL, zV]

private theorem cellRectA31_23 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 14 ∧ R ≤ 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 14 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 7 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.cut 0 5 6 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.cut 0 4 9 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.cut 0 3 10 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.cut 0 3 11 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.cut 0 3 12 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.cut 0 3 13 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.cut 0 3 14 (by omega) (by decide) (by decide) (by decide)
  have t9 := hr.safeBM 0 3
  have t10 := hr.safeBM 0 8
  have t11 := hr.safeBM 1 7
  have t12 := hr.contain 2
  have t13 := hr.safeBM 2 2
  have t14 := hr.safeBM 2 4
  have t15 := hr.contain 3
  have t16 := hr.safeBM 3 5
  have t17 := hr.safeBM 4 2
  have t18 := hr.safeBM 4 4
  have t19 := hr.safeBM 5 3
  have t20 := hr.contain 6
  have t21 := hr.safeBM 7 1
  have zL := hlz 15 (by decide)
  have zV := hvz 8 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, zL, zV]

private theorem cellRectA31_24 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 31 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 9 ∧ R ≤ 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 9 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 9 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 4
  have t3 := hr.bm 3 3
  have t4 := hr.cut 0 5 6 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.cut 0 5 7 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.cut 0 4 8 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.safeBM 0 1
  have t8 := hr.contain 1
  have t9 := hr.safeBM 1 9
  have t10 := hr.contain 2
  have t11 := hr.contain 3
  have t12 := hr.safeBM 3 7
  have t13 := hr.safeBM 4 2
  have t14 := hr.safeBM 5 5
  have t15 := hr.contain 6
  have t16 := hr.safeBM 7 3
  have t17 := hr.contain 8
  have t18 := hr.safeBM 9 1
  have zL := hlz 10 (by decide)
  have zV := hvz 10 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, zL, zV]

theorem coarseA_30_18 : CoarseA 30 18 := by
  intro d L V I R hr
  have hi : I ≤ 30 := hr.hI
  have hri : R ≤ I := hr.hRI
  have hmr : R < 30 := hr.hRm
  by_cases h2 : I ≤ 14
  · by_cases h4 : R ≤ 13
    · by_cases h6 : I ≤ 9
      · exact cellRectA31_24 hr (by omega)
      · by_cases h8 : R ≤ 7
        · exact cellRectA31_23 hr (by omega)
        · by_cases h10 : I ≤ 13
          · exact cellRectA31_22 hr (by omega)
          · exact cellRectA31_21 hr (by omega)
    · exact cellRectA31_21 hr (by omega)
  · by_cases h4 : R ≤ 4
    · by_cases h6 : I ≤ 25
      · by_cases h8 : R ≤ 3
        · exact cellRectA31_20 hr (by omega)
        · by_cases h10 : I ≤ 24
          · exact cellRectA31_16 hr (by omega)
          · exact cellRectA31_13 hr (by omega)
      · by_cases h8 : R ≤ 3
        · exact cellRectA31_15 hr (by omega)
        · exact cellRectA31_13 hr (by omega)
    · by_cases h6 : I ≤ 24
      · by_cases h8 : I ≤ 20
        · by_cases h10 : R ≤ 18
          · by_cases h12 : I ≤ 17
            · by_cases h14 : R ≤ 16
              · by_cases h16 : I ≤ 16
                · by_cases h18 : R ≤ 15
                  · by_cases h20 : I ≤ 15
                    · by_cases h22 : R ≤ 11
                      · exact cellRectA31_18 hr (by omega)
                      · exact cellRectA31_19 hr (by omega)
                    · by_cases h22 : R ≤ 11
                      · exact cellRectA31_18 hr (by omega)
                      · exact cellRectA31_17 hr (by omega)
                  · exact cellRectA31_17 hr (by omega)
                · by_cases h18 : R ≤ 11
                  · exact cellRectA31_18 hr (by omega)
                  · exact cellRectA31_14 hr (by omega)
              · exact cellRectA31_14 hr (by omega)
            · by_cases h14 : R ≤ 11
              · exact cellRectA31_18 hr (by omega)
              · by_cases h16 : I ≤ 18
                · exact cellRectA31_12 hr (by omega)
                · exact cellRectA31_11 hr (by omega)
          · exact cellRectA31_11 hr (by omega)
        · by_cases h10 : R ≤ 9
          · exact cellRectA31_16 hr (by omega)
          · by_cases h12 : I ≤ 22
            · by_cases h14 : R ≤ 15
              · by_cases h16 : R ≤ 11
                · exact cellRectA31_10 hr (by omega)
                · exact cellRectA31_8 hr (by omega)
              · exact cellRectA31_8 hr (by omega)
            · by_cases h14 : I ≤ 23
              · by_cases h16 : R ≤ 16
                · by_cases h18 : R ≤ 13
                  · exact cellRectA31_10 hr (by omega)
                  · exact cellRectA31_7 hr (by omega)
                · exact cellRectA31_7 hr (by omega)
              · by_cases h16 : R ≤ 16
                · by_cases h18 : R ≤ 13
                  · exact cellRectA31_10 hr (by omega)
                  · exact cellRectA31_6 hr (by omega)
                · exact cellRectA31_6 hr (by omega)
      · by_cases h8 : R ≤ 9
        · exact cellRectA31_9 hr (by omega)
        · by_cases h10 : I ≤ 29
          · by_cases h12 : R ≤ 28
            · by_cases h14 : I ≤ 27
              · by_cases h16 : R ≤ 26
                · by_cases h18 : I ≤ 26
                  · by_cases h20 : R ≤ 25
                    · by_cases h22 : I ≤ 25
                      · by_cases h24 : R ≤ 17
                        · by_cases h26 : R ≤ 13
                          · exact cellRectA31_10 hr (by omega)
                          · exact cellRectA31_5 hr (by omega)
                        · exact cellRectA31_5 hr (by omega)
                      · by_cases h24 : R ≤ 17
                        · by_cases h26 : R ≤ 13
                          · exact cellRectA31_10 hr (by omega)
                          · exact cellRectA31_4 hr (by omega)
                        · exact cellRectA31_4 hr (by omega)
                    · exact cellRectA31_4 hr (by omega)
                  · by_cases h20 : R ≤ 17
                    · by_cases h22 : R ≤ 13
                      · exact cellRectA31_10 hr (by omega)
                      · exact cellRectA31_3 hr (by omega)
                    · exact cellRectA31_3 hr (by omega)
                · exact cellRectA31_3 hr (by omega)
              · by_cases h16 : R ≤ 13
                · exact cellRectA31_10 hr (by omega)
                · by_cases h18 : I ≤ 28
                  · exact cellRectA31_2 hr (by omega)
                  · exact cellRectA31_1 hr (by omega)
            · exact cellRectA31_1 hr (by omega)
          · by_cases h12 : R ≤ 12
            · exact cellRectA31_9 hr (by omega)
            · exact cellRectA31_0 hr (by omega)
end Leanify.Extension
