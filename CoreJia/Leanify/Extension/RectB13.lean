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

private theorem cellRectB13_0 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 13 d L V I R) (h : 10 ≤ I ∧ 4 ≤ R ∧ I ≤ 12 ∧ R ≤ 11) :
    ∑ a ∈ Finset.range 13, (L a + V a) ≤ 13 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 12 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 11 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 2
  have t5 := hr.cut 4 3 3 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.half 4 4 (by omega) (by decide)
  have t7 := hr.Lmon 8
  have t8 := hr.Lmon 9
  have t9 := hr.Lmon 10
  have t10 := hr.Lmon 11
  have t11 := hr.word2 0 2 10 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 0 5 7 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 0 6 6 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 1 4 7 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 1 5 6 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.pair 2 10 (by omega) (by omega) (by decide)
  have t17 := hr.pair 3 9 (by omega) (by omega) (by decide)
  have t18 := hr.Vmon 4
  have t19 := hr.pair 4 8 (by omega) (by omega) (by decide)
  have t20 := hr.Vmon 5
  have t21 := hr.Vmon 6
  have t22 := hr.Vmon 7
  have t23 := hr.contain 8
  have t24 := hr.Vmon 8
  have t25 := hr.Vmon 9
  have t26 := hr.Vmon 10
  have zL := hlz 13 (by decide)
  have zV := hvz 12 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, zL, zV]

private theorem cellRectB13_1 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 13 d L V I R) (h : 8 ≤ I ∧ 4 ≤ R ∧ I ≤ 9 ∧ R ≤ 9) :
    ∑ a ∈ Finset.range 13, (L a + V a) ≤ 13 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 9 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 9 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.half 4 4 (by omega) (by decide)
  have t5 := hr.Lmon 8
  have t6 := hr.half 4 9 (by omega) (by decide)
  have t7 := hr.contain 0
  have t8 := hr.word2 1 4 7 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 1 5 6 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 2 3 7 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 2 4 6 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 3 2 7 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 3 4 5 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.Vmon 4
  have t15 := hr.pair 4 8 (by omega) (by omega) (by decide)
  have t16 := hr.Vmon 5
  have t17 := hr.contain 7
  have t18 := hr.safeBM 7 3
  have t19 := hr.contain 8
  have t20 := hr.contain 9
  have zL := hlz 10 (by decide)
  have zV := hvz 10 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, zL, zV]

private theorem cellRectB13_2 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 13 d L V I R) (h : 8 ≤ I ∧ 3 ≤ R ∧ I ≤ 12 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 13, (L a + V a) ≤ 13 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 12 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.half 3 5 (by omega) (by decide)
  have t4 := hr.half 3 6 (by omega) (by decide)
  have t5 := hr.half 3 7 (by omega) (by decide)
  have t6 := hr.Lmon 8
  have t7 := hr.Lmon 9
  have t8 := hr.Lmon 10
  have t9 := hr.half 3 11 (by omega) (by decide)
  have t10 := hr.half 3 12 (by omega) (by decide)
  have t11 := hr.word2 0 4 8 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 0 5 7 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 1 3 8 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 1 4 7 (by omega) (by omega) (by omega) (by decide)
  have t15 := hr.word2 2 2 8 (by omega) (by omega) (by omega) (by decide)
  have t16 := hr.word2 2 3 7 (by omega) (by omega) (by omega) (by decide)
  have t17 := hr.word2 3 1 8 (by omega) (by omega) (by omega) (by decide)
  have t18 := hr.word2 3 2 7 (by omega) (by omega) (by omega) (by decide)
  have zL := hlz 13 (by decide)
  have zV := hvz 4 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, zL, zV]

private theorem cellRectB13_3 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 13 d L V I R) (h : 9 ≤ I ∧ 0 ≤ R ∧ I ≤ 12 ∧ R ≤ 2) :
    ∑ a ∈ Finset.range 13, (L a + V a) ≤ 13 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 12 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 2 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.cut 0 3 4 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.half 0 8 (by omega) (by decide)
  have t5 := hr.half 0 10 (by omega) (by decide)
  have t6 := hr.cut 0 3 10 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.half 0 11 (by omega) (by decide)
  have t8 := hr.half 0 12 (by omega) (by decide)
  have t9 := hr.Vmon 0
  have t10 := hr.word2 0 3 9 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 0 4 8 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 0 5 7 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 0 6 6 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.Vmon 1
  have zL := hlz 13 (by decide)
  have zV := hvz 3 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, zL, zV]

private theorem cellRectB13_4 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 13 d L V I R) (h : 7 ≤ I ∧ 1 ≤ R ∧ I ≤ 7 ∧ R ≤ 7) :
    ∑ a ∈ Finset.range 13, (L a + V a) ≤ 13 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 7 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 7 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.Lmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.word2 0 6 6 (by omega) (by omega) (by omega) (by decide)
  have t4 := hr.Vmon 1
  have t5 := hr.word2 1 4 7 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.safeBM 3 5
  have t7 := hr.contain 4
  have t8 := hr.safeBM 5 3
  have t9 := hr.contain 6
  have t10 := hr.contain 7
  have zL := hlz 8 (by decide)
  have zV := hvz 8 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, zL, zV]

private theorem cellRectB13_5 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 13 d L V I R) (h : 4 ≤ I ∧ 0 ≤ R ∧ I ≤ 6 ∧ R ≤ 6) :
    ∑ a ∈ Finset.range 13, (L a + V a) ≤ 13 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 6 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 6 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.cut 0 3 4 (by omega) (by decide) (by decide) (by decide)
  have t2 := hr.wordk 0 3 4 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.wordk 0 4 3 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.safeBM 1 6
  have t5 := hr.safeBM 2 5
  have t6 := hr.contain 3
  have t7 := hr.safeBM 3 4
  have t8 := hr.contain 4
  have t9 := hr.safeBM 5 2
  have t10 := hr.safeBM 6 1
  have zL := hlz 7 (by decide)
  have zV := hvz 7 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, zL, zV]

private theorem cellRectB13_6 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 13 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 8 ∧ R ≤ 2) :
    ∑ a ∈ Finset.range 13, (L a + V a) ≤ 13 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 8 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 2 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.cut 0 5 3 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.cut 0 3 4 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.cut 0 3 5 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.cut 0 3 6 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.cut 0 3 7 (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.cut 0 3 8 (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.safeBM 0 2
  have t9 := hr.safeBM 0 3
  have t10 := hr.contain 1
  have t11 := hr.safeBM 1 2
  have t12 := hr.safeBM 2 1
  have zL := hlz 9 (by decide)
  have zV := hvz 3 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, zL, zV]

private theorem cellRectB13_7 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsB 13 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 3 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 13, (L a + V a) ≤ 13 * (2 * d - 2 / 3) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 3 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 2
  have t3 := hr.cut 0 5 3 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.safeBM 0 1
  have t5 := hr.contain 1
  have t6 := hr.safeBM 2 1
  have t7 := hr.contain 3
  have zL := hlz 4 (by decide)
  have zV := hvz 4 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, zL, zV]

theorem extArithB_13 : ExtArithB 13 := by
  intro d L V I R hr
  have hi : I ≤ 12 := hr.hI
  have hri : R ≤ I := hr.hRI
  have hmr : R < 12 := hr.hRm
  by_cases h2 : I ≤ 7
  · by_cases h4 : I ≤ 3
    · exact cellRectB13_7 hr (by omega)
    · by_cases h6 : I ≤ 6
      · exact cellRectB13_5 hr (by omega)
      · by_cases h8 : R ≤ 3
        · by_cases h10 : R ≤ 0
          · exact cellRectB13_6 hr (by omega)
          · exact cellRectB13_4 hr (by omega)
        · exact cellRectB13_4 hr (by omega)
  · by_cases h4 : R ≤ 3
    · by_cases h6 : R ≤ 2
      · by_cases h8 : I ≤ 8
        · exact cellRectB13_6 hr (by omega)
        · exact cellRectB13_3 hr (by omega)
      · exact cellRectB13_2 hr (by omega)
    · by_cases h6 : I ≤ 9
      · exact cellRectB13_1 hr (by omega)
      · exact cellRectB13_0 hr (by omega)
end Leanify.Extension
