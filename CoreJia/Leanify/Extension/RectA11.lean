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

private theorem cellRectA11_0 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 11 d L V I R) (h : 9 ≤ I ∧ 3 ≤ R ∧ I ≤ 10 ∧ R ≤ 9) :
    ∑ a ∈ Finset.range 11, (L a + V a) ≤ 11 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 10 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 9 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.cut 3 3 3 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.half 3 4 (by omega) (by decide)
  have t6 := hr.half 3 6 (by omega) (by decide)
  have t7 := hr.Lmon 7
  have t8 := hr.Lmon 9
  have t9 := hr.word2 0 4 6 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 0 5 5 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.Vmon 1
  have t12 := hr.pair 1 9 (by omega) (by omega) (by decide)
  have t13 := hr.Vmon 3
  have t14 := hr.pair 3 7 (by omega) (by omega) (by decide)
  have t15 := hr.Vmon 4
  have t16 := hr.Vmon 5
  have t17 := hr.Vmon 6
  have t18 := hr.contain 7
  have t19 := hr.Vmon 7
  have t20 := hr.Vmon 8
  have t21 := hr.safeBM 8 2
  have zL := hlz 11 (by decide)
  have zV := hvz 10 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, zL, zV]

private theorem cellRectA11_1 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 11 d L V I R) (h : 7 ≤ I ∧ 3 ≤ R ∧ I ≤ 8 ∧ R ≤ 8) :
    ∑ a ∈ Finset.range 11, (L a + V a) ≤ 11 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 8 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 8 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.Lmon 1
  have t4 := hr.Lmon 7
  have t5 := hr.contain 0
  have t6 := hr.word2 0 5 5 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.word2 1 3 6 (by omega) (by omega) (by omega) (by decide)
  have t8 := hr.word2 1 4 5 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 2 2 6 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 2 3 5 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 2 4 4 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.Vmon 3
  have t13 := hr.pair 3 7 (by omega) (by omega) (by decide)
  have t14 := hr.Vmon 4
  have t15 := hr.Vmon 5
  have t16 := hr.safeBM 6 3
  have t17 := hr.contain 7
  have t18 := hr.Vmon 7
  have t19 := hr.safeBM 8 1
  have zL := hlz 9 (by decide)
  have zV := hvz 9 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, zL, zV]

private theorem cellRectA11_2 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 11 d L V I R) (h : 7 ≤ I ∧ 2 ≤ R ∧ I ≤ 10 ∧ R ≤ 2) :
    ∑ a ∈ Finset.range 11, (L a + V a) ≤ 11 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 10 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 2 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.half 2 4 (by omega) (by decide)
  have t4 := hr.Lmon 7
  have t5 := hr.half 2 8 (by omega) (by decide)
  have t6 := hr.half 2 9 (by omega) (by decide)
  have t7 := hr.half 2 10 (by omega) (by decide)
  have t8 := hr.word2 0 3 7 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 0 5 5 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.word2 1 2 7 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 1 3 6 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.word2 1 4 5 (by omega) (by omega) (by omega) (by decide)
  have t13 := hr.word2 2 1 7 (by omega) (by omega) (by omega) (by decide)
  have t14 := hr.word2 2 2 6 (by omega) (by omega) (by omega) (by decide)
  have zL := hlz 11 (by decide)
  have zV := hvz 3 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, zL, zV]

private theorem cellRectA11_3 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 11 d L V I R) (h : 6 ≤ I ∧ 2 ≤ R ∧ I ≤ 6 ∧ R ≤ 6) :
    ∑ a ∈ Finset.range 11, (L a + V a) ≤ 11 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 6 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 6 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.Lmon 0
  have t3 := hr.word2 0 4 6 (by omega) (by omega) (by omega) (by decide)
  have t4 := hr.word2 0 5 5 (by omega) (by omega) (by omega) (by decide)
  have t5 := hr.word2 1 3 6 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.word2 1 4 5 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.Vmon 2
  have t8 := hr.word2 2 2 6 (by omega) (by omega) (by omega) (by decide)
  have t9 := hr.word2 2 4 4 (by omega) (by omega) (by omega) (by decide)
  have t10 := hr.safeBM 3 4
  have t11 := hr.contain 4
  have t12 := hr.safeBM 4 3
  have t13 := hr.contain 5
  have t14 := hr.contain 6
  have t15 := hr.safeBM 6 1
  have zL := hlz 7 (by decide)
  have zV := hvz 7 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, zL, zV]

private theorem cellRectA11_4 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 11 d L V I R) (h : 7 ≤ I ∧ 0 ≤ R ∧ I ≤ 10 ∧ R ≤ 1) :
    ∑ a ∈ Finset.range 11, (L a + V a) ≤ 11 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 10 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 1 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.cut 0 5 2 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.cut 0 3 4 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.half 0 5 (by omega) (by decide)
  have t5 := hr.half 0 6 (by omega) (by decide)
  have t6 := hr.half 0 8 (by omega) (by decide)
  have t7 := hr.half 0 9 (by omega) (by decide)
  have t8 := hr.half 0 10 (by omega) (by decide)
  have t9 := hr.Vmon 0
  have t10 := hr.word2 0 3 7 (by omega) (by omega) (by omega) (by decide)
  have t11 := hr.word2 0 4 6 (by omega) (by omega) (by omega) (by decide)
  have t12 := hr.safeBM 1 1
  have zL := hlz 11 (by decide)
  have zV := hvz 2 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, zL, zV]

private theorem cellRectA11_5 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 11 d L V I R) (h : 5 ≤ I ∧ 0 ≤ R ∧ I ≤ 5 ∧ R ≤ 5) :
    ∑ a ∈ Finset.range 11, (L a + V a) ≤ 11 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 5 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 5 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.bm 1 4
  have t3 := hr.Vmon 0
  have t4 := hr.word2 0 5 5 (by omega) (by omega) (by omega) (by decide)
  have t5 := hr.contain 1
  have t6 := hr.safeBM 2 3
  have t7 := hr.safeBM 2 4
  have t8 := hr.contain 3
  have t9 := hr.safeBM 3 3
  have t10 := hr.safeBM 4 2
  have t11 := hr.contain 5
  have zL := hlz 6 (by decide)
  have zV := hvz 6 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, zL, zV]

private theorem cellRectA11_6 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 11 d L V I R) (h : 3 ≤ I ∧ 0 ≤ R ∧ I ≤ 4 ∧ R ≤ 4) :
    ∑ a ∈ Finset.range 11, (L a + V a) ≤ 11 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 4 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 4 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 1
  have t2 := hr.cut 0 5 4 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.safeBM 0 1
  have t4 := hr.wordk 0 4 3 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.wordk 0 5 2 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.safeBM 1 4
  have t7 := hr.contain 2
  have t8 := hr.contain 3
  have t9 := hr.contain 4
  have t10 := hr.safeBM 4 1
  have zL := hlz 5 (by decide)
  have zV := hvz 5 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, zL, zV]

private theorem cellRectA11_7 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 11 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 6 ∧ R ≤ 1) :
    ∑ a ∈ Finset.range 11, (L a + V a) ≤ 11 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 6 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 1 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.boxL 0
  have t1 := hr.cut 0 5 2 (by omega) (by decide) (by decide) (by decide)
  have t2 := hr.cut 0 5 3 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.cut 0 3 4 (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.cut 0 3 5 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.cut 0 4 6 (by omega) (by decide) (by decide) (by decide)
  have t6 := hr.contain 0
  have t7 := hr.safeBM 0 2
  have t8 := hr.safeBM 1 1
  have zL := hlz 7 (by decide)
  have zV := hvz 2 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, zL, zV]

private theorem cellRectA11_8 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 11 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 2 ∧ R ≤ 2) :
    ∑ a ∈ Finset.range 11, (L a + V a) ≤ 11 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 2 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 2 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.cut 0 5 2 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 1 1
  have t5 := hr.contain 2
  have zL := hlz 3 (by decide)
  have zV := hvz 3 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith only [t0, t1, t2, t3, t4, t5, zL, zV]

theorem extArithA_11 : ExtArithA 11 := by
  intro d L V I R hr
  have hi : I ≤ 10 := hr.hI
  have hri : R ≤ I := hr.hRI
  have hmr : R < 10 := hr.hRm
  by_cases h2 : I ≤ 6
  · by_cases h4 : I ≤ 4
    · by_cases h6 : I ≤ 2
      · exact cellRectA11_8 hr (by omega)
      · exact cellRectA11_6 hr (by omega)
    · by_cases h6 : I ≤ 5
      · exact cellRectA11_5 hr (by omega)
      · by_cases h8 : R ≤ 1
        · exact cellRectA11_7 hr (by omega)
        · exact cellRectA11_3 hr (by omega)
  · by_cases h4 : R ≤ 2
    · by_cases h6 : R ≤ 1
      · exact cellRectA11_4 hr (by omega)
      · exact cellRectA11_2 hr (by omega)
    · by_cases h6 : I ≤ 8
      · exact cellRectA11_1 hr (by omega)
      · exact cellRectA11_0 hr (by omega)
end Leanify.Extension
