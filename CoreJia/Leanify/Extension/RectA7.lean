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

private theorem cellRectA7_0 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 7 d L V I R) (h : 5 ≤ I ∧ 2 ≤ R ∧ I ≤ 6 ∧ R ≤ 5) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 6 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 5 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.dense
  have t2 := hr.half 2 2 (by omega) (by decide)
  have t3 := hr.Lmon 5
  have t4 := hr.safeBM 0 6
  have t5 := hr.word2 0 1 5 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.word2 0 3 3 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.Vmon 1
  have t8 := hr.pair 1 5 (by omega) (by omega) (by decide)
  have t9 := hr.Vmon 2
  have t10 := hr.pair 2 4 (by omega) (by omega) (by decide)
  have t11 := hr.Vmon 3
  have t12 := hr.contain 4
  have t13 := hr.contain 5
  have t14 := hr.safeBM 5 1
  have zL := hlz 7 (by decide)
  have zV := hvz 6 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, zL, zV]

private theorem cellRectA7_1 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 7 d L V I R) (h : 4 ≤ I ∧ 2 ≤ R ∧ I ≤ 4 ∧ R ≤ 4) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 4 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 4 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.Lmon 0
  have t2 := hr.contain 0
  have t3 := hr.word2 0 3 3 (by omega) (by omega) (by omega) (by decide)
  have t4 := hr.contain 1
  have t5 := hr.word2 1 1 4 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.word2 1 2 3 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.Vmon 2
  have t8 := hr.pair 2 4 (by omega) (by omega) (by decide)
  have t9 := hr.safeBM 3 2
  have t10 := hr.contain 4
  have t11 := hr.safeBM 4 1
  have zL := hlz 5 (by decide)
  have zV := hvz 5 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, zL, zV]

private theorem cellRectA7_2 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 7 d L V I R) (h : 6 ≤ I ∧ 0 ≤ R ∧ I ≤ 6 ∧ R ≤ 1) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 6 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 1 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.cut 0 4 2 (by omega) (by decide) (by decide) (by decide)
  have t2 := hr.cut 0 5 2 (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.half 0 3 (by omega) (by decide)
  have t4 := hr.half 0 4 (by omega) (by decide)
  have t5 := hr.half 0 5 (by omega) (by decide)
  have t6 := hr.pair 0 6 (by omega) (by omega) (by decide)
  have t7 := hr.safeBM 1 1
  have zL := hlz 7 (by decide)
  have zV := hvz 2 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, zL, zV]

private theorem cellRectA7_3 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 7 d L V I R) (h : 3 ≤ I ∧ 0 ≤ R ∧ I ≤ 5 ∧ R ≤ 1) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 5 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 1 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 5
  have t2 := hr.bm 2 4
  have t3 := hr.Lmon 3
  have t4 := hr.cut 0 5 5 (by omega) (by decide) (by decide) (by decide)
  have t5 := hr.safeBM 0 2
  have t6 := hr.word2 0 3 3 (by omega) (by omega) (by omega) (by decide)
  have t7 := hr.wordk 0 3 2 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t8 := hr.contain 1
  have t9 := hr.safeBM 1 1
  have zL := hlz 6 (by decide)
  have zV := hvz 2 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, zL, zV]

private theorem cellRectA7_4 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 7 d L V I R) (h : 3 ≤ I ∧ 1 ≤ R ∧ I ≤ 3 ∧ R ≤ 3) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 3 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 3 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w2
  have t1 := hr.contain 0
  have t2 := hr.word2 0 3 3 (by omega) (by omega) (by omega) (by decide)
  have t3 := hr.wordk 0 3 2 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.contain 1
  have t5 := hr.word2 1 2 3 (by omega) (by omega) (by omega) (by decide)
  have t6 := hr.wordk 1 5 1 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t7 := hr.contain 2
  have t8 := hr.contain 3
  have t9 := hr.safeBM 3 1
  have zL := hlz 4 (by decide)
  have zV := hvz 4 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, zL, zV]

private theorem cellRectA7_5 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 7 d L V I R) (h : 2 ≤ I ∧ 0 ≤ R ∧ I ≤ 2 ∧ R ≤ 2) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 2 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 2 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 2
  have t2 := hr.wordk 0 3 2 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t3 := hr.wordk 0 6 1 (by omega) (by omega) (by decide) (by decide) (by decide)
  have t4 := hr.contain 1
  have t5 := hr.contain 2
  have t6 := hr.safeBM 2 1
  have zL := hlz 3 (by decide)
  have zV := hvz 3 (by decide)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith only [t0, t1, t2, t3, t4, t5, t6, zL, zV]

private theorem cellRectA7_6 {d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}
    (hr : RowsA 7 d L V I R) (h : 0 ≤ I ∧ 0 ≤ R ∧ I ≤ 1 ∧ R ≤ 1) :
    ∑ a ∈ Finset.range 7, (L a + V a) ≤ 7 * ((8 * d - 1) / 10) := by
  obtain ⟨ha,hb,hi,hr'⟩ := h
  have hlz : ∀ k, 1 < k → L k = 0 := fun k hk => hr.L_zero k (lt_of_le_of_lt hi hk)
  have hvz : ∀ k, 1 < k → V k = 0 := fun k hk => hr.V_zero k (lt_of_le_of_lt hr' hk)
  rw [Finset.sum_add_distrib, sum_support hlz (by decide), sum_support hvz (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have t0 := hr.w1
  have t1 := hr.boxL 0
  have t2 := hr.contain 0
  have t3 := hr.safeBM 1 1
  have zL := hlz 2 (by decide)
  have zV := hvz 2 (by decide)
  norm_num at t0 t1 t2 t3
  linarith only [t0, t1, t2, t3, zL, zV]

theorem extArithA_7 : ExtArithA 7 := by
  intro d L V I R hr
  have hi : I ≤ 6 := hr.hI
  have hri : R ≤ I := hr.hRI
  have hmr : R < 6 := hr.hRm
  by_cases h2 : I ≤ 2
  · by_cases h4 : I ≤ 1
    · exact cellRectA7_6 hr (by omega)
    · exact cellRectA7_5 hr (by omega)
  · by_cases h4 : I ≤ 4
    · by_cases h6 : I ≤ 3
      · by_cases h8 : R ≤ 1
        · exact cellRectA7_3 hr (by omega)
        · exact cellRectA7_4 hr (by omega)
      · by_cases h8 : R ≤ 1
        · exact cellRectA7_3 hr (by omega)
        · exact cellRectA7_1 hr (by omega)
    · by_cases h6 : R ≤ 1
      · by_cases h8 : I ≤ 5
        · exact cellRectA7_3 hr (by omega)
        · exact cellRectA7_2 hr (by omega)
      · exact cellRectA7_0 hr (by omega)
end Leanify.Extension
