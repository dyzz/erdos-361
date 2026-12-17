module
public import Erdos361.Paper.NumBasic

@[expose] public section


/-!
# Large prime kernels, long targets, sparse case (§11, last subsection)

`p ≥ 11`, `n = ⌊r⌋ ≥ 7`, `W < l 0 ≤ 1/2`.  With `j = ⌊1 / l 0⌋`, no `n - j` positive layers, one of
them safe, can hit the index `p - 1`.  This bounds the last positive indices `I, J` of the two
columns, and the trivial bound `(I + J + 2) l 0` (or a slightly better one when `j = 2`) is enough.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos361.Paper

/-- Last positive index of a nonnegative antitone sequence. -/
private theorem lls_last {f : ℕ → ℝ} {N : ℕ} (h0 : ∀ i, 0 ≤ f i) (hf : 0 < f 0)
    (hN : ∀ i, N ≤ i → f i = 0) : ∃ I < N, 0 < f I ∧ ∀ i, I < i → f i = 0 := by
  classical
  refine ⟨Nat.findGreatest (fun i => 0 < f i) N, ?_, ?_, ?_⟩
  · have h : 0 < f (Nat.findGreatest (fun i => 0 < f i) N) :=
      Nat.findGreatest_spec (P := fun i => 0 < f i) (Nat.zero_le N) hf
    by_contra hc
    rw [hN _ (not_lt.mp hc)] at h
    exact lt_irrefl _ h
  · exact Nat.findGreatest_spec (P := fun i => 0 < f i) (Nat.zero_le N) hf
  · intro i hi
    by_cases hiN : N ≤ i
    · exact hN i hiN
    · have := Nat.findGreatest_is_greatest hi (by omega)
      exact le_antisymm (not_lt.mp this) (h0 i)

private theorem lls_sum_eq {f : ℕ → ℝ} {N I : ℕ} (hI : I < N) (h : ∀ i, I < i → f i = 0) :
    ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range I, f i + f I := by
  rw [← Finset.sum_range_succ]
  symm
  refine Finset.sum_subset (Finset.range_mono hI) fun i _ hi => h i ?_
  simp only [Finset.mem_range, not_lt] at hi
  omega

private theorem lls_sum_le {f : ℕ → ℝ} {x : ℝ} (I : ℕ) (h : ∀ i, f i ≤ x) :
    ∑ i ∈ Finset.range I, f i ≤ I * x := by
  simpa using Finset.sum_le_card_nsmul (Finset.range I) f x fun i _ => h i

/-- `j = ⌊1/x⌋`, chosen to be at least two also for `x = 1/2`. -/
private theorem lls_phi {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1 / 2) :
    ∃ j : ℕ, 2 ≤ j ∧ (j : ℝ) * x ≤ 1 ∧ 1 ≤ ((j : ℝ) + 1) * x ∧
      Phi x (1 - x) = j - x * (j * (j + 1) / 2) := by
  obtain ⟨j, a, b, c⟩ := Num.phi_one_exists hx (by linarith)
  by_cases hj : 2 ≤ j
  · exact ⟨j, hj, a, b, c⟩
  · have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
    have hx2 : x = 1 / 2 := by nlinarith
    subst hx2
    refine ⟨2, le_rfl, by norm_num, by norm_num, ?_⟩
    rw [Num.phi_third (by norm_num) le_rfl]
    norm_num

/-! ### Integer comparisons; `q = n - j` -/

private theorem lls_int_a {j q : ℤ} (hj : 2 ≤ j) (h : 2 * j ≤ j + q + 2) (hn : 7 ≤ j + q) :
    j + q + 3 ≤ j * (q + 1) := by nlinarith

private theorem lls_int_b {j q : ℤ} (hj : 3 ≤ j) (h : 2 * j ≤ j + q + 2) (hn : 7 ≤ j + q) :
    3 * (j + q + 3) ≤ 2 * (j * (q + 1)) := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ j - 3) (by linarith : 0 ≤ q + 2 - j)]

/-- The case `j = 2`, when `n - 1` layers do not hit. -/
private theorem lls_int_c {n I J p : ℕ} (hn : 7 ≤ n) (hJI : J ≤ I) (hI : 1 ≤ I)
    (hne : ¬ (I = 1 ∧ J = 1)) (hp : 11 ≤ p) (hpr : p.Prime) (h : (n - 2) * I + J + 2 ≤ p) :
    (n + 3) * (I + J + 2) ≤ 4 * p := by
  have hodd : p % 2 = 1 := (hpr.eq_two_or_odd).resolve_left (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have e : k + 7 - 2 = k + 5 := by omega
  rw [e] at h
  rcases Nat.lt_or_ge I 3 with h3 | h3
  · interval_cases I <;> interval_cases J <;> omega
  · have h4 : k * 3 ≤ k * I := Nat.mul_le_mul_left k h3
    have h5 : k * J ≤ k * I := Nat.mul_le_mul_left k hJI
    nlinarith

/-- The case `j = 2`, when `n - 1` layers hit. -/
private theorem lls_int_d {q I J p : ℤ} (hq : 5 ≤ q) (hJ : 0 ≤ J) (hJI : J ≤ I)
    (h : (q - 1) * I + J + 2 ≤ p) : (I + J) * (q + 5) ≤ 4 * p := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ q - 5) (by linarith : 0 ≤ I - J),
    mul_nonneg (by linarith : 0 ≤ q - 5) (by linarith : 0 ≤ I)]

private theorem lls_real_b {j q x c k p : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q + 1) (hx : 0 ≤ x)
    (hjx : j * x ≤ 1) (a : 3 * k ≤ 2 * (j * (q + 1))) (b : c * (q + 1) ≤ 3 * p) :
    c * x * k ≤ 2 * p := by
  have h1 := mul_le_mul_of_nonneg_left a (mul_nonneg hc hx)
  have h2 := mul_le_mul_of_nonneg_left hjx (mul_nonneg hc hq)
  linarith

private theorem lls_int_e {q I J p : ℤ} (hq : 3 ≤ q) (hIJ : J + 2 ≤ 2 * I)
    (h : (q - 1) * I + J + 2 ≤ p) : (I + J + 2) * (q + 1) ≤ 3 * p := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ q - 2) (by linarith : 0 ≤ 2 * I - J - 2)]

/-- §11, long targets, sparse case. -/
theorem lowCount_long_sparse : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    LowRows p r W A l v β → 11 ≤ p → 7 ≤ r → l 0 ≤ 1 / 2 → 0 < l 1 →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  intro p r W A l v β R hp hr hx hl1
  obtain ⟨n, hn7, hnr, hrn⟩ : ∃ n : ℕ, 7 ≤ n ∧ (n : ℝ) ≤ r ∧ r ≤ (n : ℝ) + 1 :=
    ⟨⌊r⌋₊, Nat.le_floor (by exact_mod_cast hr), Nat.floor_le (by linarith),
      (Nat.lt_floor_add_one r).le⟩
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hW : 2 / ((n : ℝ) + 3) ≤ W := Num.W_ge_const R.env n (by omega) hnr hrn
  have hW' : 2 ≤ W * ((n : ℝ) + 3) := (div_le_iff₀ hn3).mp hW
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  -- it is enough to compare with `2 p / (n + 3)`
  have fin : ∀ s : ℝ, s * ((n : ℝ) + 3) ≤ 2 * p → s ≤ p * W := by
    intro s hs
    have hp0 : (0 : ℝ) ≤ p := by positivity
    have : s * ((n : ℝ) + 3) ≤ (p * W) * ((n : ℝ) + 3) := by
      nlinarith [mul_le_mul_of_nonneg_left hW' hp0]
    exact le_of_mul_le_mul_right this hn3
  have hx0 : 0 < l 0 := hW0.trans R.l0
  obtain ⟨j, hj2, hjx, hjx', hphi⟩ := lls_phi hx0 hx
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjn : 2 * j ≤ n + 2 := by
    have h1 : (j : ℝ) * 2 < (n : ℝ) + 3 := by
      have h2 : j * (l 0 * ((n : ℝ) + 3)) ≤ (n : ℝ) + 3 := by nlinarith
      have h3 : 2 < l 0 * ((n : ℝ) + 3) := lt_of_le_of_lt hW' (mul_lt_mul_of_pos_right R.l0 hn3)
      nlinarith
    have : j * 2 < n + 3 := by exact_mod_cast h1
    omega
  obtain ⟨q, hq⟩ : ∃ q, n = j + q := ⟨n - j, by omega⟩
  have hqR : (n : ℝ) = j + q := by exact_mod_cast hq
  have hq3 : 3 ≤ q := by omega
  obtain ⟨I, hIp, hI0, hIl⟩ := lls_last R.l_nonneg hx0 R.l_zero
  obtain ⟨J, hJp, hJ0, hJl⟩ := lls_last R.v_nonneg R.v0 R.v_top
  have hI1 : 1 ≤ I := by
    by_contra h
    exact hl1.ne' (hIl 1 (by omega))
  have hJI : J ≤ I := by
    by_contra h
    have := R.v_le_l J
    rw [hIl J (by omega)] at this
    linarith
  have hv0 : ∀ i, v i ≤ l 0 := fun i => (R.v_le_l i).trans (R.l_anti (Nat.zero_le i))
  have hl0 : ∀ i, l i ≤ l 0 := fun i => R.l_anti (Nat.zero_le i)
  -- words of `k` copies of `l I` and one `v J`
  have hword : ∀ k : ℕ, 1 ≤ k → p - 1 ≤ k * I + J → v J + k * l I ≤
      Phi (l 0) (1 - l 0) + (((k : ℝ) + 1) - r) / 2 + max 0 (((k : ℝ) + 1) - r) / 2 := by
    intro k hk h
    have := R.word J (List.replicate k I) (by simp; omega) hJ0
      (fun i hi => by rw [List.eq_of_mem_replicate hi]; exact hI0) (by simp; omega)
    simpa using this
  -- `q` layers do not hit
  have hcount : (q - 1) * I + J + 2 ≤ p := by
    by_contra h
    have h1 := hword (q - 1) (by omega) (by omega)
    have e : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [e, max_eq_left (by linarith), hphi] at h1
    have h2 : (0 : ℝ) ≤ ((q : ℝ) - 1) * l I :=
      mul_nonneg (by rw [← e]; positivity) hI0.le
    have h3 : (j : ℝ) ≤ j * (((j : ℝ) + 1) * l 0) := le_mul_of_one_le_right hj0.le hjx'
    nlinarith
  have hcountZ : ((q : ℤ) - 1) * I + J + 2 ≤ p := by
    have : (((q - 1) * I + J + 2 : ℕ) : ℤ) ≤ p := by exact_mod_cast hcount
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)] at this
    simpa using this
  -- the sum
  have hS : ∑ i ∈ Finset.range p, (l i + v i) =
      (∑ i ∈ Finset.range I, l i + l I) + (∑ i ∈ Finset.range J, v i + v J) := by
    rw [Finset.sum_add_distrib, lls_sum_eq hIp hIl, lls_sum_eq (by omega : J < p) hJl]
  have s1 := lls_sum_le I hl0
  have s2 := lls_sum_le J hv0
  by_cases h11 : I = 1 ∧ J = 1
  · obtain ⟨rfl, rfl⟩ := h11
    rw [hS]
    simp only [Finset.sum_range_one]
    by_cases hpn : n + 3 ≤ p
    · have hpR : (n : ℝ) + 3 ≤ p := by exact_mod_cast hpn
      refine fin _ ?_
      have : l 0 + l 1 + (v 0 + v 1) ≤ 2 := by linarith [hl0 1, hv0 0, hv0 1]
      nlinarith
    · have h1 := R.transfer 1 1 n le_rfl hJ0 hnr (by omega)
      have h2 : j + q + 3 ≤ j * (p - 1) := by
        have a := lls_int_a (j := j) (q := q) (by exact_mod_cast hj2) (by exact_mod_cast (by omega))
          (by exact_mod_cast (by omega))
        have b : (j : ℤ) * (q + 1) ≤ j * ((p : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left (by push_cast at hcountZ; linarith) (by positivity)
        zify [(by omega : 1 ≤ p)]
        linarith
      have h3 : (n : ℝ) + 3 ≤ j * ((p : ℝ) - 1) := by
        have : ((j + q + 3 : ℕ) : ℝ) ≤ ((j * (p - 1) : ℕ) : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
        push_cast at this
        linarith
      have h4 : 2 * l 0 ≤ ((p : ℝ) - 1) * W := by
        have a1 : (2 : ℝ) ≤ j * (((p : ℝ) - 1) * W) := by nlinarith
        have a2 : j * (2 * l 0) ≤ j * (((p : ℝ) - 1) * W) := by linarith
        exact le_of_mul_le_mul_left a2 hj0
      linarith [hv0 0]
  · have hIJ : J + 2 ≤ 2 * I := by omega
    have hS1 : ∑ i ∈ Finset.range p, (l i + v i) ≤ ((I : ℝ) + J + 2) * l 0 := by
      rw [hS]; linarith [hl0 I, hv0 J]
    rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · -- `j = 2`
      obtain rfl : j = 2 := by omega
      have hx3 : 1 / 3 ≤ l 0 := by push_cast at hjx'; linarith
      by_cases hhit : p - 1 ≤ q * I + J
      · have h1 := hword q (by omega) hhit
        push_cast at hqR
        rw [Num.phi_third hx3 hx, max_eq_left (by linarith)] at h1
        have h2 : l I ≤ q * l I :=
          le_mul_of_one_le_left hI0.le (by exact_mod_cast (by omega : 1 ≤ q))
        have h3 : ∑ i ∈ Finset.range p, (l i + v i) ≤ ((I : ℝ) + J - 3) * l 0 + 3 / 2 := by
          rw [hS]; linarith
        refine h3.trans (fin _ ?_)
        have hq5 : 5 ≤ q := by omega
        by_cases hu : 3 ≤ I + J
        · have hu' : (3 : ℝ) ≤ (I : ℝ) + J := by exact_mod_cast hu
          have h4 : ((I : ℝ) + J - 3) * l 0 + 3 / 2 ≤ ((I : ℝ) + J) / 2 := by nlinarith
          have h5 : ((I : ℤ) + J) * (q + 5) ≤ 4 * p :=
            lls_int_d (by exact_mod_cast hq5) (by positivity) (by exact_mod_cast hJI) hcountZ
          have h6 : ((I : ℝ) + J) * (q + 5) ≤ 4 * p := by exact_mod_cast h5
          have h7 := mul_le_mul_of_nonneg_right h4 hn3.le
          rw [hqR] at h7 ⊢
          linarith only [h6, h7]
        · have hJz : J = 0 := by omega
          have hI2 : I ≤ 2 := by omega
          subst hJz
          have h6 : ((q : ℝ) - 1) * I + 2 ≤ p := by
            have : (((q : ℤ) - 1) * I + 2 : ℤ) ≤ p := by simpa using hcountZ
            exact_mod_cast this
          have hq5' : (5 : ℝ) ≤ q := by exact_mod_cast hq5
          rw [hqR]
          interval_cases I
          · push_cast at h6 ⊢
            nlinarith only [h6, hq5', hx3, hx]
          · push_cast at h6 ⊢
            nlinarith only [h6, hq5', hx3, hx]
      · have h1 : (n - 2) * I + J + 2 ≤ p := by
          have : n - 2 = q := by omega
          rw [this]; omega
        have h2 := lls_int_c hn7 hJI hI1 h11 hp R.prime h1
        have h3 : ((n : ℝ) + 3) * ((I : ℝ) + J + 2) ≤ 4 * p := by exact_mod_cast h2
        refine hS1.trans (fin _ ?_)
        have h4 : ((I : ℝ) + J + 2) * l 0 ≤ ((I : ℝ) + J + 2) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        nlinarith
    · -- `j ≥ 3`
      have a := lls_int_b (j := j) (q := q) (by exact_mod_cast hj3) (by exact_mod_cast (by omega))
        (by exact_mod_cast (by omega))
      have b : ((I : ℤ) + J + 2) * (q + 1) ≤ 3 * p :=
        lls_int_e (by exact_mod_cast hq3) (by exact_mod_cast hIJ) hcountZ
      have a' : 3 * ((n : ℝ) + 3) ≤ 2 * (j * (q + 1)) := by rw [hqR]; exact_mod_cast a
      have b' : ((I : ℝ) + J + 2) * (q + 1) ≤ 3 * p := by exact_mod_cast b
      exact hS1.trans (fin _ (lls_real_b (by positivity) (by positivity) hx0.le hjx a' b'))

end Erdos361.Paper
end
