module
public import Erdos361.Paper.KernelTwoNum

@[expose] public section


/-!
# §3: monotonicity of the prime staircases and the finite selection principle

* `stair_succ_le`, `stair_anti`: `P_{m+1}(d) ≤ P_m(d)` (`lem:Pm-monotone`); `stair_succ_lt`: the
  inequality is strict at the nodes of `P_{m+1}`;
* `leastPrime n`: the least prime `p(n)` not dividing `n`, and `mPrime_eq`: the main term of
  `Statement.lean`, which takes a supremum over all primes `p ∤ n`, is the one of the paper;
* `finite_selection`: `P_m(d) ≤ S(d)` for `m ≥ max(16, 2⌊1/d⌋+1)` (`lem:finite-selection`).
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
namespace Erdos361.Paper

/-! ## Monotonicity -/

/-- The interpolation behind `lem:Pm-monotone`: the node `j/(m+1)` is a convex combination of
`j/m` and `(j-1)/m`, and the function `max 0 (d - ·)` is convex. -/
private theorem interp_le (m : ℕ) (hm : 1 ≤ m) (d : ℝ) {j : ℕ} (hj : j ≤ m + 1) :
    max 0 (d - (j : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      ((m : ℝ) + 1 - j) / (m + 1) * max 0 (d - (j : ℝ) / m) +
        (j : ℝ) / (m + 1) * max 0 (d - ((j - 1 : ℕ) : ℝ) / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (j : ℝ) ≤ m + 1 := by exact_mod_cast hj
  have a1 : 0 ≤ ((m : ℝ) + 1 - j) / (m + 1) := div_nonneg (by linarith) (by positivity)
  have a2 : 0 ≤ (j : ℝ) / (m + 1) := by positivity
  refine max_le (add_nonneg (mul_nonneg a1 (le_max_left _ _)) (mul_nonneg a2 (le_max_left _ _))) ?_
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) a1)
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) a2))
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · simp; field_simp
  · rw [Nat.cast_sub h0]; push_cast; field_simp; ring

/-- The sum of the right-hand sides of `interp_le`. -/
private theorem interp_sum {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (h1 : d ≤ 1) :
    (∑ j ∈ Finset.range (m + 2), (((m : ℝ) + 1 - j) / (m + 1) * max 0 (d - (j : ℝ) / m) +
      (j : ℝ) / (m + 1) * max 0 (d - ((j - 1 : ℕ) : ℝ) / m))) / (m + 2 : ℕ) = stair (m + 1) d := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [stair_eq_sum hm h1]
  have e : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1),
      (((m : ℝ) + 1 - j) / (m + 1) * max 0 (d - (j : ℝ) / m) +
        (j : ℝ) / (m + 1) * max 0 (d - ((j - 1 : ℕ) : ℝ) / m)) =
      ∑ j ∈ Finset.range n, ((m : ℝ) + 2) / (m + 1) * max 0 (d - (j : ℝ) / m) +
        ((m : ℝ) + 1 - n) / (m + 1) * max 0 (d - (n : ℝ) / m) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel]
      push_cast; field_simp; ring
  rw [e (m + 1), ← Finset.mul_sum]
  push_cast
  rw [sub_self, zero_div, zero_mul, add_zero]
  field_simp

/-- `lem:Pm-monotone`, in the form `m ≥ 1`, `P_{m+2} ≤ P_{m+1}`. -/
theorem stair_succ_le {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (h1 : d ≤ 1) :
    stair (m + 2) d ≤ stair (m + 1) d := by
  rw [stair_eq_sum (Nat.succ_pos m) h1, ← interp_sum hm h1]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj =>
    interp_le m hm d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)

/-- The interpolation is strict at the nodes `d = q/(m+1)`, `0 < q ≤ m`, of `P_{m+2}`. -/
theorem stair_succ_lt {m q : ℕ} (hq : 0 < q) (hqm : q ≤ m) :
    stair (m + 2) ((q : ℝ) / (m + 1)) < stair (m + 1) ((q : ℝ) / (m + 1)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hq.trans_le hqm
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqm' : (q : ℝ) ≤ m := by exact_mod_cast hqm
  have h1 : (q : ℝ) / (m + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [stair_eq_sum (Nat.succ_pos m) h1, ← interp_sum (hq.trans_le hqm) h1]
  refine div_lt_div_of_pos_right (Finset.sum_lt_sum (fun j hj =>
    interp_le m (hq.trans_le hqm) _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    ⟨q, Finset.mem_range.mpr (by omega), ?_⟩) (by positivity)
  push_cast
  rw [sub_self, max_self]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg (by linarith) (by positivity))
    (le_max_left _ _)) (mul_pos (by positivity) (lt_max_of_lt_right ?_))
  rw [Nat.cast_sub hq, sub_pos, div_lt_div_iff₀ hm0 (by positivity)]
  push_cast
  nlinarith

/-- `P_m` is nonincreasing in `m ≥ 2`. -/
theorem stair_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {d : ℝ} (h1 : d ≤ 1) :
    stair b d ≤ stair a d := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    exact (stair_succ_le (by omega) h1).trans ih

theorem stair_mono (m : ℕ) {x y : ℝ} (h : x ≤ y) : stair m x ≤ stair m y := by
  unfold stair
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
    max_le_max le_rfl (by linarith)) (Nat.cast_nonneg _)

/-- `P_m` has slope at most `1 - 1/m`. -/
theorem stair_slope {m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (h : x ≤ y) :
    stair m y ≤ stair m x + (1 - 1 / m) * (y - x) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold stair
  have e : (1 - 1 / (m : ℝ)) * (y - x) = ((m - 1 : ℕ) : ℝ) * (y - x) / m := by
    rw [Nat.cast_sub hm]; field_simp; push_cast; ring
  rw [e, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hm0.le
  calc ∑ j ∈ Finset.range (m - 1), max 0 (y - (j : ℝ) / ((m - 1 : ℕ) : ℝ))
      ≤ ∑ j ∈ Finset.range (m - 1), (max 0 (x - (j : ℝ) / ((m - 1 : ℕ) : ℝ)) + (y - x)) :=
        Finset.sum_le_sum fun j _ => max_le (add_nonneg (le_max_left _ _) (by linarith))
          (by linarith [le_max_right 0 (x - (j : ℝ) / ((m - 1 : ℕ) : ℝ))])
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem stair_lip (m : ℕ) {x y : ℝ} (h : x ≤ y) : stair m y ≤ stair m x + (y - x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [stair]; exact h
  have : (0 : ℝ) ≤ 1 / m * (y - x) := mul_nonneg (by positivity) (by linarith)
  linarith [stair_slope hm h]

/-- The term `j = 0`: `d/m ≤ P_m(d)`. -/
theorem div_le_stair {m : ℕ} (hm : 2 ≤ m) {d : ℝ} (_hd : 0 ≤ d) : d / m ≤ stair m d := by
  unfold stair
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j : ℕ => max 0 (d - (j : ℝ) / ((m - 1 : ℕ) : ℝ)))
    (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr (by omega : 0 < m - 1)))
  simp

/-! ## The least prime not dividing `n` -/

theorem exists_prime_not_dvd {n : ℕ} (hn : 0 < n) : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hpp, Nat.not_dvd_of_pos_of_lt hn (by omega)⟩

/-- `p(n)`, the least prime not dividing `n` (value 0 at `n = 0`). -/
def leastPrime (n : ℕ) : ℕ :=
  if hn : 0 < n then @Nat.find _ (Classical.decPred _) (exists_prime_not_dvd hn) else 0

theorem leastPrime_spec {n : ℕ} (hn : 0 < n) : (leastPrime n).Prime ∧ ¬ leastPrime n ∣ n := by
  unfold leastPrime
  rw [dite_eq_left hn]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_prime_not_dvd hn)

theorem leastPrime_le {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h : ¬ p ∣ n) : leastPrime n ≤ p := by
  unfold leastPrime
  rw [dite_eq_left hn]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_prime_not_dvd hn) _ ⟨hp, h⟩

theorem dvd_of_lt_leastPrime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h : p < leastPrime n) :
    p ∣ n := by
  by_contra hc
  exact absurd (leastPrime_le hn hp hc) (by omega)

theorem snd_le_leastPrime {n : ℕ} (hn : 0 < n) : snd n ≤ leastPrime n :=
  snd_le hn (leastPrime_spec hn).1.pos (leastPrime_spec hn).2

/-- Only the least prime `p ∤ n` matters. -/
theorem primeEnvelope_eq {n : ℕ} (hn : 0 < n) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    primeEnvelope n d = stair (leastPrime n) d := by
  obtain ⟨hp, hpn⟩ := leastPrime_spec hn
  refine le_antisymm (csSup_le (primeValues_nonempty n d) ?_)
    (le_csSup (primeValues_bdd n h0) (Or.inr ⟨_, hp, hpn, rfl⟩))
  rintro x (rfl | ⟨q, hq, hqn, rfl⟩)
  · exact stair_nonneg _ _
  · exact stair_anti hp.two_le (leastPrime_le hn hq hqn) h1

/-- The main term as in the paper: `M'_n(d) = max{S(d), d/g(n), P_{p(n)}(d)}`. -/
theorem mPrime_eq {n : ℕ} (hn : 0 < n) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    mPrime n d = max (envelope d) (max (d / snd n) (stair (leastPrime n) d)) := by
  unfold mPrime
  rw [primeEnvelope_eq hn h0 h1, ← max_assoc, max_comm]

/-! ## Finite selection -/

private theorem seg {m : ℕ} {e f D B : ℝ} (he0 : 0 ≤ e) (he : B ≤ envelope e)
    (hf : B + (f - D) ≤ envelope f) (hD : stair m D ≤ B) {d : ℝ} (h1 : e ≤ d) (h2 : d ≤ f) :
    stair m d ≤ envelope d := by
  rcases le_total d D with h | h
  · exact (stair_mono m h).trans (hD.trans (he.trans (envelope_mono h1)))
  · have := Num.envelope_lip (he0.trans h1) h2
    linarith [stair_lip m h]

/-- The segment `[1/(k+2), 1/(k+1)]`, with `D = (k+4)/((k+2)(k+3))`. -/
private theorem seg_small {m k : ℕ}
    (hD : stair m (((k : ℝ) + 4) / ((k + 2) * (k + 3))) ≤ 1 / ((k + 2) * (k + 3))) {d : ℝ}
    (h1 : 1 / ((k : ℝ) + 2) ≤ d) (h2 : d ≤ 1 / ((k : ℝ) + 1)) : stair m d ≤ envelope d := by
  have b1 := Erdos361.W0SmallCutoff.first_band_lower (k + 1) (d := 1 / ((k : ℝ) + 2))
    (by positivity) (by push_cast; rw [add_assoc]; norm_num)
  have b2 := Erdos361.W0SmallCutoff.first_band_lower k (d := 1 / ((k : ℝ) + 1)) (by positivity)
    le_rfl
  refine seg (e := 1 / ((k : ℝ) + 2)) (f := 1 / ((k : ℝ) + 1)) (by positivity) ?_ ?_ hD h1 h2
  · refine le_trans (le_of_eq ?_) b1; push_cast; ring
  · refine le_trans (le_of_eq ?_) b2; field_simp; ring

private theorem stair16 (d : ℝ) : stair 16 d =
    (∑ j ∈ Finset.range 15, max 0 (d - (j : ℝ) / 15)) / 16 := by
  unfold stair; norm_num

/-- `d ≥ 1/7`, i.e. `⌊1/d⌋ ≤ 6` or `d = 1/7`: already `P_16 ≤ S`. -/
theorem stair_sixteen_le {d : ℝ} (h1 : 1 / 7 ≤ d) (h2 : d ≤ 1 / 2) : stair 16 d ≤ envelope d := by
  have s1 := Num.S_one_four
  have s2 := Num.S_two_seven
  have s3 := Num.S_three_ten
  have s4 := Num.S_one_three
  have s5 := Num.S_two_five
  have s6 := Num.S_three_seven
  have s7 := Num.S_one_two
  have ev : ∀ {D B : ℝ}, (∑ j ∈ Finset.range 15, max 0 (D - (j : ℝ) / 15)) / 16 ≤ B →
      stair 16 D ≤ B := fun h => (stair16 _).trans_le h
  rcases le_total d (1 / 6) with h | h
  · exact seg_small (k := 5) (ev (by norm_num [Finset.sum_range_succ, max_def])) (by norm_num; linarith)
      (by norm_num; linarith)
  rcases le_total d (1 / 5) with h | h
  · exact seg_small (k := 4) (ev (by norm_num [Finset.sum_range_succ, max_def])) (by norm_num; linarith)
      (by norm_num; linarith)
  rcases le_total d (1 / 4) with h | h
  · exact seg_small (k := 3) (ev (by norm_num [Finset.sum_range_succ, max_def])) (by norm_num; linarith)
      (by norm_num; linarith)
  rcases le_total d (2 / 7) with h5 | h5
  · exact seg (D := 79 / 280) (by norm_num) s1 (by norm_num; linarith)
      (ev (by norm_num [Finset.sum_range_succ, max_def])) h h5
  rcases le_total d (3 / 10) with h6 | h6
  · exact seg (D := 921 / 3080) (by norm_num) s2 (by norm_num; linarith)
      (ev (by norm_num [Finset.sum_range_succ, max_def])) h5 h6
  rcases le_total d (1 / 3) with h7 | h7
  · exact seg (D := 67 / 220) (by norm_num) s3 (by norm_num; linarith)
      (ev (by norm_num [Finset.sum_range_succ, max_def])) h6 h7
  rcases le_total d (2 / 5) with h8 | h8
  · exact seg (D := 23 / 60) (by norm_num) s4 (by norm_num; linarith)
      (ev (by norm_num [Finset.sum_range_succ, max_def])) h7 h8
  rcases le_total d (3 / 7) with h9 | h9
  · exact seg (D := 59 / 140) (by norm_num) s5 (by norm_num; linarith)
      (ev (by norm_num [Finset.sum_range_succ, max_def])) h8 h9
  · exact seg (D := 37 / 84) (by norm_num) s6 (by norm_num; linarith)
      (ev (by norm_num [Finset.sum_range_succ, max_def])) h9 h2

/-- For `x ≤ 2/(m-1)` only the terms `j = 0, 1` of `P_m(x)` remain. -/
private theorem stair_two_terms {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (h1 : 1 / ((m - 1 : ℕ) : ℝ) ≤ x)
    (h2 : x ≤ 2 / ((m - 1 : ℕ) : ℝ)) : stair m x = (2 * x - 1 / ((m - 1 : ℕ) : ℝ)) / m := by
  have he : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  unfold stair
  congr 1
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 ≤ m - 1))]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, zero_div, sub_zero,
      max_eq_right hx.le, Nat.cast_one, max_eq_right (by linarith)]
    ring
  · intro j _ hj
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (by simpa [Nat.succ_le_iff] using hj : 2 ≤ j)
    exact max_eq_left (by linarith [div_le_div_of_nonneg_right hj2 he.le])

/-- **Finite selection principle** (`lem:finite-selection`). -/
theorem finite_selection {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) {m : ℕ} (h16 : 16 ≤ m)
    (hm : 2 * ⌊1 / d⌋₊ + 1 ≤ m) : stair m d ≤ envelope d := by
  rcases le_total (1 / 7) d with h7 | h7
  · exact (stair_anti (by norm_num) h16 (by linarith)).trans (stair_sixteen_le h7 hd2)
  set N := ⌊1 / d⌋₊ with hN
  have hN7 : 7 ≤ N := Nat.le_floor (by rw [le_div_iff₀ hd]; push_cast; linarith)
  have a1 : (N : ℝ) * d ≤ 1 := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have a2 : 1 < ((N : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine (stair_anti (by omega) hm (by linarith)).trans ?_
  obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast (by omega : 6 ≤ k)
  rw [hk] at a1 a2 ⊢
  push_cast at a1 a2
  have hcast : ((2 * (k + 1) + 1 - 1 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by
    rw [Nat.add_sub_cancel]; push_cast; ring
  refine seg_small (k := k) ?_ ?_ ?_
  · rw [stair_two_terms (by omega), hcast]
    · push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have e : (2 * (((k : ℝ) + 4) / ((k + 2) * (k + 3))) - 1 / (2 * (k + 1))) * ((k + 2) * (k + 3)) =
          2 * (k + 4) - (k + 2) * (k + 3) / (2 * (k + 1)) := by field_simp
      rw [e, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith
    · rw [hcast, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [hcast, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith

end Erdos361.Paper
end
