module
public import Erdos361.Paper.NumBasic

@[expose] public section


/-!
# Large prime kernels, long targets, dense case (§11, "长目标的稠密两前缀")

`p ≥ 11`, `r ≥ 6`, `l 0 > 1/2`.  Complementary layers are never both positive, so the two columns
are two prefixes, controlled by the averages of the gaps `β` as in §7 (B).  This gives (D*); its
right side is convex in `(D, E) = (1 - l 0, 1 - v 0)`, so it only has to be bounded at `(0,0)`
(the prime staircase) and on `D + E ≥ min 1 (r / p)` (an explicit quadratic estimate).
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract

namespace Erdos361.Paper

/-! ### Sums of positive parts of arithmetic progressions -/

/-- `F_u(c) = ∑_{i = 1}^{N} (c - i u)₊`. -/
private def lldF (N : ℕ) (u c : ℝ) : ℝ := ∑ i ∈ Finset.range N, max 0 (c - ((i : ℝ) + 1) * u)

private theorem lld_prefix {g : ℕ → ℝ} (hg : Antitone g) (N : ℕ) :
    ∃ n ≤ N, ∑ i ∈ Finset.range N, max 0 (g i) = ∑ i ∈ Finset.range n, g i := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ N ih =>
    rcases le_total (g N) 0 with h | h
    · obtain ⟨n, hn, e⟩ := ih
      exact ⟨n, by omega, by rw [Finset.sum_range_succ, e, max_eq_left h, add_zero]⟩
    · refine ⟨N + 1, le_rfl, Finset.sum_congr rfl fun i hi => max_eq_right (h.trans (hg ?_))⟩
      have := Finset.mem_range.mp hi
      omega

private theorem lld_arith (n : ℕ) (u c : ℝ) :
    ∑ i ∈ Finset.range n, (c - ((i : ℝ) + 1) * u) = n * c - u * (n * (n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem lldF_ge {N n : ℕ} (h : n ≤ N) (u c : ℝ) :
    n * c - u * (n * (n + 1) / 2) ≤ lldF N u c := by
  rw [← lld_arith]
  exact (Finset.sum_le_sum fun _ _ => le_max_right _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => le_max_left _ _)

/-- `F_u(c) ≤ c²/(2u) - c/2 + u/8`. -/
private theorem lldF_le (N : ℕ) {u : ℝ} (hu : 0 < u) (c : ℝ) :
    u * lldF N u c ≤ (c - u / 2) ^ 2 / 2 := by
  obtain ⟨n, -, e⟩ := lld_prefix (g := fun i : ℕ => c - ((i : ℝ) + 1) * u)
    (fun i j hij => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      have := mul_le_mul_of_nonneg_right this hu.le
      simp only; linarith) N
  rw [lld_arith] at e
  unfold lldF
  rw [e]
  nlinarith [sq_nonneg (c - u / 2 - n * u)]

private theorem lldF_anti (N : ℕ) {u u' : ℝ} (h : u ≤ u') (c : ℝ) : lldF N u' c ≤ lldF N u c :=
  Finset.sum_le_sum fun i _ => max_le_max le_rfl (by
    have : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    nlinarith)

private theorem lldF_conv (N : ℕ) {s u u' c c' a b : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (ha : a = (1 - s) * u + s * u') (hb : b = (1 - s) * c + s * c') :
    lldF N a b ≤ (1 - s) * lldF N u c + s * lldF N u' c' := by
  subst ha hb
  unfold lldF
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1' : 0 ≤ 1 - s := by linarith
  refine max_le (add_nonneg (mul_nonneg h1' (le_max_left _ _)) (mul_nonneg h0 (le_max_left _ _))) ?_
  have a1 := mul_le_mul_of_nonneg_left (le_max_right 0 (c - ((i : ℝ) + 1) * u)) h1'
  have a2 := mul_le_mul_of_nonneg_left (le_max_right 0 (c' - ((i : ℝ) + 1) * u')) h0
  linarith

/-! ### The two sides of (D*) -/

private def lldG1 (N : ℕ) (r m D E : ℝ) : ℝ :=
  2 - D - E + (lldF N (r / m) (1 - D) + lldF N (r / m) (1 + D))

private def lldG2 (N : ℕ) (r m D E : ℝ) : ℝ :=
  2 - D - E + (lldF N ((r - E) / m) (1 - D) + lldF N ((r - E) / m) (1 + D)) / 2
    + lldF N ((r - E) / m) (1 - E)

private theorem lldG1_ray (N : ℕ) {r m D E s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    lldG1 N r m (s * D) (s * E) ≤ (1 - s) * lldG1 N r m 0 0 + s * lldG1 N r m D E := by
  unfold lldG1
  have a := lldF_conv N (u := r / m) (u' := r / m) (c := 1 - 0) (c' := 1 - D) (a := r / m)
    (b := 1 - s * D) h0 h1 (by ring) (by ring)
  have b := lldF_conv N (u := r / m) (u' := r / m) (c := 1 + 0) (c' := 1 + D) (a := r / m)
    (b := 1 + s * D) h0 h1 (by ring) (by ring)
  linarith

private theorem lldG2_ray (N : ℕ) {r m D E s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    lldG2 N r m (s * D) (s * E) ≤ (1 - s) * lldG2 N r m 0 0 + s * lldG2 N r m D E := by
  unfold lldG2
  have hu : (r - s * E) / m = (1 - s) * ((r - 0) / m) + s * ((r - E) / m) := by ring
  have a := lldF_conv N (c := 1 - 0) (c' := 1 - D) (b := 1 - s * D) h0 h1 hu (by ring)
  have b := lldF_conv N (c := 1 + 0) (c' := 1 + D) (b := 1 + s * D) h0 h1 hu (by ring)
  have c := lldF_conv N (c := 1 - 0) (c' := 1 - E) (b := 1 - s * E) h0 h1 hu (by ring)
  linarith

/-- Last comparison: both quadratics are below `2 p t / (r + 3)`, `r = t m`, `p = m + 1`. -/
private theorem lld_final {t m : ℝ} (hm : 10 ≤ m) (hr : 6 ≤ t * m) (ht : t ≤ 6 / 5) (h0 : 0 < t) :
    (5 / 4 + t ^ 2 / 4) * (t * m + 3) ≤ 2 * (m + 1) * t ∧
    (1 + t - 3 * t ^ 2 / 8) * (t * m + 3) ≤ 2 * (m + 1) * t := by
  -- reduction to a bound `q` for the quotient at the smallest `m`
  rcases le_total t (3 / 5) with h | h
  · have key : (4 / 3 + 2 * t / 9) * (t * m + 3) ≤ 2 * (m + 1) * t := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ t * m - 6) (by linarith : 0 ≤ 3 - t)]
    have a1 : 5 / 4 + t ^ 2 / 4 ≤ 4 / 3 + 2 * t / 9 := by nlinarith
    have a2 : 1 + t - 3 * t ^ 2 / 8 ≤ 4 / 3 + 2 * t / 9 := by nlinarith
    have h3 : 0 ≤ t * m + 3 := by linarith
    exact ⟨(mul_le_mul_of_nonneg_right a1 h3).trans key,
      (mul_le_mul_of_nonneg_right a2 h3).trans key⟩
  · have h10 : 0 < 10 * t + 3 := by linarith
    have h3 : 0 ≤ t * m + 3 := by linarith
    have key : ∀ q : ℝ, q * (10 * t + 3) ≤ 22 * t → q * (t * m + 3) ≤ 2 * (m + 1) * t := by
      intro q hq
      have e1 := mul_le_mul_of_nonneg_right hq h3
      have e2 : 22 * t * (t * m + 3) ≤ 2 * (m + 1) * t * (10 * t + 3) := by
        nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : 0 ≤ m - 10))
          (by linarith : 0 ≤ 3 - t)]
      have e3 : q * (t * m + 3) * (10 * t + 3) ≤ 2 * (m + 1) * t * (10 * t + 3) := by linarith
      exact le_of_mul_le_mul_right e3 h10
    refine ⟨key _ ?_, key _ ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht),
        mul_nonneg h0.le (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht))]
    · have : 0 ≤ 30 * t ^ 3 - 71 * t ^ 2 + 72 * t - 24 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (t - 1)),
          mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t), sq_nonneg (t - 1)]
      nlinarith

/-- With `s = min 1 (D + E)` and `D ≤ s/2`, the bound `s²/4 - ts` is convex in `s`, so only
`s = 1` and `s = 5t/6` matter. -/
private theorem lld_low1 {t D E : ℝ} (hD : 0 ≤ D) (hD2 : D ≤ 1 / 2) (hDE : D ≤ E)
    (hg : 5 * t / 6 ≤ D + E) (ht1 : t ≤ 6 / 5) (h0 : 0 < t) :
    1 + t + t ^ 2 / 4 + D ^ 2 - t * (D + E) ≤ 5 / 4 + t ^ 2 / 4 ∨
    1 + t + t ^ 2 / 4 + D ^ 2 - t * (D + E) ≤ 1 + t - 3 * t ^ 2 / 8 := by
  obtain ⟨s, hs⟩ : ∃ s, s = min 1 (D + E) := ⟨_, rfl⟩
  have hs1 : s ≤ 1 := hs ▸ min_le_left _ _
  have hsg : 5 * t / 6 ≤ s := hs ▸ le_min (by linarith) hg
  have hsD : D ≤ s / 2 := by
    have : 2 * D ≤ s := hs ▸ le_min (by linarith) (by linarith)
    linarith
  have h1 : t * s ≤ t * (D + E) := mul_le_mul_of_nonneg_left (hs ▸ min_le_right _ _) h0.le
  have h2 : D ^ 2 ≤ s ^ 2 / 4 := by nlinarith
  by_cases hc : s ^ 2 / 4 - t * s ≤ 1 / 4 - t
  · left; linarith
  · right
    have hc' : s + 1 < 4 * t := by
      by_contra hcc
      exact hc (by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr (not_lt.mp hcc))])
    nlinarith [mul_nonneg (sub_nonneg.mpr hsg) (by linarith : 0 ≤ 4 * t - s - 5 * t / 6)]

/-- (D*) in the region `D + E ≥ min 1 (r / p)`. -/
private theorem lld_region (N : ℕ) {r m D E : ℝ} (hm : 10 ≤ m) (hr : 6 ≤ r) (hrm : r ≤ m + 2)
    (hD : 0 ≤ D) (hD2 : D ≤ 1 / 2) (hDE : D ≤ E) (hE : E ≤ 1)
    (hg : min 1 (r / (m + 1)) ≤ D + E) :
    lldG1 N r m D E * (r + 3) ≤ 2 * (m + 1) ∧ lldG2 N r m D E * (r + 3) ≤ 2 * (m + 1) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = r / m := ⟨_, rfl⟩
  have hrt : r = t * m := by rw [ht]; field_simp
  have h0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 6 / 5 := by rw [ht, div_le_iff₀ hm0]; linarith
  obtain ⟨g, hgdef⟩ : ∃ g, g = min 1 (r / (m + 1)) := ⟨_, rfl⟩
  rw [← hgdef] at hg
  have hg1 : 5 * t / 6 ≤ g := by
    rw [hgdef]
    refine le_min (by linarith) ?_
    rw [le_div_iff₀ (by linarith)]; nlinarith
  obtain ⟨f1, f2⟩ := lld_final hm (by linarith) ht1 h0
  have hr3 : 0 < r + 3 := by linarith
  have fin : ∀ T : ℝ, (t * T ≤ 5 / 4 + t ^ 2 / 4 ∨ t * T ≤ 1 + t - 3 * t ^ 2 / 8) →
      T * (r + 3) ≤ 2 * (m + 1) := by
    intro T hT
    rw [← hrt] at f1 f2
    have : t * (T * (r + 3)) ≤ t * (2 * (m + 1)) := by
      rcases hT with h | h
      · have := mul_le_mul_of_nonneg_right h hr3.le; linarith
      · have := mul_le_mul_of_nonneg_right h hr3.le; linarith
    exact le_of_mul_le_mul_left this h0
  constructor
  · apply fin
    unfold lldG1
    rw [← ht]
    have a := lldF_le N h0 (1 - D)
    have b := lldF_le N h0 (1 + D)
    have e : t * (2 - D - E + (lldF N t (1 - D) + lldF N t (1 + D))) ≤
        1 + t + t ^ 2 / 4 + D ^ 2 - t * (D + E) := by nlinarith
    exact (lld_low1 hD hD2 hDE (hg1.trans hg) ht1 h0).imp e.trans e.trans
  · apply fin
    right
    unfold lldG2
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - E / r := ⟨_, rfl⟩
    have hr0 : 0 < r := by linarith
    have hEr : E / r ≤ E / 6 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hr
    have hEr0 : 0 ≤ E / r := div_nonneg (by linarith) hr0.le
    have hw0 : 0 < w := by linarith
    have hu : (r - E) / m = t * w := by rw [hw, ht]; field_simp
    rw [hu]
    have hu0 : 0 < t * w := mul_pos h0 hw0
    have a := lldF_le N hu0 (1 - D)
    have b := lldF_le N hu0 (1 + D)
    have c := lldF_le N hu0 (1 - E)
    set Fa := lldF N (t * w) (1 - D)
    set Fb := lldF N (t * w) (1 + D)
    set Fc := lldF N (t * w) (1 - E)
    -- `E² ≤ E`, `2D² ≤ D` and `r ≥ 6`
    have hfrac : 1 - E + (D ^ 2 + E ^ 2) / 2 ≤ w * (1 - E / 3 + 3 * D / 10) := by
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 - E / 6 ≤ w)
        (by linarith : 0 ≤ 1 - E / 3 + 3 * D / 10)
      nlinarith [mul_nonneg (sub_nonneg.mpr hE) (by linarith : 0 ≤ E),
        mul_nonneg hD (sub_nonneg.mpr hD2), mul_nonneg hD (sub_nonneg.mpr hE), sq_nonneg E]
    -- multiply by `w` and cancel
    have s1 : w * (t * ((Fa + Fb) / 2 + Fc)) ≤
        w * (1 - E / 3 + 3 * D / 10 - t * (1 - E / 2) + t ^ 2 * w / 4) := by
      linarith only [a, b, c, hfrac]
    have s2 := le_of_mul_le_mul_left s1 hw0
    have s3 : t ^ 2 * w ≤ t ^ 2 := mul_le_of_le_one_right (sq_nonneg t) (by linarith)
    have s4 : 1 - E / 3 + 3 * D / 10 ≤ 1 - t * (E - D) / 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hDE)]
    have s5 := mul_le_mul_of_nonneg_left (hg1.trans hg) h0.le
    linarith only [s2, s3, s4, s5]

/-! ### Averages of the gaps: (B) of §7 -/

private theorem lld_sum_refl (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f (n - 1 - i + 1) = ∑ i ∈ Finset.range n, f (i + 1) :=
  Finset.sum_range_reflect (fun i => f (i + 1)) n

/-- `S_k / (k(k+1))` does not increase, `S_k = β_1 + ⋯ + β_k`. -/
private theorem lld_avg {β : ℕ → ℝ} {m : ℕ}
    (hadd : ∀ i j, i + j ≤ m → β (i + j) ≤ β i + β j) {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k)
    (hk : k ≤ m) :
    (∑ i ∈ Finset.range k, β (i + 1)) * ((n : ℝ) * (n + 1)) ≤
      (∑ i ∈ Finset.range n, β (i + 1)) * ((k : ℝ) * (k + 1)) := by
  induction k, hnk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hnk ih =>
    have ih := ih (by omega)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : (k : ℝ) * β (k + 1) ≤ 2 * ∑ i ∈ Finset.range k, β (i + 1) := by
      have e : ∑ i ∈ Finset.range k, β (k + 1) ≤
          ∑ i ∈ Finset.range k, (β (i + 1) + β (k - 1 - i + 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        have := hadd (i + 1) (k - 1 - i + 1) (by omega)
        rwa [show i + 1 + (k - 1 - i + 1) = k + 1 by omega] at this
      rw [Finset.sum_add_distrib, lld_sum_refl] at e
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e
      linarith
    rw [Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range k, β (i + 1)
    set S0 := ∑ i ∈ Finset.range n, β (i + 1)
    have hnn : (0 : ℝ) ≤ (n : ℝ) * (n + 1) := by positivity
    have h2 : k * ((S + β (k + 1)) * ((n : ℝ) * (n + 1))) ≤
        k * (S0 * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := by
      push_cast
      have h3 := mul_le_mul_of_nonneg_right h1 hnn
      have h4 := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
      nlinarith
    exact le_of_mul_le_mul_left h2 hk0

/-- The average of the reflection inequality. -/
private theorem lld_refl {β : ℕ → ℝ} {c : ℝ} {j N : ℕ}
    (h : ∀ i k, i + j + k = N + 1 + j → c ≤ β i + β k) :
    (N : ℝ) * c ≤ 2 * ∑ i ∈ Finset.range N, β (i + 1) := by
  have e : ∑ i ∈ Finset.range N, c ≤
      ∑ i ∈ Finset.range N, (β (i + 1) + β (N - 1 - i + 1)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    exact h _ _ (by omega)
  rw [Finset.sum_add_distrib, lld_sum_refl] at e
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e
  linarith

private theorem lld_last {f : ℕ → ℝ} {N : ℕ} (h0 : ∀ i, 0 ≤ f i) (hf : 0 < f 0)
    (hN : ∀ i, N ≤ i → f i = 0) : ∃ I < N, 0 < f I ∧ ∀ i, I < i → f i = 0 := by
  classical
  have hs : 0 < f (Nat.findGreatest (fun i => 0 < f i) N) :=
    Nat.findGreatest_spec (P := fun i => 0 < f i) (Nat.zero_le N) hf
  refine ⟨Nat.findGreatest (fun i => 0 < f i) N, ?_, hs, ?_⟩
  · by_contra hc
    rw [hN _ (not_lt.mp hc)] at hs
    exact lt_irrefl _ hs
  · intro i hi
    by_cases hiN : N ≤ i
    · exact hN i hiN
    · exact le_antisymm (not_lt.mp (Nat.findGreatest_is_greatest hi (by omega))) (h0 i)

/-- The unsafe prefix: `2 ∑_{i ≥ 1} L_i ≤ F_a(1 - D) + F_a(1 + D)`. -/
private theorem lld_unsafe {l β : ℕ → ℝ} {x a : ℝ} {I M : ℕ} (hIM : I ≤ M) (hβ : Monotone β)
    (hl : ∀ i < I, 2 * l (i + 1) ≤ max 0 (x - β (i + 1)) + (2 - x - β (i + 1)))
    (hS : ∀ n ≤ I, a * ((n : ℝ) * (n + 1) / 2) ≤ ∑ i ∈ Finset.range n, β (i + 1)) :
    2 * ∑ i ∈ Finset.range I, l (i + 1) ≤ lldF M a x + lldF M a (2 - x) := by
  have h1 : 2 * ∑ i ∈ Finset.range I, l (i + 1) ≤
      ∑ i ∈ Finset.range I, max 0 (x - β (i + 1)) + ∑ i ∈ Finset.range I, (2 - x - β (i + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => hl i (Finset.mem_range.mp hi)
  obtain ⟨n, hn, e⟩ := lld_prefix (g := fun i => x - β (i + 1))
    (fun i j hij => by have := hβ (Nat.succ_le_succ hij); simp only [Nat.succ_eq_add_one] at this ⊢; linarith) I
  rw [e] at h1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have a1 := lldF_ge (hn.trans hIM) a x
  have a2 := lldF_ge hIM a (2 - x)
  linarith [hS n hn, hS I le_rfl]

/-- (D*): `T` is at most the larger of the two sides. -/
private theorem lld_dstar {M : ℕ} {r m D E a L V : ℝ} (hm : 0 < m)
    (hE0 : 0 ≤ E) (ha : r - E ≤ a * m)
    (hL : 2 * L ≤ lldF M a (1 - D) + lldF M a (1 + D)) (hVL : V ≤ L)
    (hV : V ≤ lldF M a (1 - r + a * m)) :
    2 - D - E + L + V ≤ max (lldG1 M r m D E) (lldG2 M r m D E) := by
  rcases le_total (r / m) a with h | h
  · refine le_max_of_le_left ?_
    unfold lldG1
    linarith [lldF_anti M h (1 - D), lldF_anti M h (1 + D)]
  · have ham : a * m ≤ r := (le_div_iff₀ hm).mp h
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ a * m = r - E + s * E := by
      rcases hE0.eq_or_lt with h0 | h0
      · exact ⟨0, le_rfl, zero_le_one, by subst h0; linarith⟩
      · refine ⟨(a * m - (r - E)) / E, div_nonneg (by linarith) h0.le,
          (div_le_one h0).mpr (by linarith), ?_⟩
        field_simp; ring
    have hu : a = (1 - s) * ((r - E) / m) + s * (r / m) := by
      field_simp; linarith
    have c1 := lldF_conv M (c := 1 - D) (c' := 1 - D) (b := 1 - D) hs0 hs1 hu (by ring)
    have c2 := lldF_conv M (c := 1 + D) (c' := 1 + D) (b := 1 + D) hs0 hs1 hu (by ring)
    have c3 := lldF_conv M (c := 1 - E) (c' := 1) (b := 1 - r + a * m) hs0 hs1 hu
      (by rw [hs]; ring)
    have c4 := lldF_conv M (s := 1 / 2) (u := r / m) (u' := r / m) (a := r / m) (c := 1 - D)
      (c' := 1 + D) (b := 1) (by norm_num) (by norm_num) (by ring) (by ring)
    have hle : 2 - D - E + L + V ≤ (1 - s) * lldG2 M r m D E + s * lldG1 M r m D E := by
      unfold lldG1 lldG2
      nlinarith [mul_le_mul_of_nonneg_left c4 hs0]
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (lldG1 M r m D E) (lldG2 M r m D E))
      (by linarith : 0 ≤ 1 - s)
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (lldG1 M r m D E) (lldG2 M r m D E)) hs0
    linarith

/-- The vertex `(0,0)` is the prime staircase. -/
private theorem lld_stair (M : ℕ) {r : ℝ} (hr : 0 < r) :
    ((M + 2 : ℕ) : ℝ) * (2 * (r * stair (M + 2) (1 / r))) =
      2 + 2 * lldF M (r / ((M : ℝ) + 1)) 1 := by
  have hp : ((M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm : ((M : ℝ) + 1) ≠ 0 := by positivity
  have e : r * ∑ j ∈ Finset.range (M + 1), max 0 (1 / r - (j : ℝ) / ((M + 1 : ℕ) : ℝ)) =
      1 + lldF M (r / ((M : ℝ) + 1)) 1 := by
    rw [Finset.mul_sum, Finset.sum_range_succ', add_comm]
    congr 1
    · rw [max_eq_right (by simp [hr.le])]
      simp [hr.ne']
    · unfold lldF
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
      congr 1
      push_cast
      field_simp
  unfold stair
  rw [show M + 2 - 1 = M + 1 by omega]
  calc _ = 2 * (r * ∑ j ∈ Finset.range (M + 1), max 0 (1 / r - (j : ℝ) / ((M + 1 : ℕ) : ℝ))) := by
        field_simp
    _ = _ := by rw [e]; ring

/-- §11, long targets, dense case. -/
theorem lowCount_long_dense : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    LowRows p r W A l v β → 11 ≤ p → 6 ≤ r → 1 / 2 < l 0 → 0 < l 1 →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  intro p r W A l v β R hp hr hx hl1
  obtain ⟨M, rfl⟩ : ∃ M, p = M + 2 := ⟨p - 2, by omega⟩
  have hM : (9 : ℝ) ≤ M := by exact_mod_cast (by omega : 9 ≤ M)
  have hx1 := R.l_le_one 0
  have hphi : Phi (l 0) (1 - l 0) = 1 - l 0 := Num.phi_dense hx.le hx1
  have hr0 : 0 < r := by linarith
  -- the budget
  have hW : 2 ≤ W * (r + 3) := by
    have h1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0.le
    have h2 := Num.W_ge_const R.env ⌊r⌋₊ (Nat.le_floor (by push_cast; linarith)) h1
      (Nat.lt_floor_add_one r).le
    have h3 := (div_le_iff₀ (by positivity)).mp h2
    have hW0 : 0 < W := lt_of_lt_of_le (by positivity) h2
    nlinarith
  -- `r < p + 1`
  have hrp : r ≤ (M : ℝ) + 1 + 2 := by
    by_contra hc
    push Not at hc
    have h1 := R.word 0 (List.replicate (M + 1) 1) (by simp) R.v0
      (fun i hi => by rw [List.eq_of_mem_replicate hi]; exact hl1) (by simp)
    simp only [List.length_replicate, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h1
    rw [hphi] at h1
    push_cast at h1
    rw [max_eq_left (by linarith)] at h1
    have h2 : 0 ≤ ((M : ℝ) + 1) * l 1 := by positivity
    linarith [R.v0]
  -- no positive complementary pair
  have hpair : ∀ i j, 0 < l i → 0 < v j → i + j < M + 1 := by
    intro i j hi hj
    by_contra hc
    have h1 := R.word j [i] (by simp) hj (by simpa using hi) (by simp; omega)
    simp only [List.length_singleton, List.map_singleton, List.sum_singleton, Nat.cast_one] at h1
    rw [hphi, max_eq_left (by linarith)] at h1
    linarith
  obtain ⟨I, -, hI0, hIl⟩ := lld_last R.l_nonneg (by linarith : 0 < l 0) R.l_zero
  have hI1 : 1 ≤ I := by
    by_contra h
    exact hl1.ne' (hIl 1 (by omega))
  have hIM : I ≤ M := by have := hpair I 0 hI0 R.v0; omega
  have hadd : ∀ i j, i + j ≤ M + 1 → β (i + j) ≤ β i + β j := fun i j h =>
    R.beta_add i j (by omega)
  -- the slope `a`
  have hII : (0 : ℝ) < (I : ℝ) * (I + 1) := by
    have : (0 : ℝ) < I := by exact_mod_cast hI1
    positivity
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (∑ i ∈ Finset.range I, β (i + 1)) / ((I : ℝ) * (I + 1)) :=
    ⟨_, rfl⟩
  have haS : a * ((I : ℝ) * (I + 1)) = 2 * ∑ i ∈ Finset.range I, β (i + 1) := by
    rw [ha]; field_simp
  have hS : ∀ n ≤ I, a * ((n : ℝ) * (n + 1) / 2) ≤ ∑ i ∈ Finset.range n, β (i + 1) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have h1 := lld_avg hadd hn0 hn (by omega)
      refine le_of_mul_le_mul_right ?_ hII
      have e : a * ((n : ℝ) * (n + 1) / 2) * ((I : ℝ) * (I + 1)) =
          a * ((I : ℝ) * (I + 1)) * ((n : ℝ) * (n + 1)) / 2 := by ring
      rw [e, haS]
      linarith only [h1]
  have hVB : ∀ j, 0 < v j → v j ≤ 1 - r + a * (((M : ℝ) + 1) - j) := by
    intro j hj
    have hj' := hpair I j hI0 hj
    obtain ⟨N, hN⟩ : ∃ N, M = N + j := ⟨M - j, by omega⟩
    have hIN : I ≤ N := by omega
    have h1 := lld_refl (β := β) (c := r - 1 + v j) (j := j) (N := N)
      (fun i k h => R.beta_reflect i j k hj (by omega))
    have h2 := lld_avg hadd hI1 hIN (by omega)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h3 : (N : ℝ) * ((r - 1 + v j) * ((I : ℝ) * (I + 1))) ≤
        N * ((a * ((N : ℝ) + 1)) * ((I : ℝ) * (I + 1))) := by
      have := mul_le_mul_of_nonneg_right h1 hII.le
      have e : N * ((a * ((N : ℝ) + 1)) * ((I : ℝ) * (I + 1))) =
          (a * ((I : ℝ) * (I + 1))) * ((N : ℝ) * (N + 1)) := by ring
      rw [e, haS]
      linarith
    have h4 := le_of_mul_le_mul_right (le_of_mul_le_mul_left h3 hN0) hII
    have hNR : (M : ℝ) = N + j := by exact_mod_cast hN
    rw [hNR]
    linarith
  -- the two columns
  have hlβ : ∀ i < I, 2 * l (i + 1) ≤ max 0 (l 0 - β (i + 1)) + (2 - l 0 - β (i + 1)) := by
    intro i hi
    have hpos : 0 < l (i + 1) := hI0.trans_le (R.l_anti (by omega))
    have h1 := R.beta_le (i + 1) hpos
    rw [Num.phi_two (by linarith) (by linarith), max_eq_right (by linarith [R.l_le_one (i + 1)])]
      at h1
    have h2 := le_max_left 0 (l 0 - β (i + 1))
    have h3 := le_max_right 0 (l 0 - β (i + 1))
    rcases le_total (1 - l (i + 1) - l 0) 0 with h | h
    · rw [max_eq_left h] at h1; linarith
    · rw [max_eq_right h] at h1; linarith
  have hL := lld_unsafe (M := M) hIM R.beta_mono hlβ hS
  have hsum : ∑ i ∈ Finset.range (M + 2), (l i + v i) = 2 - (1 - l 0) - (1 - v 0) +
      ∑ i ∈ Finset.range I, l (i + 1) + ∑ i ∈ Finset.range M, v (i + 1) := by
    have e1 : ∑ i ∈ Finset.range I, l (i + 1) = ∑ i ∈ Finset.range (M + 1), l (i + 1) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => hIl _ (by
        simp only [Finset.mem_range, not_lt] at hi; omega)
    have e2 : v (M + 1) = 0 := R.v_top _ (by omega)
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' l, Finset.sum_range_succ' v,
      Finset.sum_range_succ (fun i => v (i + 1)), e1, e2]
    ring
  have hVL : ∑ i ∈ Finset.range M, v (i + 1) ≤ ∑ i ∈ Finset.range I, l (i + 1) := by
    have e1 : ∑ i ∈ Finset.range I, l (i + 1) = ∑ i ∈ Finset.range M, l (i + 1) :=
      Finset.sum_subset (Finset.range_mono hIM) fun i _ hi => hIl _ (by
        simp only [Finset.mem_range, not_lt] at hi; omega)
    rw [e1]
    exact Finset.sum_le_sum fun i _ => R.v_le_l _
  have hV : ∑ i ∈ Finset.range M, v (i + 1) ≤ lldF M a (1 - r + a * ((M : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (R.v_nonneg (i + 1)).eq_or_lt with h | h
    · rw [← h]; exact le_max_left _ _
    · refine le_max_of_le_right ?_
      have := hVB (i + 1) h
      push_cast at this
      linarith
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - l 0 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 1 - v 0 := ⟨_, rfl⟩
  have hv0l := R.v_le_l 0
  have hD0 : 0 ≤ D := by linarith
  have hD2 : D ≤ 1 / 2 := by linarith
  have hDE : D ≤ E := by linarith
  have hE1 : E ≤ 1 := by linarith [R.v0]
  have hm0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hstar := lld_dstar (M := M) (r := r) (m := (M : ℝ) + 1) (D := D) (E := E) (a := a) hm0
    (by linarith) (by have := hVB 0 R.v0; simp only [Nat.cast_zero, sub_zero] at this; linarith)
    (by rw [hD, show 1 - (1 - l 0) = l 0 by ring, show 1 + (1 - l 0) = 2 - l 0 by ring]; exact hL)
    hVL hV
  rw [hsum, ← hD, ← hE]
  refine hstar.trans ?_
  have hcast : ((M + 2 : ℕ) : ℝ) = (M : ℝ) + 1 + 1 := by push_cast; ring
  -- region away from the origin
  have far : ∀ D' E' : ℝ, 0 ≤ D' → D' ≤ 1 / 2 → D' ≤ E' → E' ≤ 1 →
      min 1 (r / ((M : ℝ) + 1 + 1)) ≤ D' + E' →
      lldG1 M r ((M : ℝ) + 1) D' E' ≤ (M + 2 : ℕ) * W ∧
      lldG2 M r ((M : ℝ) + 1) D' E' ≤ (M + 2 : ℕ) * W := by
    intro D' E' a1 a2 a3 a4 a5
    obtain ⟨b1, b2⟩ := lld_region M (m := (M : ℝ) + 1) (by linarith) hr hrp a1 a2 a3 a4 a5
    have hb : 2 * ((M : ℝ) + 1 + 1) ≤ ((M + 2 : ℕ) : ℝ) * W * (r + 3) := by
      rw [hcast]
      nlinarith [mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1 + 1)]
    have h3 : 0 < r + 3 := by linarith
    exact ⟨le_of_mul_le_mul_right (b1.trans hb) h3, le_of_mul_le_mul_right (b2.trans hb) h3⟩
  by_cases hfar : min 1 (r / ((M : ℝ) + 1 + 1)) ≤ D + E
  · exact max_le (far D E hD0 hD2 hDE hE1 hfar).1 (far D E hD0 hD2 hDE hE1 hfar).2
  · have hA : ¬ A := by
      intro hA
      have h1 := R.short hA
      rw [hcast] at h1
      apply hfar
      rcases le_max_iff.mp h1 with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    have hlt : D + E < 1 := lt_of_lt_of_le (not_le.mp hfar) (min_le_left _ _)
    have hst : 2 + 2 * lldF M (r / ((M : ℝ) + 1)) 1 ≤ ((M + 2 : ℕ) : ℝ) * W := by
      rw [← lld_stair M hr0]
      exact mul_le_mul_of_nonneg_left (R.active hA) (by positivity)
    have z1 : lldG1 M r ((M : ℝ) + 1) 0 0 ≤ ((M + 2 : ℕ) : ℝ) * W := by
      unfold lldG1; simp only [sub_zero, add_zero]; linarith
    have z2 : lldG2 M r ((M : ℝ) + 1) 0 0 ≤ ((M + 2 : ℕ) : ℝ) * W := by
      unfold lldG2; simp only [sub_zero, add_zero]; linarith
    rcases (by linarith : 0 ≤ D + E).eq_or_lt with h0 | h0
    · obtain rfl : D = 0 := by linarith
      obtain rfl : E = 0 := by linarith
      exact max_le z1 z2
    · obtain ⟨s, hs⟩ : ∃ s, s = D + E := ⟨_, rfl⟩
      rw [← hs] at h0 hlt
      have eD : D = s * (D / s) := by field_simp
      have eE : E = s * (E / s) := by field_simp
      have e1 : D / s + E / s = 1 := by rw [← add_div, ← hs, div_self h0.ne']
      have d0 : 0 ≤ D / s := div_nonneg hD0 h0.le
      have d1 : D / s ≤ E / s := div_le_div_of_nonneg_right hDE h0.le
      obtain ⟨f1, f2⟩ := far (D / s) (E / s) d0 (by linarith) d1 (by linarith)
        (by rw [e1]; exact min_le_left _ _)
      have g1 := lldG1_ray M (r := r) (m := (M : ℝ) + 1) (D := D / s) (E := E / s) h0.le hlt.le
      have g2 := lldG2_ray M (r := r) (m := (M : ℝ) + 1) (D := D / s) (E := E / s) h0.le hlt.le
      rw [← eD, ← eE] at g1 g2
      have hs1 : 0 ≤ 1 - s := by linarith
      refine max_le (g1.trans ?_) (g2.trans ?_)
      · linarith only [mul_le_mul_of_nonneg_left z1 hs1, mul_le_mul_of_nonneg_left f1 h0.le]
      · linarith only [mul_le_mul_of_nonneg_left z2 hs1, mul_le_mul_of_nonneg_left f2 h0.le]

end Erdos361.Paper
end
