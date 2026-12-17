module
public import Erdos361.Paper.NumBasic

@[expose] public section


/-!
# The two-prefix estimate (paper, §7, formulas (B) and (D); reused in §11)

Everything is deduced from the structure `Rows` alone.  Notation: `z = 1/(p-1)` (always given by
`hz : z * (p - 1) = 1`), `x = l 0`, `D = 1 - x`.  Prefixes are indexed by their *lengths*
(`a + 1`, `e + 1` in the paper), so that the second prefix may be empty.

* `two_prefix_split`: complementary pairs are paid by `P`, the rest are two prefixes;
* `prefix_gap` : (B), the triangular lower bound for the gaps and the upper bound for the safe layers;
* `areaF`, `areaf`: the arithmetic-progression sum `F` and its relaxation `f`, both suprema of the
  affine functions `areaLine`; `Area` collects the
  properties used of either of them (`Area.areaF`, `Area.areaf`);
* `two_prefix_core`: the two-prefix estimate with an arbitrary first estimate `U` and conditions for
  every slope `a` (used for the sparse case of §11);
* `EndD`, `two_prefix_dense`: the four endpoint inequalities (D) imply `∑ (l i + v i) ≤ p W'`;
* `EndD.lin`, `EndD.lin_z`: (D) can be interpolated along segments, so only corners need checking.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos361.Paper

open Finset

/-! ## Counting the positive terms and splitting into two prefixes -/

theorem exists_count_pos {f : ℕ → ℝ} (hf : Antitone f) (h0 : ∀ i, 0 ≤ f i) {N : ℕ}
    (hN : ∀ i, N ≤ i → f i = 0) : ∃ n ≤ N, ∀ i, 0 < f i ↔ i < n := by
  classical
  have hex : ∃ n, f n = 0 := ⟨N, hN N le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (hN N le_rfl), fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra hc
    have := hf (not_lt.mp hc)
    rw [Nat.find_spec hex] at this
    linarith
  · exact lt_of_le_of_ne (h0 i) (Ne.symm (Nat.find_min hex hi))

/-- Splitting into two prefixes.  `nI`, `nJ` are the numbers of positive `l i`, `v j`; the two
prefixes have lengths `min nI (p - nJ)` (`= a + 1`) and `min nJ (p - nI)` (`= e + 1`). -/
theorem two_prefix_split {p : ℕ} {l v : ℕ → ℝ} {P : ℝ} (hP : 0 ≤ P) {nI nJ : ℕ}
    (hl0 : ∀ i, 0 ≤ l i) (hv0 : ∀ i, 0 ≤ v i)
    (hI : ∀ i, 0 < l i ↔ i < nI) (hJ : ∀ j, 0 < v j ↔ j < nJ)
    (hpair : ∀ i j, 0 < l i → 0 < v j → p - 1 ≤ i + j → l i + v j ≤ P) :
    ∑ i ∈ range p, (l i + v i) - p * P ≤
      ∑ i ∈ range (min nI (p - nJ)), (l i - P) + ∑ j ∈ range (min nJ (p - nI)), (v j - P) := by
  have ext : ∀ (f : ℕ → ℝ) (n : ℕ), n ≤ p →
      ∑ i ∈ range n, f i = ∑ i ∈ range p, if i < n then f i else 0 := by
    intro f n hn
    rw [← sum_filter]
    congr 1
    ext i; simp; omega
  rw [ext (fun i => l i - P) _ (by omega), ext (fun i => v i - P) _ (by omega),
    ← sum_range_reflect (fun j => if j < min nJ (p - nI) then v j - P else 0) p, sum_add_distrib,
    ← sum_range_reflect v p, ← sum_add_distrib, ← sum_add_distrib]
  have e : (p : ℝ) * P = ∑ _i ∈ range p, P := by simp
  rw [e, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' : i < p := mem_range.mp hi
  by_cases h1 : i < nI
  · by_cases h2 : p - 1 - i < nJ
    · have := hpair i (p - 1 - i) ((hI i).mpr h1) ((hJ _).mpr h2) (by omega)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; linarith
    · have h3 : v (p - 1 - i) = 0 := le_antisymm (not_lt.mp fun h => h2 ((hJ _).mp h)) (hv0 _)
      rw [ite_eq_left (by omega), ite_eq_right (by omega), h3]; linarith
  · have h3 : l i = 0 := le_antisymm (not_lt.mp fun h => h1 ((hI _).mp h)) (hl0 _)
    by_cases h2 : p - 1 - i < nJ
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), h3]; linarith
    · have h4 : v (p - 1 - i) = 0 := le_antisymm (not_lt.mp fun h => h2 ((hJ _).mp h)) (hv0 _)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), h3, h4]; linarith

/-! ## The gaps: formula (B) -/

section Gap

variable {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ}

/-- `n β_{n+1} ≤ 2 ∑_{i ≤ n} β_i`. -/
theorem Rows.beta_avg (h : Rows p r W A l v β) {n : ℕ} (hn : n + 1 ≤ p - 1) :
    n * β (n + 1) ≤ 2 * ∑ i ∈ range n, β (i + 1) := by
  have h1 : ∑ _i ∈ range n, β (n + 1) ≤ ∑ i ∈ range n, (β (i + 1) + β (n - 1 - i + 1)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have := h.beta_add (i + 1) (n - 1 - i + 1) (by omega)
    rwa [show i + 1 + (n - 1 - i + 1) = n + 1 by omega] at this
  rw [sum_add_distrib, sum_range_reflect (fun i => β (i + 1)) n] at h1
  simp only [sum_const, card_range, nsmul_eq_mul] at h1
  linarith

/-- `A_n = 2m ∑_{i ≤ n} β_i / (n(n+1))` is nonincreasing (cross-multiplied). -/
theorem Rows.beta_sum_anti (h : Rows p r W A l v β) {n k : ℕ} (hnk : n ≤ k) (hk : k ≤ p - 1) :
    (∑ i ∈ range k, β (i + 1)) * (n * (n + 1)) ≤ (∑ i ∈ range n, β (i + 1)) * (k * (k + 1)) := by
  induction k, hnk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hnk ih =>
    have ih := ih (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · obtain rfl : n = 0 := by omega
      simp
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have a1 := h.beta_avg (n := k) hk
    rw [sum_range_succ]
    set S := ∑ i ∈ range k, β (i + 1)
    set s := ∑ i ∈ range n, β (i + 1)
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have a2 : (k : ℝ) * ((S + β (k + 1)) * (n * (n + 1))) ≤
        (k : ℝ) * (s * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1))) := by
      have b1 := mul_le_mul_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ n * (n + 1))
      have b2 := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
      nlinarith
    have := le_of_mul_le_mul_left a2 hk'
    push_cast
    exact this

/-- (B), for `k = a ≥ 1`: there is a slope `c = A_a` such that the gaps dominate the arithmetic
progression `c z i` in every prefix and the safe layers lie below `1 - r + c (1 - j z)`. -/
theorem Rows.gap_slope (h : Rows p r W A l v β) {z : ℝ} (hz : z * ((p : ℝ) - 1) = 1) {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ p - 1) :
    ∃ c : ℝ, (∀ n ≤ k, c * z * (n * (n + 1) / 2) ≤ ∑ i ∈ range n, β (i + 1)) ∧
      ∀ j, 0 < v j → k + j + 1 ≤ p - 1 → v j ≤ 1 - r + c * (1 - j * z) := by
  have hp2 : 2 ≤ p := h.prime.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set S := ∑ i ∈ range k, β (i + 1) with hS
  have hK : (0 : ℝ) < k * (k + 1) := by positivity
  have e1 : ((p : ℝ) - 1) * z = 1 := by linarith
  refine ⟨2 * ((p : ℝ) - 1) * (S / (k * (k + 1))), fun n hn => ?_, fun j hj hkj => ?_⟩
  · have a1 := h.beta_sum_anti hn hkp
    have e2 : 2 * ((p : ℝ) - 1) * (S / (k * (k + 1))) * z * (n * (n + 1) / 2) =
        S * (n * (n + 1)) / (k * (k + 1)) := by
      linear_combination (S / (k * (k + 1)) * (n * (n + 1))) * e1
    rw [e2, div_le_iff₀ hK]
    exact a1
  · obtain ⟨n, hn⟩ : ∃ n, n + j + 1 = p - 1 := ⟨p - 1 - j - 1, by omega⟩
    have hkn : k ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have a1 := h.beta_sum_anti hkn (by omega)
    have a2 : ∑ _i ∈ range n, (r - 1 + v j) ≤ ∑ i ∈ range n, (β (i + 1) + β (n - 1 - i + 1)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      exact h.beta_reflect (i + 1) j (n - 1 - i + 1) hj (by omega)
    rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib,
      sum_range_reflect (fun i => β (i + 1)) n] at a2
    set s := ∑ i ∈ range n, β (i + 1)
    have hnR : (n : ℝ) + j + 1 = (p : ℝ) - 1 := by
      have : ((n + j + 1 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by rw [hn]
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    have e2 : 2 * ((p : ℝ) - 1) * (S / (k * (k + 1))) * (1 - j * z) =
        2 * (S / (k * (k + 1))) * (n + 1) := by
      linear_combination (-(2 * (S / (k * (k + 1))) * j)) * e1 -
        2 * (S / (k * (k + 1))) * hnR
    rw [e2]
    have a3 : s ≤ S / (k * (k + 1)) * (n * (n + 1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK]; exact a1
    have a4 : (n : ℝ) * (r - 1 + v j) ≤ n * (2 * (S / (k * (k + 1))) * (n + 1)) := by
      calc _ ≤ 2 * s := by linarith
        _ ≤ 2 * (S / (k * (k + 1)) * (n * (n + 1))) := by linarith
        _ = _ := by ring
    have := le_of_mul_le_mul_left a4 hn0
    linarith

/-- (B) for the first prefix of length `k + 1` (so `k = a`); the second one has length `≤ k + 1`.
The slope satisfies `c ≥ r - 1`.  For `k = 0` the slope is chosen large. -/
theorem Rows.prefix_gap (h : Rows p r W A l v β) {z : ℝ} (hz : z * ((p : ℝ) - 1) = 1) {k e : ℕ}
    (hkp : k + 1 ≤ p - 1) (he : ∀ j < e, 0 < v j) (hek : e ≤ k + 1) (hke : k + e ≤ p - 1) :
    ∃ c : ℝ, r - 1 ≤ c ∧ (∀ n ≤ k, c * z * (n * (n + 1) / 2) ≤ ∑ i ∈ range n, β (i + 1)) ∧
      ∀ j < e, v j ≤ 1 - r + c * (1 - j * z) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨r, by linarith, fun n hn => ?_, fun j hj => ?_⟩
    · obtain rfl : n = 0 := by omega
      simp
    · obtain rfl : j = 0 := by omega
      have := (h.v_le_l 0).trans (h.l_le_one 0)
      simp; linarith
  · obtain ⟨c, h1, h2⟩ := h.gap_slope hz hk (by omega)
    refine ⟨c, ?_, h1, fun j hj => h2 j (he j hj) (by omega)⟩
    have := h2 0 h.v0 (by omega)
    have := h.v0
    simp at *; linarith

end Gap

/-! ## Arithmetic-progression sums -/

/-- `F(a,b) = z ∑_{i=1}^{N} (b - i z a)₊`. -/
def areaF (N : ℕ) (z a b : ℝ) : ℝ := z * ∑ i ∈ range N, max 0 (b - ((i : ℝ) + 1) * z * a)

/-- `f(a,b) = (b - z a / 2)₊² / (2a)`. -/
def areaf (z a b : ℝ) : ℝ := (max 0 (b - z * a / 2)) ^ 2 / (2 * a)

theorem sum_progression (b c : ℝ) (k : ℕ) :
    ∑ i ∈ range k, (b - ((i : ℝ) + 1) * c) = k * b - k * (k + 1) / 2 * c := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_le_areaF {N n : ℕ} (hn : n ≤ N) {z : ℝ} (hz : 0 ≤ z) (a b : ℝ) :
    z * ∑ i ∈ range n, (b - ((i : ℝ) + 1) * z * a) ≤ areaF N z a b := by
  refine mul_le_mul_of_nonneg_left ?_ hz
  exact (sum_le_sum fun _ _ => le_max_right _ _).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ _ _ => le_max_left _ _)

theorem areaF_nonneg {N : ℕ} {z : ℝ} (hz : 0 ≤ z) (a b : ℝ) : 0 ≤ areaF N z a b :=
  mul_nonneg hz (sum_nonneg fun _ _ => le_max_left _ _)

theorem areaF_mono_right {N : ℕ} {z : ℝ} (hz : 0 ≤ z) (a : ℝ) {b b' : ℝ} (h : b ≤ b') :
    areaF N z a b ≤ areaF N z a b' :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => max_le_max le_rfl (by linarith)) hz

theorem exists_sum_pos_part (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    ∃ k ≤ N, ∑ i ∈ range N, max 0 (b - ((i : ℝ) + 1) * c) =
      ∑ i ∈ range k, (b - ((i : ℝ) + 1) * c) := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ N ih =>
    rcases le_total (b - ((N : ℝ) + 1) * c) 0 with h | h
    · obtain ⟨k, hk, e⟩ := ih
      exact ⟨k, by omega, by rw [sum_range_succ, e, max_eq_left h, add_zero]⟩
    · refine ⟨N + 1, le_rfl, sum_congr rfl fun i hi => max_eq_right ?_⟩
      have : (i : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
      nlinarith

/-- The affine functions `ℓ_σ(a,b) = σ b - a σ (σ + z)/2`, `σ ≥ 0`.  `f` is their supremum, and `F` the
maximum over `σ ∈ {0, z, …, N z}`. -/
def areaLine (z σ a b : ℝ) : ℝ := σ * b - a * σ * (σ + z) / 2

theorem areaLine_le_areaF {N n : ℕ} (hn : n ≤ N) {z : ℝ} (hz : 0 ≤ z) (a b : ℝ) :
    areaLine z (n * z) a b ≤ areaF N z a b := by
  refine le_trans (le_of_eq ?_) (sum_le_areaF hn hz a b)
  have e := sum_progression b (z * a) n
  simp only [← mul_assoc] at e
  rw [e]; unfold areaLine; ring

theorem exists_areaF_line {N : ℕ} {z a : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (b : ℝ) :
    ∃ n ≤ N, areaF N z a b = areaLine z (n * z) a b := by
  obtain ⟨k, hk, e⟩ := exists_sum_pos_part b (mul_nonneg hz ha) N
  refine ⟨k, hk, ?_⟩
  have e2 := sum_progression b (z * a) k
  simp only [← mul_assoc] at e e2
  unfold areaF areaLine
  rw [e, e2]; ring

theorem areaLine_le_areaf {z σ a : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) (b : ℝ) :
    areaLine z σ a b ≤ areaf z a b := by
  unfold areaLine areaf
  rw [le_div_iff₀ (by linarith)]
  set M := max 0 (b - z * a / 2) with hM
  have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (b - z * a / 2)) (mul_nonneg hσ ha.le)
  nlinarith [sq_nonneg (M - σ * a)]

theorem exists_areaf_line (z : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ σ, 0 ≤ σ ∧ areaf z a b = areaLine z σ a b := by
  set M := max 0 (b - z * a / 2) with hM
  have h0 : 0 ≤ M := le_max_left _ _
  have h1 : M * M = M * (b - z * a / 2) := by
    rcases max_choice 0 (b - z * a / 2) with h | h
    · rw [hM, h]; ring
    · rw [hM, h]
  refine ⟨M / a, by positivity, ?_⟩
  unfold areaLine areaf
  rw [← hM]
  field_simp
  linear_combination 2 * h1

/-- `F ≤ f`. -/
theorem areaF_le_areaf {N : ℕ} {z a : ℝ} (hz : 0 ≤ z) (ha : 0 < a) (b : ℝ) :
    areaF N z a b ≤ areaf z a b := by
  obtain ⟨n, -, e⟩ := exists_areaF_line (N := N) hz ha.le b
  rw [e]
  exact areaLine_le_areaf (by positivity) ha b

theorem areaLine_anti {z σ a a' : ℝ} (hz : 0 ≤ z) (hσ : 0 ≤ σ) (h : a ≤ a') (b : ℝ) :
    areaLine z σ a' b ≤ areaLine z σ a b := by
  have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ σ * (σ + z) / 2)
  unfold areaLine; linarith

/-- The trapezoid estimate `w²/(2a) ≤ F(a,w) + z w / 2`. -/
theorem trapezoid {N : ℕ} {z a w : ℝ} (hz : 0 < z) (ha : 0 < a) (hw : 0 ≤ w)
    (hN : w ≤ N * z * a) : w ^ 2 / (2 * a) ≤ areaF N z a w + z * w / 2 := by
  have hza : 0 < z * a := mul_pos hz ha
  set k := ⌊w / (z * a)⌋₊ with hk
  have h1 : (k : ℝ) * (z * a) ≤ w := (le_div_iff₀ hza).mp (Nat.floor_le (by positivity))
  have h2 : w ≤ ((k : ℝ) + 1) * (z * a) := ((div_lt_iff₀ hza).mp (Nat.lt_floor_add_one _)).le
  have hkN : k ≤ N := Nat.floor_le_of_le ((div_le_iff₀ hza).mpr (by linarith))
  refine le_trans ?_ (add_le_add_left (sum_le_areaF hkN hz.le a w) _)
  have e2 := sum_progression w (z * a) k
  simp only [← mul_assoc] at e2
  rw [e2, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem tangent_le {a w : ℝ} (ha : 0 < a) (t : ℝ) : t * w - a * t ^ 2 / 2 ≤ w ^ 2 / (2 * a) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (w - a * t)]

theorem posPart_lin {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (a b : ℝ) :
    max 0 ((1 - s) * a + s * b) ≤ (1 - s) * max 0 a + s * max 0 b := by
  have h1' : 0 ≤ 1 - s := by linarith
  refine max_le (by positivity) ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1')
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)

private theorem convex_pos {s a0 a1 : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha0 : 0 < a0) (ha1 : 0 < a1) :
    0 < (1 - s) * a0 + s * a1 := by
  rcases h0.eq_or_lt with rfl | h
  · simpa using ha0
  · have := mul_pos h ha1; have := mul_nonneg (sub_nonneg.mpr h1) ha0.le; linarith

/-- The properties of `B = F` or `B = f` used in the two-prefix estimate. -/
structure Area (N : ℕ) (z : ℝ) (B : ℝ → ℝ → ℝ) : Prop where
  ge : ∀ a b, 0 < a → areaF N z a b ≤ B a b
  zero : ∀ a b, 0 < a → b ≤ 0 → B a b = 0
  anti : ∀ a a' b, 0 < a → a ≤ a' → B a' b ≤ B a b
  lin : ∀ s a0 a1 b0 b1, 0 ≤ s → s ≤ 1 → 0 < a0 → 0 < a1 →
    B ((1 - s) * a0 + s * a1) ((1 - s) * b0 + s * b1) ≤ (1 - s) * B a0 b0 + s * B a1 b1

theorem Area.areaF (N : ℕ) {z : ℝ} (hz : 0 ≤ z) : Area N z (areaF N z) where
  ge _ _ _ := le_rfl
  zero a b ha hb := by
    unfold Paper.areaF
    rw [sum_eq_zero fun i _ => max_eq_left ?_, mul_zero]
    have : 0 ≤ ((i : ℝ) + 1) * z * a := by positivity
    linarith
  anti a a' b ha h := by
    obtain ⟨n, hn, e⟩ := exists_areaF_line (N := N) hz (ha.le.trans h) b
    rw [e]
    exact (areaLine_anti hz (by positivity) h b).trans (areaLine_le_areaF hn hz a b)
  lin s a0 a1 b0 b1 h0 h1 ha0 ha1 := by
    obtain ⟨n, hn, e⟩ := exists_areaF_line (N := N) hz (convex_pos h0 h1 ha0 ha1).le
      ((1 - s) * b0 + s * b1)
    have e0 := mul_le_mul_of_nonneg_left (areaLine_le_areaF hn hz a0 b0) (sub_nonneg.mpr h1)
    have e1 := mul_le_mul_of_nonneg_left (areaLine_le_areaF hn hz a1 b1) h0
    rw [e]
    refine le_trans (le_of_eq ?_) (add_le_add e0 e1)
    unfold areaLine; ring

theorem Area.areaf (N : ℕ) {z : ℝ} (hz : 0 ≤ z) : Area N z (areaf z) where
  ge _ b ha := areaF_le_areaf hz ha b
  zero a b ha hb := by
    have : 0 ≤ z * a / 2 := by positivity
    unfold Paper.areaf
    rw [max_eq_left (by linarith)]; simp
  anti a a' b ha h := by
    obtain ⟨σ, hσ, e⟩ := exists_areaf_line z (ha.trans_le h) b
    rw [e]
    exact (areaLine_anti hz hσ h b).trans (areaLine_le_areaf hσ ha b)
  lin s a0 a1 b0 b1 h0 h1 ha0 ha1 := by
    obtain ⟨σ, hσ, e⟩ := exists_areaf_line z (convex_pos h0 h1 ha0 ha1) ((1 - s) * b0 + s * b1)
    have e0 := mul_le_mul_of_nonneg_left (areaLine_le_areaf (z := z) hσ ha0 b0) (sub_nonneg.mpr h1)
    have e1 := mul_le_mul_of_nonneg_left (areaLine_le_areaf (z := z) hσ ha1 b1) h0
    rw [e]
    refine le_trans (le_of_eq ?_) (add_le_add e0 e1)
    unfold areaLine; ring

theorem Area.nonneg {N : ℕ} {z : ℝ} {B : ℝ → ℝ → ℝ} (hB : Area N z B) (hz : 0 ≤ z) {a : ℝ}
    (ha : 0 < a) (b : ℝ) : 0 ≤ B a b := (areaF_nonneg hz a b).trans (hB.ge a b ha)

/-! ## Estimates for the second prefix -/

/-- Second prefix for `r - 1 ≤ c ≤ r - 1 + y`. -/
theorem second_left {N e : ℕ} (he : e ≤ N) {z c r P : ℝ} {v : ℕ → ℝ} (hz : 0 ≤ z)
    (hv : ∀ j < e, v j ≤ 1 - r + c * (1 - j * z)) :
    z * ∑ j ∈ range e, (v j - P) ≤ z * max 0 (1 - r + c - P) + areaF N z c (1 - r + c - P) := by
  have hF := areaF_nonneg (N := N) hz c (1 - r + c - P)
  rcases e with _ | e
  · have : 0 ≤ z * max 0 (1 - r + c - P) := mul_nonneg hz (le_max_left _ _)
    simp; linarith
  rw [sum_range_succ']
  have h0 := hv 0 (by omega)
  have h1 : ∑ j ∈ range e, (v (j + 1) - P) ≤
      ∑ i ∈ range e, (1 - r + c - P - ((i : ℝ) + 1) * z * c) := by
    refine sum_le_sum fun i hi => ?_
    have := hv (i + 1) (by have := mem_range.mp hi; omega)
    push_cast at this; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hz
  have h3 := sum_le_areaF (by omega : e ≤ N) hz c (1 - r + c - P)
  have h4 : z * (v 0 - P) ≤ z * max 0 (1 - r + c - P) :=
    mul_le_mul_of_nonneg_left (le_trans (by simp at h0; linarith) (le_max_right _ _)) hz
  rw [mul_add]; linarith

/-- Second prefix for `c ≥ r - 1 + y`: the cap `v j ≤ y` is deducted as well. -/
theorem second_mid {N e : ℕ} (he : e ≤ N) {z c r P y : ℝ} {v : ℕ → ℝ} (hz : 0 ≤ z)
    (hv : ∀ j < e, v j ≤ 1 - r + c * (1 - j * z)) (hy : ∀ j < e, v j ≤ y) (hPy : P ≤ y) :
    z * ∑ j ∈ range e, (v j - P) ≤
      z * (y - P) + areaF N z c (1 - r + c - P) - areaF N z c (1 - r + c - y) := by
  set b := 1 - r + c - P with hb
  set w := 1 - r + c - y with hw
  have hterm : ∀ i : ℕ, 0 ≤ max 0 (b - ((i : ℝ) + 1) * z * c) - max 0 (w - ((i : ℝ) + 1) * z * c) :=
    fun i => sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  have hFF : areaF N z c b - areaF N z c w =
      z * ∑ i ∈ range N, (max 0 (b - ((i : ℝ) + 1) * z * c) - max 0 (w - ((i : ℝ) + 1) * z * c)) := by
    unfold areaF; rw [sum_sub_distrib]; ring
  have h0 : 0 ≤ z * (y - P) := mul_nonneg hz (by linarith)
  rcases e with _ | e
  · have : 0 ≤ areaF N z c b - areaF N z c w := by
      rw [hFF]; exact mul_nonneg hz (sum_nonneg fun i _ => hterm i)
    simp; linarith
  rw [sum_range_succ', mul_add]
  have h1 : z * (v 0 - P) ≤ z * (y - P) :=
    mul_le_mul_of_nonneg_left (by linarith [hy 0 (by omega)]) hz
  have h2 : z * ∑ j ∈ range e, (v (j + 1) - P) ≤ areaF N z c b - areaF N z c w := by
    rw [hFF]
    refine mul_le_mul_of_nonneg_left ?_ hz
    refine (sum_le_sum fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : e ≤ N)) fun i _ _ => hterm i)
    have hi' := mem_range.mp hi
    have a1 := hv (i + 1) (by omega)
    have a2 := hy (i + 1) (by omega)
    push_cast at a1
    have a3 : b - ((i : ℝ) + 1) * z * c ≤ max 0 (b - ((i : ℝ) + 1) * z * c) := le_max_right _ _
    rcases le_total (w - ((i : ℝ) + 1) * z * c) 0 with h | h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; linarith
  linarith

/-! ## The two-prefix estimate -/

section Core

variable {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ}

/-- The two-prefix estimate, with an arbitrary first estimate `U` (hypothesis `hU`), for a slope `c`
in each of the three ranges `c ≥ H`, `r - 1 ≤ c ≤ r - 1 + y`, `r - 1 + y ≤ c ≤ H`. -/
theorem two_prefix_core (h : Rows p r W A l v β) (hp : 3 ≤ p) {z P y Q H : ℝ} (U : ℝ → ℝ)
    (hz : z * ((p : ℝ) - 1) = 1) (hP : 0 ≤ P) (hPy : P ≤ y) (hy : v 0 ≤ y)
    (hpair : ∀ i j, 0 < l i → 0 < v j → p - 1 ≤ i + j → l i + v j ≤ P)
    (hU : ∀ (c : ℝ) (n : ℕ), r - 1 ≤ c → n + 1 ≤ p - 1 → (∀ i ≤ n, 0 < l i) →
      (∀ k ≤ n, c * z * (k * (k + 1) / 2) ≤ ∑ i ∈ range k, β (i + 1)) →
      z * ∑ i ∈ range (n + 1), (l i - P) ≤ U c)
    (h1 : ∀ c, r - 1 ≤ c → H ≤ c → 2 * U c + z * (y - l 0) ≤ Q)
    (h2 : ∀ c, r - 1 ≤ c → c ≤ r - 1 + y →
      U c + z * max 0 (1 - r + c - P) + areaF (p - 1) z c (1 - r + c - P) ≤ Q)
    (h3 : ∀ c, r - 1 + y ≤ c → c ≤ H → U c + z * (y - P) + areaF (p - 1) z c (1 - r + c - P) -
      areaF (p - 1) z c (1 - r + c - y) ≤ Q) :
    z * (∑ i ∈ range p, (l i + v i) - p * P) ≤ Q := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hz0 : 0 < z := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hp1.le
    linarith
  obtain ⟨nI, hIp, hI⟩ := exists_count_pos h.l_anti h.l_nonneg h.l_zero
  obtain ⟨nJ, hJp, hJ⟩ := exists_count_pos h.v_anti h.v_nonneg h.v_top
  have hJ1 : 0 < nJ := (hJ 0).mp h.v0
  have hJI : nJ ≤ nI := by
    by_contra hc
    have a1 := (hJ nI).mpr (by omega)
    exact absurd ((hI nI).mp (a1.trans_le (h.v_le_l _))) (lt_irrefl _)
  have hsplit := two_prefix_split hP h.l_nonneg h.v_nonneg hI hJ hpair
  obtain ⟨k, hk⟩ : ∃ k, min nI (p - nJ) = k + 1 := ⟨min nI (p - nJ) - 1, by omega⟩
  set e := min nJ (p - nI) with he
  rw [hk] at hsplit
  have hek : e ≤ k + 1 := by omega
  have hl : ∀ i ≤ k, 0 < l i := fun i hi => (hI i).mpr (by omega)
  have hvp : ∀ j < e, 0 < v j := fun j hj => (hJ j).mpr (by omega)
  obtain ⟨c, hc, hc1, hc2⟩ := h.prefix_gap hz (k := k) (e := e) (by omega) hvp hek (by omega)
  have hU1 := hU c k hc (by omega) hl hc1
  have hvy : ∀ j < e, v j ≤ y := fun j _ => (h.v_anti (Nat.zero_le j)).trans hy
  have hbound : z * (∑ i ∈ range p, (l i + v i) - p * P) ≤
      z * ∑ i ∈ range (k + 1), (l i - P) + z * ∑ j ∈ range e, (v j - P) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsplit hz0.le
  refine hbound.trans ?_
  rcases le_total H c with hHc | hHc
  · refine le_trans ?_ (h1 c hc hHc)
    have key : z * ∑ j ∈ range e, (v j - P) ≤ U c + z * (y - l 0) := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · have a1 := hU c 0 hc (by omega) (fun i hi => hl i (by omega)) (fun n hn => hc1 n (by omega))
        have a2 : 0 ≤ z * (y - P) := mul_nonneg hz0.le (by linarith)
        rw [h0]; simp at a1 ⊢; linarith
      · obtain ⟨n, hn⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
        have a1 := hU c n hc (by omega) (fun i hi => hl i (by omega)) (fun n hn => hc1 n (by omega))
        rw [hn]
        rw [sum_range_succ', mul_add] at a1 ⊢
        have a2 : z * ∑ j ∈ range n, (v (j + 1) - P) ≤ z * ∑ j ∈ range n, (l (j + 1) - P) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => by linarith [h.v_le_l (j + 1)]) hz0.le
        have a3 : z * (v 0 - P) ≤ z * (y - P) := mul_le_mul_of_nonneg_left (by linarith) hz0.le
        linarith
    linarith
  · rcases le_total c (r - 1 + y) with hcy | hcy
    · have := second_left (N := p - 1) (P := P) (by omega) hz0.le hc2
      linarith [h2 c hc hcy]
    · have := second_mid (N := p - 1) (P := P) (by omega) hz0.le hc2 hvy hPy
      linarith [h3 c hcy hHc]

/-- First estimate in the dense case: `z ∑_{i ≤ n} (l i - P) ≤ U(c)` with
`U(c) = z(x-P) + (B(θc, x-(1-θ)D) + B(c, 2-x-2P))/2`. -/
def areaU (B : ℝ → ℝ → ℝ) (z x P θ c : ℝ) : ℝ :=
  z * (x - P) + (B (θ * c) (x - (1 - θ) * (1 - x)) + B c (2 - x - 2 * P)) / 2

theorem dense_layer (h : Rows p r W A l v β) (hx : 1 / 2 ≤ l 0) {i : ℕ} (hi : 0 < l i) :
    2 * l i ≤ max 0 (l 0 - max (1 - l 0) (β i)) + (2 - l 0 - max (1 - l 0) (β i)) := by
  have h1 := h.beta_le i hi
  have hx1 := h.l_le_one 0
  have hix := h.l_anti (Nat.zero_le i)
  rw [Num.phi_two (by linarith) (by linarith), max_eq_right (by linarith [h.l_le_one i])] at h1
  have g0 : 0 ≤ max 0 (l 0 - max (1 - l 0) (β i)) := le_max_left _ _
  have g1 : l 0 - max (1 - l 0) (β i) ≤ max 0 (l 0 - max (1 - l 0) (β i)) := le_max_right _ _
  rcases le_total (1 - l i - l 0) 0 with h3 | h3
  · rw [max_eq_left h3] at h1
    have : max (1 - l 0) (β i) ≤ 1 - l i := max_le (by linarith) (by linarith)
    linarith
  · rw [max_eq_right h3] at h1
    have : max (1 - l 0) (β i) ≤ 2 - l 0 - 2 * l i := max_le (by linarith) (by linarith)
    linarith

theorem dense_first (h : Rows p r W A l v β) (hx : 1 / 2 ≤ l 0) {z P θ c : ℝ} {B : ℝ → ℝ → ℝ}
    (hz : 0 ≤ z) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : Area (p - 1) z B) (hc : 0 < c) {n : ℕ}
    (hn : n + 1 ≤ p - 1) (hl : ∀ i ≤ n, 0 < l i)
    (hβ : ∀ k ≤ n, c * z * (k * (k + 1) / 2) ≤ ∑ i ∈ range k, β (i + 1)) :
    z * ∑ i ∈ range (n + 1), (l i - P) ≤ areaU B z (l 0) P θ c := by
  have hx1 := h.l_le_one 0
  set b : ℕ → ℝ := fun i => max (1 - l 0) (β (i + 1)) with hb
  have hbm : Monotone b := fun i j hij => max_le_max le_rfl (h.beta_mono (by omega))
  -- a monotone sequence: the positive part is a prefix
  have hpos : ∀ N : ℕ, ∃ k ≤ N, ∑ i ∈ range N, max 0 (l 0 - b i) = ∑ i ∈ range k, (l 0 - b i) := by
    intro N
    induction N with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ N ih =>
      rcases le_total (l 0 - b N) 0 with h' | h'
      · obtain ⟨k, hk, e⟩ := ih
        exact ⟨k, by omega, by rw [sum_range_succ, e, max_eq_left h', add_zero]⟩
      · refine ⟨N + 1, le_rfl, sum_congr rfl fun i hi => max_eq_right ?_⟩
        have := hbm (Nat.lt_succ_iff.mp (mem_range.mp hi))
        linarith
  obtain ⟨k, hk, ek⟩ := hpos n
  have s1 : ∑ i ∈ range k, (l 0 - b i) ≤
      ∑ i ∈ range k, (l 0 - (1 - θ) * (1 - l 0) - ((i : ℝ) + 1) * z * (θ * c)) := by
    have e1 := sum_progression (l 0 - (1 - θ) * (1 - l 0)) (z * (θ * c)) k
    simp only [← mul_assoc] at e1 ⊢
    rw [e1, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    have a1 : (k : ℝ) * (1 - l 0) ≤ ∑ i ∈ range k, b i := by
      have : ∑ _i ∈ range k, (1 - l 0) ≤ ∑ i ∈ range k, b i := sum_le_sum fun i _ => le_max_left _ _
      rwa [sum_const, card_range, nsmul_eq_mul] at this
    have a2 : c * z * (k * (k + 1) / 2) ≤ ∑ i ∈ range k, b i :=
      (hβ k hk).trans (sum_le_sum fun i _ => le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1 - θ),
      mul_le_mul_of_nonneg_left a2 hθ.le]
  have s2 : ∑ i ∈ range n, (2 - l 0 - 2 * P - b i) ≤
      ∑ i ∈ range n, (2 - l 0 - 2 * P - ((i : ℝ) + 1) * z * c) := by
    have e1 := sum_progression (2 - l 0 - 2 * P) (z * c) n
    simp only [← mul_assoc] at e1
    rw [e1, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    have a2 : c * z * (n * (n + 1) / 2) ≤ ∑ i ∈ range n, b i :=
      (hβ n le_rfl).trans (sum_le_sum fun i _ => le_max_right _ _)
    nlinarith
  have t1 := (mul_le_mul_of_nonneg_left s1 hz).trans
    ((sum_le_areaF (by omega : k ≤ p - 1) hz (θ * c) _).trans (hB.ge _ _ (mul_pos hθ hc)))
  have t2 := (mul_le_mul_of_nonneg_left s2 hz).trans
    ((sum_le_areaF (by omega : n ≤ p - 1) hz c _).trans (hB.ge _ _ hc))
  have s3 : 2 * ∑ i ∈ range n, (l (i + 1) - P) ≤
      ∑ i ∈ range k, (l 0 - b i) + ∑ i ∈ range n, (2 - l 0 - 2 * P - b i) := by
    rw [← ek, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := dense_layer h hx (hl (i + 1) (by have := mem_range.mp hi; omega))
    simp only [hb]; linarith
  have s4 := mul_le_mul_of_nonneg_left s3 hz
  rw [sum_range_succ', areaU, mul_add]
  rw [mul_add] at s4
  linarith

/-! ## The endpoint inequalities (D) -/

/-- `M(c) = z(y-P) + B(c, 1-r+c-P) + (0 or c t²/2 - (t - z/2)(1-r+c-y))`. -/
def areaM (B : ℝ → ℝ → ℝ) (z r y P t c : ℝ) : ℝ :=
  z * (y - P) + B c (1 - r + c - P) +
    if t = 0 then 0 else c * t ^ 2 / 2 - (t - z / 2) * (1 - r + c - y)

/-- The four endpoint inequalities (D), `Q = (1+z)(W-P)`, `A₀ = r - 1 + y`. -/
structure EndD (B : ℝ → ℝ → ℝ) (z r x y P W θ H t : ℝ) : Prop where
  far : 2 * areaU B z x P θ H + z * (y - x) ≤ (1 + z) * (W - P)
  left : areaU B z x P θ (r - 1) ≤ (1 + z) * (W - P)
  mid : areaU B z x P θ (r - 1 + y) + areaM B z r y P t (r - 1 + y) ≤ (1 + z) * (W - P)
  right : areaU B z x P θ H + areaM B z r y P t H ≤ (1 + z) * (W - P)

theorem exists_lin {a a0 a1 : ℝ} (h0 : a0 ≤ a) (h1 : a ≤ a1) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ a = (1 - s) * a0 + s * a1 := by
  rcases h0.eq_or_lt with rfl | h
  · exact ⟨0, le_rfl, zero_le_one, by ring⟩
  · have hd : 0 < a1 - a0 := by linarith
    refine ⟨(a - a0) / (a1 - a0), by apply div_nonneg <;> linarith,
      (div_le_one hd).mpr (by linarith), ?_⟩
    field_simp; ring

theorem lin_pos {s a b : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - s) * a + s * b := by
  rcases h0.eq_or_lt with rfl | h
  · simpa using ha
  · have := mul_pos h hb; have := mul_nonneg (by linarith : 0 ≤ 1 - s) ha.le; linarith

theorem lin_le {s a b Q : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : a ≤ Q) (hb : b ≤ Q) :
    (1 - s) * a + s * b ≤ Q := by
  nlinarith [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 - s), mul_le_mul_of_nonneg_left hb h0]

variable {N : ℕ} {z θ t : ℝ} {B : ℝ → ℝ → ℝ}

theorem areaU_lin (hB : Area N z B) (hθ : 0 < θ) {s x0 x1 P0 P1 c0 c1 : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) (hc0 : 0 < c0) (hc1 : 0 < c1) :
    areaU B z ((1 - s) * x0 + s * x1) ((1 - s) * P0 + s * P1) θ ((1 - s) * c0 + s * c1) ≤
      (1 - s) * areaU B z x0 P0 θ c0 + s * areaU B z x1 P1 θ c1 := by
  have a1 := hB.lin s (θ * c0) (θ * c1) (x0 - (1 - θ) * (1 - x0)) (x1 - (1 - θ) * (1 - x1)) h0 h1
    (mul_pos hθ hc0) (mul_pos hθ hc1)
  have a2 := hB.lin s c0 c1 (2 - x0 - 2 * P0) (2 - x1 - 2 * P1) h0 h1 hc0 hc1
  unfold areaU
  rw [show θ * ((1 - s) * c0 + s * c1) = (1 - s) * (θ * c0) + s * (θ * c1) by ring,
    show (1 - s) * x0 + s * x1 - (1 - θ) * (1 - ((1 - s) * x0 + s * x1)) =
      (1 - s) * (x0 - (1 - θ) * (1 - x0)) + s * (x1 - (1 - θ) * (1 - x1)) by ring,
    show 2 - ((1 - s) * x0 + s * x1) - 2 * ((1 - s) * P0 + s * P1) =
      (1 - s) * (2 - x0 - 2 * P0) + s * (2 - x1 - 2 * P1) by ring]
  linarith

theorem areaM_lin (hB : Area N z B) {s r0 r1 y0 y1 P0 P1 c0 c1 : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) (hc0 : 0 < c0) (hc1 : 0 < c1) :
    areaM B z ((1 - s) * r0 + s * r1) ((1 - s) * y0 + s * y1) ((1 - s) * P0 + s * P1) t
        ((1 - s) * c0 + s * c1) ≤
      (1 - s) * areaM B z r0 y0 P0 t c0 + s * areaM B z r1 y1 P1 t c1 := by
  have a1 := hB.lin s c0 c1 (1 - r0 + c0 - P0) (1 - r1 + c1 - P1) h0 h1 hc0 hc1
  unfold areaM
  rw [show 1 - ((1 - s) * r0 + s * r1) + ((1 - s) * c0 + s * c1) - ((1 - s) * P0 + s * P1) =
      (1 - s) * (1 - r0 + c0 - P0) + s * (1 - r1 + c1 - P1) by ring]
  split_ifs <;> linarith

/-- (D) can be interpolated along a segment on which `r, x, y, P, W, H` are affine
(`z, θ, t` fixed). -/
theorem EndD.lin (hB : Area N z B) (hθ : 0 < θ) {s r0 r1 x0 x1 y0 y1 P0 P1 W0 W1 H0 H1 : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (hr0 : 1 < r0) (hr1 : 1 < r1) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (hH0 : 0 < H0) (hH1 : 0 < H1)
    (e0 : EndD B z r0 x0 y0 P0 W0 θ H0 t) (e1 : EndD B z r1 x1 y1 P1 W1 θ H1 t) :
    EndD B z ((1 - s) * r0 + s * r1) ((1 - s) * x0 + s * x1) ((1 - s) * y0 + s * y1)
      ((1 - s) * P0 + s * P1) ((1 - s) * W0 + s * W1) θ ((1 - s) * H0 + s * H1) t := by
  have h1' : 0 ≤ 1 - s := by linarith
  have eA : (1 - s) * r0 + s * r1 - 1 = (1 - s) * (r0 - 1) + s * (r1 - 1) := by ring
  have eB : (1 - s) * (r0 - 1) + s * (r1 - 1) + ((1 - s) * y0 + s * y1) =
    (1 - s) * (r0 - 1 + y0) + s * (r1 - 1 + y1) := by ring
  constructor
  · have a := areaU_lin hB hθ (x0 := x0) (x1 := x1) (P0 := P0) (P1 := P1) h0 h1 hH0 hH1
    linarith [mul_le_mul_of_nonneg_left e0.far h1', mul_le_mul_of_nonneg_left e1.far h0]
  · have a := areaU_lin hB hθ (x0 := x0) (x1 := x1) (P0 := P0) (P1 := P1) h0 h1
      (by linarith : 0 < r0 - 1) (by linarith : 0 < r1 - 1)
    rw [eA]
    linarith [mul_le_mul_of_nonneg_left e0.left h1', mul_le_mul_of_nonneg_left e1.left h0]
  · have a := areaU_lin hB hθ (x0 := x0) (x1 := x1) (P0 := P0) (P1 := P1) h0 h1
      (by linarith : 0 < r0 - 1 + y0) (by linarith : 0 < r1 - 1 + y1)
    have b := areaM_lin hB (t := t) (r0 := r0) (r1 := r1) (y0 := y0) (y1 := y1) (P0 := P0)
      (P1 := P1) h0 h1 (by linarith : 0 < r0 - 1 + y0) (by linarith : 0 < r1 - 1 + y1)
    rw [eA, eB]
    linarith [mul_le_mul_of_nonneg_left e0.mid h1', mul_le_mul_of_nonneg_left e1.mid h0]
  · have a := areaU_lin hB hθ (x0 := x0) (x1 := x1) (P0 := P0) (P1 := P1) h0 h1 hH0 hH1
    have b := areaM_lin hB (t := t) (r0 := r0) (r1 := r1) (y0 := y0) (y1 := y1) (P0 := P0)
      (P1 := P1) h0 h1 hH0 hH1
    linarith [mul_le_mul_of_nonneg_left e0.right h1', mul_le_mul_of_nonneg_left e1.right h0]

/-- `B = f` may be replaced by the smaller `B = F` in (D). -/
theorem EndD.of_areaf {r x y P W H : ℝ} (hz : 0 ≤ z) (hθ : 0 < θ) (hr : 1 < r) (hy : 0 ≤ y)
    (hH : 0 < H) (h : EndD (areaf z) z r x y P W θ H t) :
    EndD (areaF N z) z r x y P W θ H t := by
  have u : ∀ c, 0 < c → areaU (areaF N z) z x P θ c ≤ areaU (areaf z) z x P θ c := fun c hc => by
    have a1 := areaF_le_areaf (N := N) hz (mul_pos hθ hc) (x - (1 - θ) * (1 - x))
    have a2 := areaF_le_areaf (N := N) hz hc (2 - x - 2 * P)
    unfold areaU; linarith
  have m : ∀ c, 0 < c → areaM (areaF N z) z r y P t c ≤ areaM (areaf z) z r y P t c := fun c hc => by
    have a1 := areaF_le_areaf (N := N) hz hc (1 - r + c - P)
    unfold areaM; linarith
  exact ⟨by linarith [u H hH, h.far], by linarith [u (r - 1) (by linarith), h.left],
    by linarith [u (r - 1 + y) (by linarith), m (r - 1 + y) (by linarith), h.mid],
    by linarith [u H hH, m H hH, h.right]⟩

theorem areaf_lin_z {s z0 z1 a : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : 0 < a) (b : ℝ) :
    areaf ((1 - s) * z0 + s * z1) a b ≤ (1 - s) * areaf z0 a b + s * areaf z1 a b := by
  obtain ⟨σ, hσ, e⟩ := exists_areaf_line ((1 - s) * z0 + s * z1) ha b
  have e0 := mul_le_mul_of_nonneg_left (areaLine_le_areaf (z := z0) hσ ha b) (sub_nonneg.mpr h1)
  have e1 := mul_le_mul_of_nonneg_left (areaLine_le_areaf (z := z1) hσ ha b) h0
  rw [e]
  refine le_trans (le_of_eq ?_) (add_le_add e0 e1)
  unfold areaLine; ring

/-- For `B = f`, (D) can also be interpolated in `z`. -/
theorem EndD.lin_z {s z0 z1 r x y P W H : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hθ : 0 < θ) (hr : 1 < r)
    (hy : 0 ≤ y) (hH : 0 < H) (e0 : EndD (areaf z0) z0 r x y P W θ H t)
    (e1 : EndD (areaf z1) z1 r x y P W θ H t) :
    EndD (areaf ((1 - s) * z0 + s * z1)) ((1 - s) * z0 + s * z1) r x y P W θ H t := by
  have h1' : 0 ≤ 1 - s := by linarith
  have u : ∀ c, 0 < c → areaU (areaf ((1 - s) * z0 + s * z1)) ((1 - s) * z0 + s * z1) x P θ c ≤
      (1 - s) * areaU (areaf z0) z0 x P θ c + s * areaU (areaf z1) z1 x P θ c := fun c hc => by
    have a1 := areaf_lin_z (z0 := z0) (z1 := z1) h0 h1 (mul_pos hθ hc) (x - (1 - θ) * (1 - x))
    have a2 := areaf_lin_z (z0 := z0) (z1 := z1) h0 h1 hc (2 - x - 2 * P)
    unfold areaU; linarith
  have m : ∀ c, 0 < c → areaM (areaf ((1 - s) * z0 + s * z1)) ((1 - s) * z0 + s * z1) r y P t c ≤
      (1 - s) * areaM (areaf z0) z0 r y P t c + s * areaM (areaf z1) z1 r y P t c := fun c hc => by
    have a1 := areaf_lin_z (z0 := z0) (z1 := z1) h0 h1 hc (1 - r + c - P)
    unfold areaM; split_ifs <;> linarith
  constructor
  · linarith [u H hH, mul_le_mul_of_nonneg_left e0.far h1', mul_le_mul_of_nonneg_left e1.far h0]
  · linarith [u (r - 1) (by linarith), mul_le_mul_of_nonneg_left e0.left h1',
      mul_le_mul_of_nonneg_left e1.left h0]
  · linarith [u (r - 1 + y) (by linarith), m (r - 1 + y) (by linarith),
      mul_le_mul_of_nonneg_left e0.mid h1', mul_le_mul_of_nonneg_left e1.mid h0]
  · linarith [u H hH, m H hH, mul_le_mul_of_nonneg_left e0.right h1',
      mul_le_mul_of_nonneg_left e1.right h0]

/-- **(D) implies the count**, for `x = l 0 ≥ 1/2`.  `W'` need not be the budget `W` of `Rows`. -/
theorem two_prefix_dense (h : Rows p r W A l v β) (hp : 3 ≤ p) (hx : 1 / 2 ≤ l 0)
    {P y W' H : ℝ} (hz : z * ((p : ℝ) - 1) = 1) (hP : 0 ≤ P) (hPy : P ≤ y) (hy : v 0 ≤ y)
    (hpair : ∀ i j, 0 < l i → 0 < v j → p - 1 ≤ i + j → l i + v j ≤ P)
    (hB : Area (p - 1) z B) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hH : r ≤ H)
    (hD : EndD B z r (l 0) y P W' θ H t) :
    ∑ i ∈ range p, (l i + v i) ≤ p * W' := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hz0 : 0 < z := by
    by_contra hc
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hp1.le]
  have hr := h.two_le_r
  have hy0 : 0 < y := h.v0.trans_le hy
  have hNz : ((p - 1 : ℕ) : ℝ) * z = 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have key := two_prefix_core h hp (H := H) (Q := (1 + z) * (W' - P)) (areaU B z (l 0) P θ) hz hP
    hPy hy hpair
    (fun c n hc hn hl hβ => dense_first h hx hz0.le hθ hθ1 hB (by linarith) hn hl hβ)
    ?_ ?_ ?_
  · have e : (1 + z) * (W' - P) = z * (p * W' - p * P) := by linear_combination (P - W') * hz
    rw [e] at key
    have := le_of_mul_le_mul_left key hz0
    linarith
  · intro c _ hc
    have a1 := hB.anti (θ * H) (θ * c) (l 0 - (1 - θ) * (1 - l 0)) (mul_pos hθ (by linarith))
      (mul_le_mul_of_nonneg_left hc hθ.le)
    have a2 := hB.anti H c (2 - l 0 - 2 * P) (by linarith) hc
    have := hD.far
    unfold areaU at this ⊢
    linarith
  · intro c hc hc'
    obtain ⟨s, h0, h1, e⟩ := exists_lin hc hc'
    have a0 := hB.ge c (1 - r + c - P) (by linarith)
    have a1 := areaU_lin hB hθ (x0 := l 0) (x1 := l 0) (P0 := P) (P1 := P) h0 h1
      (by linarith : 0 < r - 1) (by linarith : 0 < r - 1 + y)
    have a2 := hB.lin s (r - 1) (r - 1 + y) (-P) (y - P) h0 h1 (by linarith) (by linarith)
    have a3 := posPart_lin h0 h1 (-P) (y - P)
    rw [← e, show (1 - s) * -P + s * (y - P) = 1 - r + c - P by rw [e]; ring] at a2
    rw [show (1 - s) * -P + s * (y - P) = 1 - r + c - P by rw [e]; ring,
      max_eq_left (by linarith : -P ≤ 0), max_eq_right (by linarith : 0 ≤ y - P)] at a3
    rw [← e, show (1 - s) * l 0 + s * l 0 = l 0 by ring,
      show (1 - s) * P + s * P = P by ring] at a1
    rw [hB.zero _ _ (by linarith) (by linarith : -P ≤ 0)] at a2
    have a4 := mul_le_mul_of_nonneg_left a3 hz0.le
    have b1 := hD.mid
    have b2 : z * (y - P) + B (r - 1 + y) (y - P) ≤ areaM B z r y P t (r - 1 + y) := by
      unfold areaM
      rw [show 1 - r + (r - 1 + y) - P = y - P by ring,
        show 1 - r + (r - 1 + y) - y = 0 by ring]
      have : 0 ≤ (r - 1 + y) * t ^ 2 / 2 := by
        have : 0 ≤ r - 1 + y := by linarith
        positivity
      split_ifs <;> linarith
    have := lin_le h0 h1 hD.left ((add_le_add_right b2 _).trans b1)
    linarith
  · intro c hc hc'
    obtain ⟨s, h0, h1, e⟩ := exists_lin hc hc'
    have hc0 : 0 < c := by linarith
    have a0 := hB.ge c (1 - r + c - P) hc0
    have a1 := areaU_lin hB hθ (x0 := l 0) (x1 := l 0) (P0 := P) (P1 := P) h0 h1
      (by linarith : 0 < r - 1 + y) (by linarith : 0 < H)
    have a2 := areaM_lin hB (t := t) (r0 := r) (r1 := r) (y0 := y) (y1 := y) (P0 := P) (P1 := P)
      h0 h1 (by linarith : 0 < r - 1 + y) (by linarith : 0 < H)
    rw [← e] at a1 a2
    simp only [show ∀ q : ℝ, (1 - s) * q + s * q = q from fun q => by ring] at a1 a2
    have b2 : z * (y - P) + areaF (p - 1) z c (1 - r + c - P) - areaF (p - 1) z c (1 - r + c - y) ≤
        areaM B z r y P t c := by
      unfold areaM
      split_ifs with ht
      · linarith [areaF_nonneg (N := p - 1) hz0.le c (1 - r + c - y)]
      · have c1 := trapezoid (N := p - 1) hz0 hc0 (by linarith : 0 ≤ 1 - r + c - y)
          (by rw [hNz]; linarith)
        have c2 := tangent_le (w := 1 - r + c - y) hc0 t
        linarith
    have := lin_le h0 h1 hD.mid hD.right
    linarith

end Core

end Erdos361.Paper
end
