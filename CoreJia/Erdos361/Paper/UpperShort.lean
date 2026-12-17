module
public import Erdos361.Paper.NumBasic

@[expose] public section


/-!
# §8, complementary pairs and short reflection: the counting

`upperCount_sparse` is the paragraph "sparse case" (`L_0 ≤ 1/2`, every prime order `p ≥ 5`) and
`upperCount_dense_small` the paragraph "dense case" (`L_0 > 1/2`, `p = 5, 7`, `ν ∈ pG`).
Both are purely numerical consequences of `UpperRows`; `T = 2 - r/2`, `x = l 0`, `y = v 0`.
The dense case is split according to the last positive index `I` of `l`:
`I = m`, `I = m - 1`, (`I = 4` for `p = 7`) and `I ≤ m/2`.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos361.Paper
namespace UpperShort

variable {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ}

private theorem wfacts (h : UpperRows p r W A l v β) :
    2 - 2 * r / 3 ≤ W ∧ 5 / 6 - 11 * r / 72 ≤ W ∧ r / 6 ≤ W :=
  Num.W_upper h.two_le_r h.r_le h.env

private theorem l_pos (h : UpperRows p r W A l v β) {i : ℕ} (hv : 0 < v i) : 0 < l i :=
  hv.trans_le (h.v_le_l i)

private theorem l_zero' (h : UpperRows p r W A l v β) {i : ℕ} (hi : ¬ 0 < l i) : l i = 0 :=
  le_antisymm (not_lt.mp hi) (h.l_nonneg i)

private theorem v_zero' (h : UpperRows p r W A l v β) {i : ℕ} (hi : ¬ 0 < v i) : v i = 0 :=
  le_antisymm (not_lt.mp hi) (h.v_nonneg i)

/-- marked transfer with three letters: `L_i + V_j ≤ W` for `i ≤ j`, `2 i + j ≥ m` -/
private theorem tr (h : UpperRows p r W A l v β) (i j : ℕ) (hij : i ≤ j) (hv : 0 < v j)
    (hm : p - 1 ≤ 2 * i + j) : l i + v j ≤ W :=
  h.transfer i j 2 hij hv (by exact_mod_cast h.two_le_r) hm

/-! ### Words of two and three layers -/

private theorem word2 (h : UpperRows p r W A l v β) (i j : ℕ) (hl : 0 < l i) (hv : 0 < v j)
    (hm : p - 1 ≤ i + j) : l i + v j ≤ Phi (l 0) (1 - l 0) + 1 - r / 2 := by
  have := h.word j [i] (by simp) hv (by simpa using hl) (by simp; omega)
  have h2 := h.two_le_r
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at this
  push_cast at this
  rw [max_eq_left (by linarith)] at this
  linarith

private theorem word3 (h : UpperRows p r W A l v β) (i k j : ℕ) (hl : 0 < l i) (hk : 0 < l k)
    (hv : 0 < v j) (hm : p - 1 ≤ i + k + j) :
    l i + l k + v j ≤ Phi (l 0) (1 - l 0) + 3 - r := by
  have := h.word j [i, k] (by simp) hv (by simp [hl, hk]) (by simp; omega)
  have h3 := h.r_le
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at this
  push_cast at this
  rw [max_eq_right (by linarith)] at this
  linarith

/-! ### The sparse case -/

private theorem sparse_pair (h : UpperRows p r W A l v β) (hx : l 0 ≤ 1 / 2) (i j : ℕ)
    (hl : 0 < l i) (hv : 0 < v j) (hm : p - 1 ≤ i + j) : l i + v j ≤ 2 * W - l 0 := by
  obtain ⟨w1, w2, w3⟩ := wfacts h
  have a := word2 h i j hl hv hm
  have h0 := h.l0
  have := h.two_le_r
  have := h.r_le
  rw [Num.phi_third (by linarith) hx] at a
  linarith

/-- Sparse case as soon as at most half of the `p` blocks are charged `x`. -/
private theorem sparse_count (h : UpperRows p r W A l v β) (hx : l 0 ≤ 1 / 2) (J : ℕ)
    (hJ : J + 1 ≤ p - 1) (hv : 0 < v J) (hv' : ∀ j, J < j → v j = 0) (N : ℕ)
    (hN : 2 * (N + 1) ≤ p) (f : ℕ → Prop) [DecidablePred f]
    (hf : ((Finset.range (J + 1)).filter f).card ≤ N)
    (hg : ∀ j, j ≤ J → ¬ f j → l (p - 1 - j) + v j ≤ 2 * W - l 0) :
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  obtain ⟨w1, w2, w3⟩ := wfacts h
  have h0 := h.l0
  have r2 := h.two_le_r
  have r3 := h.r_le
  obtain ⟨k, hk⟩ : ∃ k, p = J + 1 + (k + 1) := ⟨p - J - 2, by omega⟩
  have hvpos : ∀ j, j ≤ J → 0 < v j := fun j hj => hv.trans_le (h.v_anti hj)
  -- the sum of the `v`
  have e1 : ∑ i ∈ Finset.range p, v i = ∑ i ∈ Finset.range (J + 1), v i := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => hv' j ?_
    simp only [Finset.mem_range] at hj
    omega
  -- the sum of the `l`
  have e2 : ∑ i ∈ Finset.range p, l i =
      l 0 + ∑ i ∈ Finset.range k, l (i + 1) + ∑ j ∈ Finset.range (J + 1), l (p - 1 - j) := by
    have a1 : ∑ i ∈ Finset.range p, l i = ∑ i ∈ Finset.range p, l (p - 1 - i) :=
      (Finset.sum_range_reflect l p).symm
    have a2 : ∑ i ∈ Finset.range (k + 1), l (p - 1 - (J + 1 + i)) =
        ∑ i ∈ Finset.range (k + 1), l i := by
      rw [← Finset.sum_range_reflect l (k + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; omega
    rw [a1, show Finset.range p = Finset.range (J + 1 + (k + 1)) by rw [← hk],
      Finset.sum_range_add, a2, Finset.sum_range_succ' l k]
    ring
  -- the phase estimate
  have e3 : ∑ i ∈ Finset.range k, l (i + 1) ≤ k * (2 * W - l 0) := by
    rcases Nat.eq_zero_or_pos k with h' | h'
    · subst h'; simp
    · have a := h.phase J k hv h' (by omega)
      have b : ∑ i ∈ Finset.range k, l (i + 1) = ∑ i ∈ Finset.Icc 1 k, l i := by
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' l 0 k 1]
        rfl
      rw [b]
      refine a.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)) <;> linarith
  -- the complementary pairs
  have e4 : ∑ j ∈ Finset.range (J + 1), (l (p - 1 - j) + v j) ≤
      ∑ j ∈ Finset.range (J + 1), ((2 * W - l 0) + if f j then 2 * (l 0 - W) else 0) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ J := by simpa [Nat.lt_succ_iff] using hj
    by_cases hfj : f j
    · rw [ite_eq_left hfj]
      by_cases hl : 0 < l (p - 1 - j)
      · have := sparse_pair h hx _ j hl (hvpos j hj') (by omega)
        linarith
      · rw [l_zero' h hl]
        have := (h.v_le_l j).trans (h.l_anti (Nat.zero_le j))
        linarith
    · rw [ite_eq_right hfj]
      linarith [hg j hj' hfj]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at e4
  have e5 : (((Finset.range (J + 1)).filter f).card : ℝ) * (2 * (l 0 - W)) ≤
      N * (2 * (l 0 - W)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by linarith)
  have hp : (p : ℝ) = ((J + 1 : ℕ) : ℝ) + (k + 1) := by exact_mod_cast hk
  have hN' : 2 * ((N : ℝ) + 1) ≤ p := by exact_mod_cast hN
  have e6 : 2 * ((N : ℝ) + 1) * (l 0 - W) ≤ p * (l 0 - W) :=
    mul_le_mul_of_nonneg_right hN' (by linarith)
  rw [Finset.sum_add_distrib, e1, e2]
  have e7 : ((J + 1 : ℕ) : ℝ) * (2 * W - l 0) = (p - (k + 1)) * (2 * W - l 0) := by
    rw [hp]; ring
  nlinarith

private theorem third_card (m n : ℕ) :
    ((Finset.range n).filter fun j => 3 * j < m).card ≤ (m + 2) / 3 := by
  refine (Finset.card_le_card (t := Finset.range ((m + 2) / 3)) fun j hj => ?_).trans
    (Finset.card_range _).le
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  omega

/-- A block with `3 j ≥ m` is charged at most `2 W - x`. -/
private theorem sparse_third (h : UpperRows p r W A l v β) (hx : l 0 ≤ 1 / 2) (j : ℕ)
    (hv : 0 < v j) (hj : p - 1 ≤ 3 * j) : l (p - 1 - j) + v j ≤ 2 * W - l 0 := by
  by_cases hl : 0 < l (p - 1 - j)
  · exact sparse_pair h hx _ j hl hv (by omega)
  · rw [l_zero' h hl]
    obtain ⟨w1, w2, w3⟩ := wfacts h
    have a := tr h j j le_rfl hv (by omega)
    have := h.v_le_l j
    have := h.two_le_r
    have := h.r_le
    linarith

private theorem sparse_five (h : UpperRows 5 r W A l v β) (hx : l 0 ≤ 1 / 2) (hb : 0 < v 1)
    (h3 : l 3 = 0) : ∑ i ∈ Finset.range 5, (l i + v i) ≤ (5 : ℕ) * W := by
  obtain ⟨w1, w2, w3⟩ := wfacts h
  have h0 := h.l0
  have r2 := h.two_le_r
  have r3 := h.r_le
  have l4 : l 4 ≤ l 3 := h.l_anti (by norm_num)
  have v3 := h.v_le_l 3
  have v4 := h.v_top 4 (by norm_num)
  have v0 := h.v_le_l 0
  have v1 := h.v_le_l 1
  have v2 := h.v_le_l 2
  have l1 : l 1 ≤ l 0 := h.l_anti (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  by_cases hc : 0 < l 2
  · have a := word3 h 1 2 1 (l_pos h hb) hc hb (by norm_num)
    rw [Num.phi_third (by linarith) hx] at a
    by_cases hd : 0 < v 2
    · have b := word2 h 2 2 hc hd (by norm_num)
      rw [Num.phi_third (by linarith) hx] at b
      have c := tr h 1 2 (by norm_num) hd (by norm_num)
      linarith
    · have := v_zero' h hd
      linarith
  · have := l_zero' h hc
    linarith

/-- The last positive index of `v`. -/
private theorem exists_last (h : UpperRows p r W A l v β) :
    ∃ J, J + 1 ≤ p - 1 ∧ 0 < v J ∧ ∀ j, J < j → v j = 0 := by
  classical
  have hp := h.five_le
  have hex : ∃ n, ¬ 0 < v n := ⟨p - 1, by rw [h.v_top _ le_rfl]; exact lt_irrefl _⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ p - 1 :=
    Nat.find_min' hex (by rw [h.v_top _ le_rfl]; exact lt_irrefl _)
  have h3 : Nat.find hex ≠ 0 := fun e => h1 (by rw [e]; exact h.v0)
  refine ⟨Nat.find hex - 1, by omega, ?_, fun j hj => ?_⟩
  · exact not_not.mp (Nat.find_min hex (by omega))
  · have : v j ≤ v (Nat.find hex) := h.v_anti (by omega)
    exact v_zero' h fun h' => h1 (h'.trans_le this)

end UpperShort

open UpperShort in
/-- §8, sparse case. -/
theorem upperCount_sparse : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    UpperRows p r W A l v β → l 0 ≤ 1 / 2 →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  intro p r W A l v β h hx
  have hp := h.five_le
  obtain ⟨J, hJ, hv, hv'⟩ := exists_last h
  have hvpos : ∀ j, j ≤ J → 0 < v j := fun j hj => hv.trans_le (h.v_anti hj)
  by_cases h5 : p = 5
  · subst h5
    by_cases hc : 1 ≤ J ∧ l 3 = 0
    · exact sparse_five h hx (hvpos 1 hc.1) hc.2
    · refine sparse_count h hx J hJ hv hv' 1 (by norm_num) (fun j => j = 0) ?_ ?_
      · refine (Finset.card_le_card (t := {0}) fun j hj => ?_).trans (by simp)
        simpa using (Finset.mem_filter.mp hj).2
      · intro j hj hj0
        by_cases h2 : 2 ≤ j
        · exact sparse_third h hx j (hvpos j hj) (by omega)
        · obtain rfl : j = 1 := by omega
          have h3 : 0 < l 3 := lt_of_le_of_ne (h.l_nonneg 3) fun e => hc ⟨hj, e.symm⟩
          exact sparse_pair h hx 3 1 h3 (hvpos 1 hj) (by norm_num)
  · have h6 : p ≠ 6 := by rintro rfl; exact absurd h.prime (by norm_num)
    have h8 : p ≠ 8 := by rintro rfl; exact absurd h.prime (by norm_num)
    refine sparse_count h hx J hJ hv hv' ((p - 1 + 2) / 3) (by omega) (fun j => 3 * j < p - 1)
      (third_card _ _) fun j hj hj' => ?_
    exact sparse_third h hx j (hvpos j hj) (by omega)

namespace UpperShort

variable {p : ℕ} {r W : ℝ} {A : Prop} {l v β : ℕ → ℝ}

/-! ### The dense case: rows -/

/-- `L_i + V_j ≤ P = T - x` -/
private theorem dn2 (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0) (i j : ℕ) (hl : 0 < l i)
    (hv : 0 < v j) (hm : p - 1 ≤ i + j) : l i + v j ≤ 2 - r / 2 - l 0 := by
  have a := word2 h i j hl hv hm
  rw [Num.phi_dense hx.le (h.l_le_one 0)] at a
  linarith

/-- `L_i + L_k + V_j ≤ P + T = 2 T - x` -/
private theorem dn3 (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0) (i k j : ℕ) (hl : 0 < l i)
    (hk : 0 < l k) (hv : 0 < v j) (hm : p - 1 ≤ i + k + j) :
    l i + l k + v j ≤ 4 - r - l 0 := by
  have a := word3 h i k j hl hk hv hm
  rw [Num.phi_dense hx.le (h.l_le_one 0)] at a
  linarith

/-- short reflection `z ≤ U` -/
private theorem shortU (h : UpperRows p r W A l v β) (hA : A) : l 0 + v 0 ≤ 2 - r / p := by
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h.five_le
  have h3 := h.r_le
  have a := h.short hA
  rwa [max_eq_right] at a
  have : r / p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

private theorem cent {t E F : ℝ} (ht : 0 < t) (h : t ≤ max 0 E + max 0 F) :
    t ≤ F ∨ (0 < E ∧ (t ≤ E ∨ t ≤ E + F)) := by
  rcases le_total E 0 with h1 | h1 <;> rcases le_total F 0 with h2 | h2 <;>
    simp only [h1, h2, max_eq_left, max_eq_right] at h
  · linarith
  · left; linarith
  · right; exact ⟨by linarith, Or.inl (by linarith)⟩
  · rcases h1.lt_or_eq with h3 | h3
    · right; exact ⟨h3, Or.inr h⟩
    · left; linarith

/-- (R) for `n` unsafe copies, the form used for `n ≥ 3` -/
private theorem rU (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0) (n i j : ℕ) (hn : 2 ≤ n)
    (hl : 0 < l i) (hv : 0 < v j) (hm : p - 1 ≤ n * i + j) :
    n * l i ≤ 2 - 2 * l 0 ∨ n * l i + v j ≤ n + 1 - r := by
  rcases cent hv (h.center hx n i j hn hl hv hm) with a | a
  · right; linarith
  · left; linarith [a.1]

private theorem rS (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0) (n i j : ℕ) (hn : 2 ≤ n)
    (hl : 0 < l i) (hv : 0 < v j) (hm : p - 1 ≤ n * j + i) :
    n * v j ≤ 2 - 2 * l 0 ∨ n * v j + l i ≤ n + 1 - r := by
  rcases cent hl (h.center' hx n i j hn hl hv hm) with a | a
  · right; linarith
  · left; linarith [a.1]

/-- for `n ≥ 4` only the second alternative remains -/
private theorem rU4 (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0) (n i j : ℕ) (hn : 4 ≤ n)
    (hl : 0 < l i) (hv : 0 < v j) (hm : p - 1 ≤ n * i + j) : n * l i + v j ≤ n + 1 - r := by
  rcases rU h hx n i j (by omega) hl hv hm with a | a
  · have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have := (h.v_le_l j).trans (h.l_anti (Nat.zero_le j))
    have := h.r_le
    linarith
  · exact a

private theorem rS4 (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0) (n i j : ℕ) (hn : 4 ≤ n)
    (hl : 0 < l i) (hv : 0 < v j) (hm : p - 1 ≤ n * j + i) : n * v j + l i ≤ n + 1 - r := by
  rcases rS h hx n i j (by omega) hl hv hm with a | a
  · have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have := h.l_anti (Nat.zero_le i)
    have := h.r_le
    linarith
  · exact a

/-- `C_s = L_s + V_s ≤ h = T - z/2` for `2 s = m` -/
private theorem mid (h : UpperRows p r W A l v β) (hx : 1 / 2 < l 0) (s : ℕ) (hs : p - 1 ≤ 2 * s)
    (hl : 0 < l s) : l s + v s ≤ 2 - r / 2 - (l 0 + v 0) / 2 := by
  by_cases hv : 0 < v s
  · have := dn2 h hx s s hl hv (by omega)
    have := h.v_le_l 0
    linarith
  · have := dn3 h hx s s 0 hl hl h.v0 (by omega)
    rw [v_zero' h hv]
    linarith

/-! ### Dense case, `p = 5` -/

private theorem five_long (h : UpperRows 5 r W A l v β) (hx : 1 / 2 < l 0) (h3 : 0 < l 3) :
    ∑ i ∈ Finset.range 5, (l i + v i) ≤ (5 : ℕ) * W := by
  obtain ⟨w1, w2, w3⟩ := wfacts h
  have r2 := h.two_le_r
  have r3 := h.r_le
  have v4 := h.v_top 4 (by norm_num)
  have v0 := h.v_le_l 0
  have y0 := h.v0
  have x1 := h.l_le_one 0
  have v31 : v 3 ≤ v 2 := h.v_anti (by norm_num)
  have v21 : v 2 ≤ v 1 := h.v_anti (by norm_num)
  have l1 : 0 < l 1 := h3.trans_le (h.l_anti (by norm_num))
  have l2 : 0 < l 2 := h3.trans_le (h.l_anti (by norm_num))
  have n3 := h.v_nonneg 3
  have n2 := h.v_nonneg 2
  have ph : ∀ j k : ℕ, 0 < v j → 0 < k → j + k + 1 = 5 - 1 →
      ∃ g, (g = 1 - r / 4 ∨ g = (7 - r) / 12) ∧ 1 - r / 4 ≤ g ∧ ∑ i ∈ Finset.Icc 1 k, l i ≤ k * g :=
    fun j k a b c => ⟨_, max_choice _ _, le_max_left _ _, h.phase j k a b c⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  by_cases h4 : 0 < l 4
  · have c0 := dn2 h hx 4 0 h4 y0 (by norm_num)
    by_cases b1 : 0 < v 1
    · have c1 := dn2 h hx 3 1 h3 b1 (by norm_num)
      by_cases b2 : 0 < v 2
      · have c2 := dn2 h hx 2 2 l2 b2 (by norm_num)
        by_cases b3 : 0 < v 3
        · have c3 := dn2 h hx 1 3 l1 b3 (by norm_num)
          linarith
        · have := v_zero' h b3
          obtain ⟨g, hg, hg', a⟩ := ph 2 1 b2 (by norm_num) (by norm_num)
          norm_num at a
          rcases hg with rfl | rfl <;> linarith
      · have := v_zero' h b2
        obtain ⟨g, hg, hg', a⟩ := ph 1 2 b1 (by norm_num) (by norm_num)
        norm_num [Finset.sum_Icc_succ_top] at a
        rcases hg with rfl | rfl <;> linarith
    · have := v_zero' h b1
      obtain ⟨g, hg, hg', a⟩ := ph 0 3 y0 (by norm_num) (by norm_num)
      norm_num [Finset.sum_Icc_succ_top] at a
      rcases hg with rfl | rfl <;> linarith
  · have l4 := l_zero' h h4
    have hs := mid h hx 2 (by norm_num) l2
    by_cases b1 : 0 < v 1
    · have c1 := dn2 h hx 3 1 h3 b1 (by norm_num)
      have hu : l 1 + v 3 ≤ (5 - r) / 4 := by
        by_cases b3 : 0 < v 3
        · have c3 := dn2 h hx 1 3 l1 b3 (by norm_num)
          linarith
        · have := v_zero' h b3
          have a := rU4 h hx 4 1 0 (by norm_num) l1 y0 (by norm_num)
          push_cast at a
          linarith
      linarith
    · have := v_zero' h b1
      obtain ⟨g, hg, hg', a⟩ := ph 0 3 y0 (by norm_num) (by norm_num)
      norm_num [Finset.sum_Icc_succ_top] at a
      have c13 := dn3 h hx 1 3 0 l1 h3 y0 (by norm_num)
      rcases hg with rfl | rfl <;> linarith

private theorem five_short (h : UpperRows 5 r W A l v β) (hx : 1 / 2 < l 0) (hA : A)
    (h3 : ¬ 0 < l 3) : ∑ i ∈ Finset.range 5, (l i + v i) ≤ (5 : ℕ) * W := by
  obtain ⟨w1, w2, w3⟩ := wfacts h
  have r2 := h.two_le_r
  have r3 := h.r_le
  have v4 := h.v_top 4 (by norm_num)
  have v0 := h.v_le_l 0
  have y0 := h.v0
  have x1 := h.l_le_one 0
  have hU := shortU h hA
  push_cast at hU
  have l3 := l_zero' h h3
  have l4 : l 4 ≤ l 3 := h.l_anti (by norm_num)
  have v3 := h.v_le_l 3
  have v21 : v 2 ≤ v 1 := h.v_anti (by norm_num)
  have v1 := h.v_le_l 1
  have v2 := h.v_le_l 2
  have l21 : l 2 ≤ l 1 := h.l_anti (by norm_num)
  have hs : 0 < l 2 → _ := mid h hx 2 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  by_cases l1 : 0 < l 1
  swap
  · have := l_zero' h l1
    linarith
  have hu := rU4 h hx 4 1 0 (by norm_num) l1 y0 (by norm_num)
  push_cast at hu
  by_cases b1 : 0 < v 1
  swap
  · have := v_zero' h b1
    by_cases c : 0 < l 2
    · have := hs c
      linarith
    · have := l_zero' h c
      linarith
  have a3 := rU h hx 3 1 1 (by norm_num) l1 b1 (by norm_num)
  push_cast at a3
  by_cases c : 0 < l 2
  swap
  · have := l_zero' h c
    rcases a3 with a3 | a3 <;> linarith
  have hs := hs c
  rcases a3 with a3 | a3
  · linarith
  by_cases d : 0 < v 2
  · have e := rU h hx 2 1 2 le_rfl l1 d (by norm_num)
    push_cast at e
    rcases e with e | e <;> linarith
  · have := v_zero' h d
    have e := rS h hx 2 2 1 le_rfl c b1 (by norm_num)
    push_cast at e
    rcases e with e | e <;> linarith

/-! ### Dense case, `p = 7` -/

private theorem seven_full (h : UpperRows 7 r W A l v β) (hx : 1 / 2 < l 0) (h6 : 0 < l 6) :
    ∑ i ∈ Finset.range 7, (l i + v i) ≤ (7 : ℕ) * W := by
  obtain ⟨w1, w2, w3⟩ := wfacts h
  have r2 := h.two_le_r
  have r3 := h.r_le
  have v6 := h.v_top 6 (by norm_num)
  have y0 := h.v0
  have lp : ∀ i, i ≤ 6 → 0 < l i := fun i hi => h6.trans_le (h.l_anti hi)
  have vz : ∀ i j, i ≤ j → ¬ 0 < v i → v j = 0 := fun i j hij hi =>
    v_zero' h fun h' => hi (h'.trans_le (h.v_anti hij))
  have ph : ∀ j k : ℕ, 0 < v j → 0 < k → j + k + 1 = 7 - 1 →
      ∃ g, (g = 1 - r / 4 ∨ g = (7 - r) / 12) ∧ 1 - r / 4 ≤ g ∧ ∑ i ∈ Finset.Icc 1 k, l i ≤ k * g :=
    fun j k a b c => ⟨_, max_choice _ _, le_max_left _ _, h.phase j k a b c⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  have c0 := dn2 h hx 6 0 h6 y0 (by norm_num)
  by_cases b1 : 0 < v 1
  swap
  · have := vz 1 1 (by norm_num) b1
    have := vz 1 2 (by norm_num) b1
    have := vz 1 3 (by norm_num) b1
    have := vz 1 4 (by norm_num) b1
    have := vz 1 5 (by norm_num) b1
    obtain ⟨g, hg, hg', a⟩ := ph 0 5 y0 (by norm_num) (by norm_num)
    norm_num [Finset.sum_Icc_succ_top] at a
    rcases hg with rfl | rfl <;> linarith
  have c1 := dn2 h hx 5 1 (lp 5 (by norm_num)) b1 (by norm_num)
  by_cases b2 : 0 < v 2
  swap
  · have := vz 2 2 (by norm_num) b2
    have := vz 2 3 (by norm_num) b2
    have := vz 2 4 (by norm_num) b2
    have := vz 2 5 (by norm_num) b2
    obtain ⟨g, hg, hg', a⟩ := ph 1 4 b1 (by norm_num) (by norm_num)
    norm_num [Finset.sum_Icc_succ_top] at a
    rcases hg with rfl | rfl <;> linarith
  have c2 := dn2 h hx 4 2 (lp 4 (by norm_num)) b2 (by norm_num)
  by_cases b3 : 0 < v 3
  swap
  · have := vz 3 3 (by norm_num) b3
    have := vz 3 4 (by norm_num) b3
    have := vz 3 5 (by norm_num) b3
    obtain ⟨g, hg, hg', a⟩ := ph 2 3 b2 (by norm_num) (by norm_num)
    norm_num [Finset.sum_Icc_succ_top] at a
    rcases hg with rfl | rfl <;> linarith
  have c3 := dn2 h hx 3 3 (lp 3 (by norm_num)) b3 (by norm_num)
  by_cases b4 : 0 < v 4
  swap
  · have := vz 4 4 (by norm_num) b4
    have := vz 4 5 (by norm_num) b4
    obtain ⟨g, hg, hg', a⟩ := ph 3 2 b3 (by norm_num) (by norm_num)
    norm_num [Finset.sum_Icc_succ_top] at a
    rcases hg with rfl | rfl <;> linarith
  have c4 := dn2 h hx 2 4 (lp 2 (by norm_num)) b4 (by norm_num)
  by_cases b5 : 0 < v 5
  · have c5 := dn2 h hx 1 5 (lp 1 (by norm_num)) b5 (by norm_num)
    linarith
  · have := v_zero' h b5
    obtain ⟨g, hg, hg', a⟩ := ph 4 1 b4 (by norm_num) (by norm_num)
    norm_num at a
    rcases hg with rfl | rfl <;> linarith

private theorem seven_five (h : UpperRows 7 r W A l v β) (hx : 1 / 2 < l 0) (h5 : 0 < l 5)
    (h6 : l 6 = 0) : ∑ i ∈ Finset.range 7, (l i + v i) ≤ (7 : ℕ) * W := by
  obtain ⟨w1, w2, w3⟩ := wfacts h
  have r2 := h.two_le_r
  have r3 := h.r_le
  have h0 := h.l0
  have x1 := h.l_le_one 0
  have v6 := h.v_top 6 (by norm_num)
  have v0 := h.v_le_l 0
  have y0 := h.v0
  have lp : ∀ i, i ≤ 5 → 0 < l i := fun i hi => h5.trans_le (h.l_anti hi)
  have vz : ∀ i j, i ≤ j → ¬ 0 < v i → v j = 0 := fun i j hij hi =>
    v_zero' h fun h' => hi (h'.trans_le (h.v_anti hij))
  have hs := mid h hx 3 (by norm_num) (lp 3 (by norm_num))
  have c24 := dn3 h hx 2 4 0 (lp 2 (by norm_num)) (lp 4 (by norm_num)) y0 (by norm_num)
  have l10 : l 1 ≤ l 0 := h.l_anti (by norm_num)
  have nv2 := h.v_nonneg 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  by_cases b1 : 0 < v 1
  swap
  · have := vz 1 1 (by norm_num) b1
    have := vz 1 2 (by norm_num) b1
    have := vz 1 3 (by norm_num) b1
    have := vz 1 4 (by norm_num) b1
    have := vz 1 5 (by norm_num) b1
    have c15 := dn3 h hx 1 5 0 (lp 1 (by norm_num)) h5 y0 (by norm_num)
    have a := h.phase 0 5 y0 (by norm_num) (by norm_num)
    norm_num [Finset.sum_Icc_succ_top] at a
    rcases max_choice (1 - r / 4) ((7 - r) / 12) with e | e <;> rw [e] at a <;> linarith
  have c1 := dn2 h hx 5 1 h5 b1 (by norm_num)
  by_cases b2 : 0 < v 2
  swap
  · have := vz 2 2 (by norm_num) b2
    have := vz 2 3 (by norm_num) b2
    have := vz 2 4 (by norm_num) b2
    have := vz 2 5 (by norm_num) b2
    linarith
  have c2 := dn2 h hx 4 2 (lp 4 (by norm_num)) b2 (by norm_num)
  have t2 := tr h 2 2 le_rfl b2 (by norm_num)
  have hu : l 1 + v 5 ≤ (7 - r) / 6 := by
    by_cases b5 : 0 < v 5
    · have c5 := dn2 h hx 1 5 (lp 1 (by norm_num)) b5 (by norm_num)
      linarith
    · have := v_zero' h b5
      have a := rU4 h hx 6 1 0 (by norm_num) (lp 1 (by norm_num)) y0 (by norm_num)
      push_cast at a
      linarith
  by_cases b4 : 0 < v 4
  · have c4 := dn2 h hx 2 4 (lp 2 (by norm_num)) b4 (by norm_num)
    linarith
  · have := v_zero' h b4
    linarith

private theorem seven_four (h : UpperRows 7 r W A l v β) (hx : 1 / 2 < l 0) (h4 : 0 < l 4)
    (h5 : l 5 = 0) : ∑ i ∈ Finset.range 7, (l i + v i) ≤ (7 : ℕ) * W := by
  obtain ⟨w1, w2, w3⟩ := wfacts h
  have r2 := h.two_le_r
  have r3 := h.r_le
  have x1 := h.l_le_one 0
  have v6 := h.v_top 6 (by norm_num)
  have l6 : l 6 ≤ l 5 := h.l_anti (by norm_num)
  have v5 := h.v_le_l 5
  have v0 := h.v_le_l 0
  have y0 := h.v0
  have lp : ∀ i, i ≤ 4 → 0 < l i := fun i hi => h4.trans_le (h.l_anti hi)
  have vz : ∀ i j, i ≤ j → ¬ 0 < v i → v j = 0 := fun i j hij hi =>
    v_zero' h fun h' => hi (h'.trans_le (h.v_anti hij))
  have hs := mid h hx 3 (by norm_num) (lp 3 (by norm_num))
  have l10 : l 1 ≤ l 0 := h.l_anti (by norm_num)
  have l21 : l 2 ≤ l 1 := h.l_anti (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  by_cases b1 : 0 < v 1
  swap
  · have := vz 1 1 (by norm_num) b1
    have := vz 1 2 (by norm_num) b1
    have := vz 1 3 (by norm_num) b1
    have := vz 1 4 (by norm_num) b1
    have c24 := dn3 h hx 2 4 0 (lp 2 (by norm_num)) h4 y0 (by norm_num)
    linarith
  have c14 := dn3 h hx 1 4 1 (lp 1 (by norm_num)) h4 b1 (by norm_num)
  by_cases b2 : 0 < v 2
  swap
  · have := vz 2 2 (by norm_num) b2
    have := vz 2 3 (by norm_num) b2
    have := vz 2 4 (by norm_num) b2
    have a := rU4 h hx 6 1 0 (by norm_num) (lp 1 (by norm_num)) y0 (by norm_num)
    push_cast at a
    linarith
  by_cases b4 : 0 < v 4
  · have c4 := dn2 h hx 2 4 (lp 2 (by norm_num)) b4 (by norm_num)
    have c2 := dn2 h hx 4 2 h4 b2 (by norm_num)
    have := h.v_le_l 4
    linarith
  · have := v_zero' h b4
    have t2 := tr h 2 2 le_rfl b2 (by norm_num)
    linarith

private theorem seven_short (h : UpperRows 7 r W A l v β) (hx : 1 / 2 < l 0) (hA : A)
    (h4 : l 4 = 0) : ∑ i ∈ Finset.range 7, (l i + v i) ≤ (7 : ℕ) * W := by
  obtain ⟨w1, w2, w3⟩ := wfacts h
  have r2 := h.two_le_r
  have r3 := h.r_le
  have x1 := h.l_le_one 0
  have v6 := h.v_top 6 (by norm_num)
  have l5 : l 5 ≤ l 4 := h.l_anti (by norm_num)
  have l6 : l 6 ≤ l 4 := h.l_anti (by norm_num)
  have v5 := h.v_le_l 5
  have v4 := h.v_le_l 4
  have v0 := h.v_le_l 0
  have v1 := h.v_le_l 1
  have v3 := h.v_le_l 3
  have y0 := h.v0
  have hU := shortU h hA
  push_cast at hU
  have l21 : l 2 ≤ l 1 := h.l_anti (by norm_num)
  have l32 : l 3 ≤ l 2 := h.l_anti (by norm_num)
  have v21 : v 2 ≤ v 1 := h.v_anti (by norm_num)
  have v32 : v 3 ≤ v 2 := h.v_anti (by norm_num)
  have nl1 := h.l_nonneg 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  -- `e + f ≤ h` or `e = f = 0`
  have hs : (0 < l 3 ∧ l 3 + v 3 ≤ 2 - r / 2 - (l 0 + v 0) / 2) ∨ (l 3 = 0 ∧ v 3 = 0) := by
    by_cases e : 0 < l 3
    · exact Or.inl ⟨e, mid h hx 3 (by norm_num) e⟩
    · have := l_zero' h e
      exact Or.inr ⟨this, le_antisymm (by linarith) (h.v_nonneg 3)⟩
  by_cases l1 : 0 < l 1
  swap
  · have := l_zero' h l1
    have := h.v_le_l 2
    linarith
  have hu := rU4 h hx 6 1 0 (by norm_num) l1 y0 (by norm_num)
  push_cast at hu
  by_cases b1 : 0 < v 1
  swap
  · have := v_zero' h b1
    by_cases c : 0 < l 2
    · have c3 := rU h hx 3 2 0 (by norm_num) c y0 (by norm_num)
      push_cast at c3
      rcases hs with hs | hs <;> rcases c3 with c3 | c3 <;> linarith [hs.1, hs.2]
    · have := l_zero' h c
      rcases hs with hs | hs <;> linarith [hs.1, hs.2]
  have a5 := rU4 h hx 5 1 1 (by norm_num) l1 b1 (by norm_num)
  push_cast at a5
  by_cases d : 0 < v 2
  swap
  · have := v_zero' h d
    by_cases c : 0 < l 2
    · have c3 := rU h hx 3 2 1 (by norm_num) c b1 (by norm_num)
      push_cast at c3
      rcases hs with hs | hs <;> rcases c3 with c3 | c3 <;> linarith [hs.1, hs.2]
    · have := l_zero' h c
      rcases hs with hs | hs <;> linarith [hs.1, hs.2]
  have c := l_pos h d
  rcases hs with ⟨e, hs⟩ | ⟨e, f⟩
  · have t2 := tr h 2 2 le_rfl d (by norm_num)
    have b3 := rS h hx 3 3 1 (by norm_num) e b1 (by norm_num)
    push_cast at b3
    rcases b3 with b3 | b3 <;> linarith
  · have d3 := h.center_self hx 3 2 (by norm_num) d (by norm_num)
    have a4 := rU4 h hx 4 1 2 le_rfl l1 d (by norm_num)
    have b4 := rS4 h hx 4 2 1 le_rfl c b1 (by norm_num)
    have cd := cent d (h.center hx 2 2 2 le_rfl c d (by norm_num))
    push_cast at d3 a4 b4 cd
    rcases le_max_iff.mp d3 with d3 | d3 <;> rcases cd with cd | ⟨-, cd | cd⟩ <;> linarith

end UpperShort

open UpperShort in
/-- §8, dense case for `p = 5, 7`, `ν ∈ pG`. -/
theorem upperCount_dense_small : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    UpperRows p r W A l v β → 1 / 2 < l 0 → (p = 5 ∨ p = 7) → A →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  intro p r W A l v β h hx hp hA
  rcases hp with rfl | rfl
  · by_cases h3 : 0 < l 3
    · exact five_long h hx h3
    · exact five_short h hx hA h3
  · by_cases h6 : 0 < l 6
    · exact seven_full h hx h6
    by_cases h5 : 0 < l 5
    · exact seven_five h hx h5 (l_zero' h h6)
    by_cases h4 : 0 < l 4
    · exact seven_four h hx h4 (l_zero' h h5)
    · exact seven_short h hx hA (l_zero' h h4)

end Erdos361.Paper
end
