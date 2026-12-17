module
public import Shortcut.W8T.R8General.LBDefs
public import Shortcut.W8T.PG.Sym

@[expose] public section


/-! # W8T: real-variable lemmas for Layer B of 8.179

* `word_le`, `symm_price`: Lemma 8.192 (symmetrization, G62 `Sym.sym_exists`) applied to a subadditive cost
  `w` with `w τ ≥ Y`: some vertex row `p` of the table has `Y Σ d_i p_i ≤ Σ d_i w_i` (`d ≥ 0`).
* `trap2`, `seg_le`, `region_le`: an affine function with nonpositive `B`-coefficient that is `≤ 0` at the
  12 corners `cors m` is `≤ 0` on the parameter region `Reg m`.
* `kink_le`: for `m = 3` and `0 ≤ μ ≤ 3n/2`, `F_A` is largest at `h* = 260/79`. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.PG Bridge

theorem sum_addE {n : ℕ} (k : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    ∑ t ∈ range n, Sym.addE k i t = ∑ t ∈ range n, k t + 1 := by
  unfold Sym.addE
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (range n) i (fun _ => 1)]
  simp [hi]

/-- a subadditive cost extends to words -/
theorem word_le {n : ℕ} (hn : 0 < n) (w : ℕ → ℝ) (hw0 : w 0 = 0)
    (hsub : ∀ i < n, ∀ j < n, w ((i + j) % n) ≤ w i + w j) :
    ∀ k : ℕ → ℕ, w (Sym.wsum n k % n) ≤ Sym.cost n k w := by
  suffices H : ∀ N, ∀ k : ℕ → ℕ, ∑ t ∈ range n, k t = N → w (Sym.wsum n k % n) ≤ Sym.cost n k w from
    fun k => H _ k rfl
  intro N
  induction N with
  | zero =>
    intro k hk
    have hk0 : ∀ t ∈ range n, k t = 0 := fun t ht => (Finset.sum_eq_zero_iff.mp hk) t ht
    have hw : Sym.wsum n k = 0 := by
      unfold Sym.wsum; exact Finset.sum_eq_zero fun t ht => by rw [hk0 t ht, zero_mul]
    have hc : Sym.cost n k w = 0 := by
      unfold Sym.cost; exact Finset.sum_eq_zero fun t ht => by rw [hk0 t ht]; simp
    rw [hw, hc, Nat.zero_mod, hw0]
  | succ N ih =>
    intro k hk
    obtain ⟨j, hj, hkj⟩ : ∃ j ∈ range n, 1 ≤ k j := by
      by_contra hno
      push Not at hno
      have : ∑ t ∈ range n, k t = 0 := Finset.sum_eq_zero fun t ht => by have := hno t ht; omega
      omega
    have hjn : j < n := Finset.mem_range.mp hj
    have hk' := Sym.addE_delE k hkj
    have hN : ∑ t ∈ range n, Sym.delE k j t = N := by
      have := sum_addE (n := n) (Sym.delE k j) hjn
      rw [hk', hk] at this; omega
    have h1 := ih (Sym.delE k j) hN
    rw [← hk', Sym.wsum_addE _ hjn, Sym.cost_addE _ hjn]
    have hmod : (Sym.wsum n (Sym.delE k j) + j) % n = (Sym.wsum n (Sym.delE k j) % n + j) % n := by
      rw [Nat.add_mod, Nat.add_mod (_ % n) j, Nat.mod_mod]
    rw [hmod]
    exact (hsub _ (Nat.mod_lt _ hn) j hjn).trans (by linarith)

/-- Lemma 8.192 for a vertex table: `Y Σ d_i p_i ≤ Σ d_i w_i` for some row `p` -/
theorem symm_price {n τ : ℕ} (hn : 0 < n) (hτ : τ < n) (w : ℕ → ℝ) (hw0 : w 0 = 0)
    (hwnn : ∀ i < n, 0 ≤ w i) (hsub : ∀ i < n, ∀ j < n, w ((i + j) % n) ≤ w i + w j)
    {Y : ℝ} (hY : 0 < Y) (hwτ : Y ≤ w τ) {tab : List Chk.Row} (hcov : Covers n τ tab)
    (d : ℕ → ℝ) (hd : ∀ i < n, 0 ≤ d i) :
    ∃ p ∈ tab, Y * ∑ i ∈ range n, d i * ((Chk.rowVal p i : ℚ) : ℝ) ≤ ∑ i ∈ range n, d i * w i := by
  set U : ℕ → ℝ := fun j => min 1 (w j / Y) with hU
  have hU0 : ∀ i < n, 0 ≤ U i := fun i hi => le_min zero_le_one (div_nonneg (hwnn i hi) hY.le)
  have hU1 : ∀ i < n, U i ≤ 1 := fun i _ => min_le_left _ _
  have hfeas : ∀ k : ℕ → ℕ, Sym.wsum n k % n = τ → 1 ≤ Sym.cost n k U := by
    intro k hk
    unfold Sym.cost
    by_cases hbig : ∃ j ∈ range n, 1 ≤ k j ∧ U j = 1
    · obtain ⟨j, hj, hkj, hUj⟩ := hbig
      have hterm : (1:ℝ) ≤ (k j : ℝ) * U j := by
        rw [hUj, mul_one]; exact_mod_cast hkj
      exact hterm.trans (Finset.single_le_sum (f := fun j => (k j : ℝ) * U j)
        (fun i hi => mul_nonneg (Nat.cast_nonneg _) (hU0 i (Finset.mem_range.mp hi))) hj)
    push Not at hbig
    have heq : ∑ j ∈ range n, (k j : ℝ) * U j = (∑ j ∈ range n, (k j : ℝ) * w j) / Y := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hkj : k j = 0
      · simp [hkj]
      · have hne := hbig j hj (by omega)
        have hUj : U j = w j / Y := by
          rcases min_choice 1 (w j / Y) with h | h
          · exact absurd h hne
          · exact h
        rw [hUj]; ring
    rw [heq, le_div_iff₀ hY, one_mul]
    have := word_le hn w hw0 hsub k
    rw [hk] at this
    unfold Sym.cost at this
    linarith
  obtain ⟨π, hπ, hπU⟩ := Sym.sym_exists hn hτ U hU0 hU1 hfeas
  obtain ⟨p, hp, hle⟩ := hcov π hπ d
  refine ⟨p, hp, ?_⟩
  have hYπ : ∀ i ∈ range n, d i * (Y * π i) ≤ d i * w i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h1 : π i ≤ w i / Y := (hπU i hi').trans (min_le_right _ _)
    have h2 : Y * π i ≤ w i := by rw [le_div_iff₀ hY] at h1; linarith
    exact mul_le_mul_of_nonneg_left h2 (hd i hi')
  calc Y * ∑ i ∈ range n, d i * ((Chk.rowVal p i : ℚ) : ℝ) ≤ Y * ∑ i ∈ range n, d i * π i :=
        mul_le_mul_of_nonneg_left hle hY.le
    _ = ∑ i ∈ range n, d i * (Y * π i) := by rw [Finset.mul_sum]; congr 1; ext i; ring
    _ ≤ ∑ i ∈ range n, d i * w i := Finset.sum_le_sum hYπ

/-! ## corner reductions -/

/-- an affine function on `0 ≤ x ≤ 1/2, 0 ≤ v ≤ 1 - 3x/2` is bounded by its four vertices -/
theorem trap2 (a b c x v : ℝ) (hx0 : 0 ≤ x) (hx1 : 2 * x ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 - 3 * x / 2)
    (h00 : a ≤ 0) (h01 : a + c ≤ 0) (h10 : a + b / 2 ≤ 0) (h11 : a + b / 2 + c / 4 ≤ 0) :
    a + b * x + c * v ≤ 0 := by
  have ha : 0 ≤ 1 - 2 * x := by linarith
  rcases le_or_gt c 0 with hc | hc
  · have e : a + b * x = (1 - 2 * x) * a + (2 * x) * (a + b / 2) := by ring
    have : (1 - 2 * x) * a + (2 * x) * (a + b / 2) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h00) (mul_nonpos_of_nonneg_of_nonpos (by linarith) h10)
    nlinarith
  · have e : a + b * x + c * (1 - 3 * x / 2) = (1 - 2 * x) * (a + c) + (2 * x) * (a + b / 2 + c / 4) := by ring
    have : (1 - 2 * x) * (a + c) + (2 * x) * (a + b / 2 + c / 4) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h01) (mul_nonpos_of_nonneg_of_nonpos (by linarith) h11)
    nlinarith

/-- an affine function in `(h, B)` on a segment with an affine lower bound for `B` -/
theorem seg_le (A β ε h0 h1 B0 B1 h B : ℝ) (hε : ε ≤ 0) (h01 : h0 < h1) (hh0 : h0 ≤ h) (hh1 : h ≤ h1)
    (hB : (h1 - h) * B0 + (h - h0) * B1 ≤ (h1 - h0) * B)
    (c0 : A + β * h0 + ε * B0 ≤ 0) (c1 : A + β * h1 + ε * B1 ≤ 0) : A + β * h + ε * B ≤ 0 := by
  have hd : 0 < h1 - h0 := by linarith
  have k1 : ε * ((h1 - h0) * B) ≤ ε * ((h1 - h) * B0 + (h - h0) * B1) := mul_le_mul_of_nonpos_left hB hε
  have k2 : (h1 - h) * (A + β * h0 + ε * B0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) c0
  have k3 : (h - h0) * (A + β * h1 + ε * B1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) c1
  have key : (h1 - h0) * (A + β * h + ε * B) ≤ 0 := by nlinarith
  by_contra hc
  push Not at hc
  have := mul_pos hd hc
  linarith

/-- the parameter region of 8.179 for `m` (`x ≤ 1/2` branch) -/
structure Reg (m : ℕ) (h x v B : ℝ) : Prop where
  hlo : (m : ℝ) ≤ h
  hhi : h ≤ m + 1
  x0 : 0 ≤ x
  x1 : 2 * x ≤ 1
  v0 : 0 ≤ v
  v1 : v ≤ 1 - 3 * x / 2
  b3 : m = 3 → 14 ≤ 79 * B ∧ 4 ≤ h + 4 * B
  b4 : m ≠ 3 → h ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * B ∧ (m : ℝ) + 1 ≤ h + ((m : ℝ) + 1) * B

/-- the value of an affine function at a corner -/
def affC (α β γ δ ε : ℝ) (k : Cor) : ℝ := α + β * (k.h : ℝ) + γ * (k.x : ℝ) + δ * (k.v : ℝ) + ε * (k.B : ℝ)

/-- at a fixed `(h, B)` corner, the four `(x, v)` corners suffice -/
theorem at_hB (α β γ δ ε : ℝ) (hq Bq : ℚ) (hc : ∀ p ∈ xv, affC α β γ δ ε ⟨hq, Bq, p.1, p.2⟩ ≤ 0)
    (x v : ℝ) (hx0 : 0 ≤ x) (hx1 : 2 * x ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 - 3 * x / 2) :
    (α + β * (hq : ℝ) + ε * (Bq : ℝ)) + γ * x + δ * v ≤ 0 := by
  have c1 := hc (0, 0) (by simp [xv])
  have c2 := hc (0, 1) (by simp [xv])
  have c3 := hc (1/2, 0) (by simp [xv])
  have c4 := hc (1/2, 1/4) (by simp [xv])
  simp only [affC] at c1 c2 c3 c4
  push_cast at c1 c2 c3 c4
  apply trap2 _ γ δ x v hx0 hx1 hv0 hv1 <;> linarith

theorem region_le {m : ℕ} (hm : 3 ≤ m) (α β γ δ ε : ℝ) (hε : ε ≤ 0)
    (hc : ∀ k ∈ cors m, affC α β γ δ ε k ≤ 0) {h x v B : ℝ} (R : Reg m h x v B) :
    α + β * h + γ * x + δ * v + ε * B ≤ 0 := by
  have hcor : ∀ hb ∈ hB m, (α + β * (hb.1 : ℝ) + ε * (hb.2 : ℝ)) + γ * x + δ * v ≤ 0 := by
    intro hb hhb
    apply at_hB α β γ δ ε hb.1 hb.2 _ x v R.x0 R.x1 R.v0 R.v1
    intro p hp
    exact hc _ (List.mem_flatMap.mpr ⟨hb, hhb, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
  have e : α + β * h + γ * x + δ * v + ε * B = (α + γ * x + δ * v) + β * h + ε * B := by ring
  rw [e]
  by_cases h3 : m = 3
  · subst h3
    have c0 := hcor (3, 1/4) (by simp [hB])
    have c1 := hcor (260/79, 14/79) (by simp [hB])
    have c2 := hcor (4, 14/79) (by simp [hB])
    push_cast at c0 c1 c2
    obtain ⟨b1, b2⟩ := R.b3 rfl
    have hlo := R.hlo; have hhi := R.hhi
    push_cast at hlo hhi
    rcases le_or_gt h (260/79) with hk | hk
    · exact seg_le _ β ε 3 (260/79) (1/4) (14/79) h B hε (by norm_num) hlo hk (by nlinarith)
        (by linarith) (by linarith)
    · exact seg_le _ β ε (260/79) 4 (14/79) (14/79) h B hε (by norm_num) hk.le (by linarith) (by nlinarith)
        (by linarith) (by linarith)
  · have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
    set M : ℝ := (m : ℝ)
    have c0 := hcor (((m:ℚ)), 1 / ((m:ℚ) + 1)) (by simp [hB, h3])
    have c1 := hcor ((((m:ℚ)) + 1) * (((m:ℚ)) + 2) / (((m:ℚ)) + 3), 1 / (((m:ℚ)) + 3)) (by simp [hB, h3])
    have c2 := hcor ((((m:ℚ)) + 1), 1 / (((m:ℚ)) + 2)) (by simp [hB, h3])
    push_cast at c0 c1 c2
    obtain ⟨b1, b2⟩ := R.b4 h3
    have hlo := R.hlo; have hhi := R.hhi
    have p1 : 0 < M + 1 := by linarith
    have p2 : 0 < M + 2 := by linarith
    have p3 : 0 < M + 3 := by linarith
    set hk : ℝ := (M + 1) * (M + 2) / (M + 3) with hkdef
    have hk1 : M < hk := by rw [hkdef, lt_div_iff₀ p3]; nlinarith
    have hk2 : hk < M + 1 := by rw [hkdef, div_lt_iff₀ p3]; nlinarith
    rcases le_or_gt h hk with hle | hgt
    · refine seg_le _ β ε M hk (1 / (M + 1)) (1 / (M + 3)) h B hε hk1 hlo hle ?_ (by linarith) (by linarith)
      -- `B ≥ 1 - h/(M+1)`, affine, equal to the corner values at `M` and `hk`
      have e1 : 1 / (M + 1) = 1 - M / (M + 1) := by field_simp; ring
      have e2 : 1 / (M + 3) = 1 - hk / (M + 1) := by rw [hkdef]; field_simp; ring
      have hB' : 1 - h / (M + 1) ≤ B := by
        rw [show 1 - h / (M + 1) = (M + 1 - h) / (M + 1) by field_simp, div_le_iff₀ p1]; linarith
      rw [e1, e2]
      have : (hk - h) * (1 - M / (M + 1)) + (h - M) * (1 - hk / (M + 1)) = (hk - M) * (1 - h / (M + 1)) := by
        field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hB' (by linarith)
    · refine seg_le _ β ε hk (M + 1) (1 / (M + 3)) (1 / (M + 2)) h B hε hk2 hgt.le hhi ?_ (by linarith)
        (by linarith)
      have e1 : 1 / (M + 3) = hk / ((M + 1) * (M + 2)) := by rw [hkdef]; field_simp
      have e2 : 1 / (M + 2) = (M + 1) / ((M + 1) * (M + 2)) := by field_simp
      have hB' : h / ((M + 1) * (M + 2)) ≤ B := by rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [e1, e2]
      have : (M + 1 - h) * (hk / ((M + 1) * (M + 2))) + (h - hk) * ((M + 1) / ((M + 1) * (M + 2))) =
          (M + 1 - hk) * (h / ((M + 1) * (M + 2))) := by field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hB' (by linarith)

/-- `F_A` over the reals: `6s - 36nB + (8l+d)x + 18tv - 6a₀x - 6(h+x-2+2v)μ` -/
def FAr (s l d t a0 nn : ℝ) (μ h x v B : ℝ) : ℝ :=
  6 * s - 36 * nn * B + (8 * l + d) * x + 18 * t * v - 6 * a0 * x - 6 * (h + x - 2 + 2 * v) * μ

/-- for `m = 3`, `0 ≤ μ ≤ 3n/2`: `F_A` is largest at the kink `h* = 260/79` (with `B = 14/79`) -/
theorem kink_le (s l d t a0 nn μ h x v B : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 3 * nn / 2) (R : Reg 3 h x v B) :
    FAr s l d t a0 nn μ h x v B ≤ FAr s l d t a0 nn μ (260/79) x v (14/79) := by
  obtain ⟨b1, b2⟩ := R.b3 rfl
  have hlo := R.hlo; have hhi := R.hhi
  push_cast at hlo hhi
  unfold FAr
  rcases le_or_gt h (260/79) with hk | hk
  · have : (h - 260/79) * (9 * nn - 6 * μ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith
  · have : (h - 260/79) * μ ≥ 0 := mul_nonneg (by linarith) hμ0
    have hn : 0 ≤ nn := by linarith
    nlinarith

end Shortcut.W8T.R8General.LB
