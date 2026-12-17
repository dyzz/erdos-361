module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/Core.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section


/-! # Part G: the scalar core of G62.19.

`Data n c m` collects the normalized quantities of the paper's proof of G62.19 (indices are naturals
`< n` standing for `ℤ/n`, the target is `c`); `Valid D K L` are the properties of the threshold sets
`K ⊆ L` (G62.2). `Phi D K L` is `6·φ(ξ)` of the averaged score bound; the goal is `Phi ≤ 6nB`.

This file has the real-number lemmas: the bound of `Phi` by a certificate value (`cert_bound`) and the
corner reductions. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.PG.Core

structure Data (n c m : ℕ) where
  h : ℝ
  x : ℝ
  B : ℝ
  vs : ℝ
  b : ℕ → ℝ
  vy : ℕ → ℝ
  Z : Finset ℕ
  A : Finset ℕ
  z : ℕ
  hA : A ⊆ range n
  hZA : Z ⊆ A
  h0A : 0 ∈ A
  hzZ : z ∈ Z
  hole : ∀ y ∈ A, ∀ a ∈ Z, ∀ a' ∈ Z, (a + a' + y) % n ≠ c
  inj : c % (n/2) ≠ 0 → ∀ y ∈ Z, (y + n/2) % n ∉ Z
  h_lo : 3 ≤ h
  h_hi : h ≤ 252/73
  x_lo : 0 ≤ x
  x_hi : x ≤ 1/5
  vs_lo : 0 ≤ vs
  vs_hi : vs ≤ 1 - 3*x/2
  B1 : 12/67 ≤ B
  B2 : 1 - h/4 ≤ B
  vy_le : ∀ y ∈ Z, vy y ≤ vs
  bonus : ∀ y ∈ Z, vy y ≤ 1 - x/2 - b y
  special : ∀ y ∈ Z, (m*y) % n = c → vy y ≤ 1 - x/2 - h/m
  bx : ∀ y ∈ A, x ≤ b y
  word : ∀ W : List ℕ, (∀ y ∈ W, y ∈ A) → (W.sum + 2*z) % n = c → h + x - 2 + 2*vs ≤ (W.map b).sum

variable {n c m : ℕ}

structure Valid (D : Data n c m) (K L : Finset ℕ) : Prop where
  ZK : D.Z ⊆ K
  KL : K ⊆ L
  LA : L ⊆ D.A
  avoid : ∀ a ∈ D.Z, ∀ k ∈ K, ∀ l ∈ L, (a + k + l) % n ≠ c
  shift : ∀ i < n, ∀ k ∈ K, ∀ l ∈ L, (D.z + k + l + i) % n = c → D.h + D.x - 3 + D.vs ≤ D.b i

/-- six times the threshold score bound -/
def Phi (D : Data n c m) (K L : Finset ℕ) : ℝ :=
  ∑ i ∈ K, (1 - D.b i) + 2 * ∑ i ∈ L, (1 - D.b i) + (8 * L.card + D.A.card) * D.x / 6 +
    3 * ∑ y ∈ D.Z, D.vy y

/-- value of a certificate with `S = Σ pc_i π_i` -/
def VR (n m : ℕ) (kk ll t dd R Sp Q J S h x v : ℝ) : ℝ :=
  kk + 2*ll + R + Sp + 2*S + 3*Q + (-(Sp/m) - S - Q) * h + ((8*ll + dd)/6 - (R+Sp)/2 - S - Q - J) * x
    + (3*t - R - Sp - 2*S - Q) * v - 6 * n * max (12/67) (1 - h/4)

theorem VR_anti (n m : ℕ) (kk ll t dd R Sp Q J h x v : ℝ) (hY : 0 ≤ h + x - 2 + 2*v) {S S' : ℝ}
    (hS : S' ≤ S) : VR n m kk ll t dd R Sp Q J S h x v ≤ VR n m kk ll t dd R Sp Q J S' h x v := by
  unfold VR; nlinarith

/-! ## corner reductions -/

/-- an affine function on the trapezoid `0 ≤ x ≤ 1/5, 0 ≤ v ≤ 1-3x/2` is bounded by its vertices -/
theorem trap (α β γ x v : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/5) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 - 3*x/2)
    (h00 : α ≤ 0) (h01 : α + γ ≤ 0) (h10 : α + β/5 ≤ 0) (h11 : α + β/5 + γ*(7/10) ≤ 0) :
    α + β*x + γ*v ≤ 0 := by
  have ha : 0 ≤ 1 - 5*x := by linarith
  have hb : 0 ≤ 5*x := by linarith
  rcases le_or_gt γ 0 with hg | hg
  · have e : α + β*x = (1 - 5*x) * α + (5*x) * (α + β/5) := by ring
    have : (1 - 5*x) * α + (5*x) * (α + β/5) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h00) (mul_nonpos_of_nonneg_of_nonpos hb h10)
    nlinarith
  · have e : α + β*x + γ*(1 - 3*x/2) = (1 - 5*x) * (α + γ) + (5*x) * (α + β/5 + γ*(7/10)) := by ring
    have : (1 - 5*x) * (α + γ) + (5*x) * (α + β/5 + γ*(7/10)) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h01) (mul_nonpos_of_nonneg_of_nonpos hb h11)
    nlinarith

/-- the twelve-corner reduction for certificate values -/
theorem corner12 (n : ℕ) (c0 ch cx cv h x v : ℝ) (hh0 : 3 ≤ h) (hh1 : h ≤ 252/73)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1/5) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 - 3*x/2)
    (hc : ∀ hc ∈ ({3, 220/67, 252/73} : Finset ℝ), ∀ xv ∈ ({(0,0), (0,1), (1/5,0), (1/5,7/10)} : Finset (ℝ × ℝ)),
      c0 + ch*hc + cx*xv.1 + cv*xv.2 - 6*n*max (12/67) (1 - hc/4) ≤ 0) :
    c0 + ch*h + cx*x + cv*v - 6*n*max (12/67) (1 - h/4) ≤ 0 := by
  -- at a fixed `h0`, the value is affine in `(x,v)`
  have atH : ∀ h0 ∈ ({3, 220/67, 252/73} : Finset ℝ),
      c0 + ch*h0 - 6*n*max (12/67) (1 - h0/4) + cx*x + cv*v ≤ 0 := by
    intro h0 hh0'
    have := hc h0 hh0'
    apply trap _ cx cv x v hx0 hx1 hv0 hv1
    · have := this (0,0) (by simp); simp at this; linarith
    · have := this (0,1) (by simp); simp at this; linarith
    · have := this (1/5,0) (by simp); simp at this; linarith
    · have := this (1/5,7/10) (by simp); simp at this; linarith
  have h3 := atH 3 (by simp)
  have hs := atH (220/67) (by simp)
  have he := atH (252/73) (by simp)
  have m3 : max (12/67 : ℝ) (1 - 3/4) = 1 - 3/4 := by norm_num
  have ms : max (12/67 : ℝ) (1 - (220/67)/4) = 12/67 := by norm_num
  have me : max (12/67 : ℝ) (1 - (252/73)/4) = 12/67 := by norm_num
  rw [m3] at h3; rw [ms] at hs; rw [me] at he
  rcases le_or_gt h (220/67) with hle | hgt
  · have hm : max (12/67 : ℝ) (1 - h/4) = 1 - h/4 := max_eq_right (by linarith)
    rw [hm]
    -- affine in h on [3, h*]
    rcases le_or_gt (ch + 6*n/4) 0 with hsl | hsl
    · nlinarith
    · nlinarith
  · have hm : max (12/67 : ℝ) (1 - h/4) = 12/67 := max_eq_left (by linarith)
    rw [hm]
    rcases le_or_gt ch 0 with hsl | hsl
    · nlinarith
    · nlinarith


/-! ## the certificate bound -/

def aKn (K L : Finset ℕ) (i : ℕ) : ℕ := (if i ∈ K then 1 else 0) + (if i ∈ L then 2 else 0)

theorem sum_range_ite {S : Finset ℕ} (hS : S ⊆ range n) (f : ℕ → ℝ) :
    ∑ i ∈ range n, (if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]

theorem card_eq_sum {S : Finset ℕ} (hS : S ⊆ range n) :
    (S.card : ℝ) = ∑ i ∈ range n, (if i ∈ S then (1:ℝ) else 0) := by
  rw [sum_range_ite hS]; simp

theorem cert_bound (D : Data n c m) {K L : Finset ℕ} (hv : Valid D K L) {π : ℕ → ℝ}
    (hπ : ∀ i ∈ D.A, (D.h + D.x - 2 + 2*D.vs) * π i ≤ D.b i)
    (pc wc xc r sp : ℕ → ℕ)
    (h1 : ∀ i < n, pc i + wc i + xc i = aKn K L i + r i)
    (h2 : ∀ i < n, wc i ≠ 0 → ∃ k ∈ K, ∃ l ∈ L, (D.z + k + l + i) % n = c)
    (h3 : ∀ i < n, r i + sp i ≤ if i ∈ D.Z then 3 else 0)
    (h4 : ∀ i < n, sp i ≠ 0 → (m*i) % n = c)
    {dd : ℝ} (hdd : (D.A.card : ℝ) ≤ dd) :
    Phi D K L ≤ VR n m K.card L.card D.Z.card dd (∑ i ∈ range n, (r i : ℝ)) (∑ i ∈ range n, (sp i : ℝ))
      (∑ i ∈ range n, (wc i : ℝ)) (∑ i ∈ range n, (xc i : ℝ)) (∑ i ∈ range n, (pc i : ℝ) * π i)
      D.h D.x D.vs + 6 * n * max (12/67) (1 - D.h/4) := by
  have hLr : L ⊆ range n := hv.LA.trans D.hA
  have hKr : K ⊆ range n := hv.KL.trans hLr
  have hZr : D.Z ⊆ range n := D.hZA.trans D.hA
  set Y := D.h + D.x - 2 + 2*D.vs
  set W := D.h + D.x - 3 + D.vs
  -- per-index inequality
  have key : ∀ i ∈ range n,
      (if i ∈ K then 1 - D.b i else 0) + 2 * (if i ∈ L then 1 - D.b i else 0) +
        (if i ∈ D.Z then 3 * D.vy i else 0) ≤
      ((if i ∈ K then (1:ℝ) else 0) + 2 * (if i ∈ L then (1:ℝ) else 0)) - (pc i : ℝ) * (Y * π i)
        - (wc i : ℝ) * W - (xc i : ℝ) * D.x
        + ((if i ∈ D.Z then (3:ℝ) else 0) - r i - sp i) * D.vs + ((r i : ℝ) + sp i) * (1 - D.x/2)
        - (sp i : ℝ) * (D.h / m) := by
    intro i hi
    have hin := Finset.mem_range.mp hi
    have e1 := h1 i hin
    have e1' : ((pc i : ℝ) + wc i + xc i) = ((if i ∈ K then (1:ℝ) else 0) + 2 * (if i ∈ L then (1:ℝ) else 0)) + r i := by
      have := congrArg (fun t : ℕ => (t : ℝ)) e1
      simp only [aKn, Nat.cast_add] at this
      rw [this]
      split_ifs <;> norm_num
    have e3 := h3 i hin
    -- membership in A when some copy is present
    have memA : (pc i + wc i + xc i ≠ 0) → i ∈ D.A := by
      intro hne
      rw [e1] at hne
      by_cases hL : i ∈ L
      · exact hv.LA hL
      by_cases hK : i ∈ K
      · exact hv.LA (hv.KL hK)
      by_cases hZ : i ∈ D.Z
      · exact D.hZA hZ
      simp only [aKn, hL, hK, ite_false, add_zero] at hne
      simp only [hZ, ite_false] at e3
      omega
    have ha : (pc i : ℝ) * (Y * π i) ≤ (pc i : ℝ) * D.b i := by
      by_cases h0 : pc i = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (hπ i (memA (by omega))) (Nat.cast_nonneg _)
    have hb : (wc i : ℝ) * W ≤ (wc i : ℝ) * D.b i := by
      by_cases h0 : wc i = 0
      · simp [h0]
      · obtain ⟨k, hk, l, hl, he⟩ := h2 i hin h0
        exact mul_le_mul_of_nonneg_left (hv.shift i hin k hk l hl he) (Nat.cast_nonneg _)
    have hc : (xc i : ℝ) * D.x ≤ (xc i : ℝ) * D.b i := by
      by_cases h0 : xc i = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (D.bx i (memA (by omega))) (Nat.cast_nonneg _)
    have hd : (if i ∈ D.Z then 3 * D.vy i else 0) ≤
        ((if i ∈ D.Z then (3:ℝ) else 0) - r i - sp i) * D.vs + (r i : ℝ) * (1 - D.x/2 - D.b i)
          + (sp i : ℝ) * (1 - D.x/2 - D.h/m) := by
      by_cases hZ : i ∈ D.Z
      · simp only [hZ, ite_true] at e3 ⊢
        have hrs : ((r i : ℝ) + sp i) ≤ 3 := by exact_mod_cast e3
        have q1 : (3 - (r i : ℝ) - sp i) * D.vy i ≤ (3 - (r i : ℝ) - sp i) * D.vs :=
          mul_le_mul_of_nonneg_left (D.vy_le i hZ) (by linarith)
        have q2 : (r i : ℝ) * D.vy i ≤ (r i : ℝ) * (1 - D.x/2 - D.b i) :=
          mul_le_mul_of_nonneg_left (D.bonus i hZ) (Nat.cast_nonneg _)
        have q3 : (sp i : ℝ) * D.vy i ≤ (sp i : ℝ) * (1 - D.x/2 - D.h/m) := by
          by_cases h0 : sp i = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (D.special i hZ (h4 i hin h0)) (Nat.cast_nonneg _)
        nlinarith
      · simp only [hZ, ite_false] at e3 ⊢
        have hr : r i = 0 := by omega
        have hs : sp i = 0 := by omega
        simp [hr, hs]
    have hsplit : (if i ∈ K then 1 - D.b i else 0) + 2 * (if i ∈ L then 1 - D.b i else 0) =
        ((if i ∈ K then (1:ℝ) else 0) + 2 * (if i ∈ L then (1:ℝ) else 0)) * (1 - D.b i) := by
      split_ifs <;> ring
    rw [hsplit]
    have e2 : ((if i ∈ K then (1:ℝ) else 0) + 2 * (if i ∈ L then (1:ℝ) else 0)) * (1 - D.b i) =
        ((if i ∈ K then (1:ℝ) else 0) + 2 * (if i ∈ L then (1:ℝ) else 0)) -
          ((pc i : ℝ) * D.b i + (wc i : ℝ) * D.b i + (xc i : ℝ) * D.b i) + (r i : ℝ) * D.b i := by
      rw [show ((if i ∈ K then (1:ℝ) else 0) + 2 * (if i ∈ L then (1:ℝ) else 0)) =
        (pc i : ℝ) + wc i + xc i - r i by linarith]
      ring
    rw [e2]
    have e4 : (r i : ℝ) * (1 - D.x/2 - D.b i) = (r i : ℝ) * (1 - D.x/2) - (r i : ℝ) * D.b i := by ring
    have e5 : (sp i : ℝ) * (1 - D.x/2 - D.h/m) = (sp i : ℝ) * (1 - D.x/2) - (sp i : ℝ) * (D.h/m) := by ring
    have e6 : ((r i : ℝ) + sp i) * (1 - D.x/2) = (r i : ℝ) * (1 - D.x/2) + (sp i : ℝ) * (1 - D.x/2) := by ring
    linarith
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [sum_range_ite hKr, sum_range_ite hLr, sum_range_ite hZr, ← card_eq_sum hKr, ← card_eq_sum hLr] at hsum
  have hz3 : (∑ x ∈ range n, if x ∈ D.Z then (3:ℝ) else 0) = 3 * D.Z.card := by
    rw [sum_range_ite hZr]; simp [mul_comm]
  have hpc : ∑ i ∈ range n, (pc i : ℝ) * (Y * π i) = Y * ∑ i ∈ range n, (pc i : ℝ) * π i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hz3, hpc, ← Finset.mul_sum] at hsum
  have hx := mul_le_mul_of_nonneg_right hdd D.x_lo
  unfold Phi VR
  simp only [Y, W] at hsum
  linear_combination hsum + (1/6 : ℝ) * hx

end Shortcut.W8T.PG.Core
