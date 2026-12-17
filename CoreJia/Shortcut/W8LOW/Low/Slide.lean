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

@[expose] public section


/-! # W8LOW: the sliding bounds of `lem:cj-d23-classarea`(iii) and `lem:cj-d23-classrows`(c),(d)

Real-variable cores (the class-score function `F_y(v) = I·sc_H(y;v)` enters only through the two hypotheses).
`F v ≤ max 0 (v - b)` (class area with birth `b`) and `F v - F (v - a) ≤ κ` (strip bound) on `[b, y]`. -/

set_option autoImplicit false

namespace Shortcut.W8LOW.Low

/-- generic sliding induction: if `F v ≤ max 0 (v-b)` and `F v - F(v-a) ≤ o·a` on `[b, y]` with `0 ≤ o ≤ 1`, then
`F v ≤ o (v-b) + o(1-o) a` on `[b, y]`. -/
theorem slide (F : ℝ → ℝ) {a b y o : ℝ} (ha : 0 < a) (ho0 : 0 ≤ o) (ho1 : o ≤ 1)
    (harea : ∀ v, v ≤ y → F v ≤ max 0 (v - b))
    (hstrip : ∀ v, b ≤ v → v ≤ y → F v - F (v - a) ≤ o * a) :
    ∀ v, b ≤ v → v ≤ y → F v ≤ o * (v - b) + o * (1 - o) * a := by
  -- induction on `N` with `v - b < N a`
  have key : ∀ N : ℕ, ∀ v, b ≤ v → v ≤ y → v - b < N * a → F v ≤ o * (v - b) + o * (1 - o) * a := by
    intro N
    induction N with
    | zero => intro v hv _ hN; simp at hN; linarith
    | succ N ih =>
      intro v hbv hvy hN
      have hs := hstrip v hbv hvy
      rcases lt_or_ge (v - a) b with hlt | hge
      · -- base: `F(v-a) ≤ 0`, so `F v ≤ min(v-b, o a)`
        have h0 : F (v - a) ≤ 0 := by
          have := harea (v - a) (by linarith)
          rwa [max_eq_left (by linarith)] at this
        have h1 : F v ≤ v - b := by
          have := harea v hvy
          rwa [max_eq_right (by linarith)] at this
        have h2 : F v ≤ o * a := by linarith
        rcases le_total (v - b) (o * a) with hc | hc
        · -- `F v ≤ v - b ≤ o(v-b) + o(1-o)a` since `(1-o)(v-b) ≤ (1-o) o a`
          have : (1 - o) * (v - b) ≤ (1 - o) * (o * a) := mul_le_mul_of_nonneg_left hc (by linarith)
          nlinarith
        · -- `F v ≤ o a ≤ o(v-b) + o(1-o)a` since `o·o a ≤ o (v-b)`
          have : o * (o * a) ≤ o * (v - b) := mul_le_mul_of_nonneg_left hc ho0
          nlinarith
      · have hN' : (v - a) - b < N * a := by push_cast at hN; linarith
        have := ih (v - a) hge (by linarith) hN'
        nlinarith
  intro v hbv hvy
  obtain ⟨N, hN⟩ := Archimedean.arch (v - b) ha
  exact key (N + 1) v hbv hvy (by
    have : v - b ≤ N * a := by simpa [nsmul_eq_mul] using hN
    push_cast; nlinarith)

/-- **`lem:cj-d23-classarea`(iii) / `classrows`(c) core**: strip bound `a/2` gives `F v ≤ (v-b)/2 + a/4`. -/
theorem slide_half (F : ℝ → ℝ) {a b y : ℝ} (ha : 0 < a)
    (harea : ∀ v, v ≤ y → F v ≤ max 0 (v - b))
    (hstrip : ∀ v, b ≤ v → v ≤ y → F v - F (v - a) ≤ a / 2) :
    ∀ v, b ≤ v → v ≤ y → F v ≤ (v - b) / 2 + a / 4 := by
  intro v hbv hvy
  have := slide F (o := 1 / 2) ha (by norm_num) (by norm_num) harea
    (fun v h1 h2 => by have := hstrip v h1 h2; linarith) v hbv hvy
  linarith

/-- `lem:cj-d23-classarea`(iii): with birth `b = a` and `a ≤ y`, `F y ≤ y/2 - a/4`. -/
theorem classarea_iii (F : ℝ → ℝ) {a y : ℝ} (ha : 0 < a) (hay : a ≤ y)
    (harea : ∀ v, v ≤ y → F v ≤ max 0 (v - a))
    (hstrip : ∀ v, a ≤ v → v ≤ y → F v - F (v - a) ≤ a / 2) : F y ≤ y / 2 - a / 4 := by
  have := slide_half F ha harea hstrip y hay le_rfl
  linarith

/-- `lem:cj-d23-classrows`(d), second claim: occupancy `o ≤ 1/2`, birth `β ≥ a` ⇒ `F d ≤ o d`. -/
theorem classrows_d (F : ℝ → ℝ) {a β d o : ℝ} (ha : 0 < a) (ho0 : 0 ≤ o) (ho1 : o ≤ 1)
    (haβ : a ≤ β) (hβd : β ≤ d)
    (harea : ∀ v, v ≤ d → F v ≤ max 0 (v - β))
    (hstrip : ∀ v, β ≤ v → v ≤ d → F v - F (v - a) ≤ o * a) : F d ≤ o * d := by
  have h := slide F ha ho0 ho1 harea hstrip d hβd le_rfl
  -- `o(d-β) + o(1-o)a ≤ o(d-β) + o a ≤ o d`
  have h1 : o * (1 - o) * a ≤ o * a := by
    have : o * (1 - o) ≤ o := by nlinarith
    nlinarith
  have h2 : o * (d - β) + o * a ≤ o * d := by nlinarith
  linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.slide
#print axioms Shortcut.W8LOW.Low.classarea_iii
#print axioms Shortcut.W8LOW.Low.classrows_d
