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
public import Shortcut.W8LOW.P8.Defs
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


/-! # W8LOW: the window system of Proposition 8.158 (interface between the model and `p8final`)

Normalised units (`a = 1`). True data: `u = d/a ≥ 1`, `h = 1/d`; window function `wf t` (occupancy of the
last clock strip below time `t`, `w(t)` of the paper) and score `Fs t = F(t)/a`; window `i` sits at the true time
`t_i = u - i`. The checker works with `U ≥ u`, `H ≤ h` (row parameters) and `v_i = U - i ≥ t_i`.

`Legal ts` (a list of times with multiplicity): `ts.length ≤ ⌊H⌋` (automatic since `kd ≤ 1`) or
`∑ ts ≤ h u + 1` (the true window condition `∑ times ≤ 1 + a`).

The fields are exactly the claims of the paper's proof of 8.158 (s8.8.txt:152–193): each one is a consequence of
§8.7 (windows 8.136–8.140, prefix rank 8.181 + 8.168(i), prime index 8.178, excluded indices 8.164, reflection)
for an unpaid model; proving them from a model is the analytic part (not done here). -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- the support lower bound `R(x,y)` (as used by the checker: the `y/(x-1)` term only for `x < 2`) -/
noncomputable def rankR (M : ℕ) (x y : ℝ) : ℝ :=
  if x ≤ 1 then (if y ≤ 0 then 0 else 2)
  else max 0 (max (2 * y / x - max 0 (1 - 2 / x) / M) (if x < 2 then y / (x - 1) else 0))

/-- the multiplicity pairs for which the paper establishes `C_{m,t}` -/
def pairUsed (L m t : ℕ) : Prop := m + t ≤ 8 ∨ (m = t ∧ (m = 5 ∨ m = 6) ∧ 7 < L)

/-- The window system of one parameter row `(M,H,B,L)` (coefficients `C`) at the true point `(u,h)`. -/
structure Sys (C : Coef) (M L : ℕ) (H B : ℝ) (u h U : ℝ) (wf Fs : ℝ → ℝ) : Prop where
  one_le_u : 1 ≤ u
  /-- `k ≤ r = ⌊H⌋` copies are automatically legal (`kd ≤ 1`; every row has `r ≤ h`) -/
  floorH_le_h : (⌊H⌋₊ : ℝ) ≤ h
  wf_nn : ∀ t, 0 ≤ wf t
  /-- the normalisation `U ≥ u` of the paper (s8.8.txt:152) -/
  u_le_U : u ≤ U
  relax : ∀ k : ℕ, ⌊H⌋₊ + 1 ≤ k → ((k : ℝ) - h) * u ≤ ((k : ℝ) - H) * U
  /-- `F(d)/a > B·U` (unpaid) -/
  mass : B * U < ∑ i ∈ range ⌊U⌋₊, wf (u - i)
  /-- the score telescopes over the windows -/
  score : ∀ i : ℕ, Fs (u - i) = ∑ s ∈ Ico i ⌊u⌋₊, wf (u - s)
  /-- strips are monotone in time (8.169(i)) -/
  mono : ∀ s t, s ≤ t → t ≤ u → wf s ≤ wf t
  /-- nothing before the first clock -/
  zero : ∀ t, t ≤ 1 → wf t = 0 ∧ Fs t = 0
  /-- (F1) `k` legal copies of `t`: window `≤ P_k`, score `≤ D_k (t-1)` (and the window is below the score) -/
  capP : ∀ (k : ℕ) (t : ℝ), 2 ≤ k → k ≤ 60 → t ≤ u → (k ≤ ⌊H⌋₊ ∨ k * t ≤ h * u + 1) → wf t ≤ C.p k
  capD : ∀ (k : ℕ) (t : ℝ), 3 ≤ k → k ≤ 60 → t ≤ u → (k ≤ ⌊H⌋₊ ∨ k * t ≤ h * u + 1) → 1 ≤ t →
    wf t ≤ Fs t ∧ Fs t ≤ C.d k * (t - 1)
  /-- (F2) slope: score and window grow at most with slope `D_k` below a legal time -/
  slope : ∀ (k : ℕ) (s t : ℝ), 3 ≤ k → k ≤ 60 → t ≤ u → (k ≤ ⌊H⌋₊ ∨ k * t ≤ h * u + 1) → s ≤ t →
    wf t - wf s ≤ C.d k * (t - s) ∧ Fs t - Fs s ≤ C.d k * (t - s)
  /-- (F2') the periodic-branch bound at a legal time -/
  period : ∀ (j : ℕ) (s : ℝ), 2 ≤ j → j ≤ 60 → s ≤ u → (j ≤ ⌊H⌋₊ ∨ j * s ≤ h * u + 1) →
    wf s ≤ max (1 / (j : ℝ)) (min (C.p j) (C.d (j + 2) * max 0 (s - 1)))
  /-- (F3a) supports are at most one -/
  rank_le : ∀ (t y : ℝ), t ≤ u → y ≤ Fs t → rankR M t y ≤ 1
  /-- (F3b) `P_j^0`: a large window forces a small support -/
  rank_P0 : ∀ (j : ℕ) (s y : ℝ), 2 ≤ j → j ≤ 60 → s ≤ u → (j ≤ ⌊H⌋₊ ∨ j * s ≤ h * u + 1) → y ≤ Fs s →
    (C.p j : ℝ) < rankR M s y → wf s ≤ C.f j
  /-- (F3c) two legal windows with multiplicities `m,t`, only for the pairs used by the paper (`m+t ≤ 8`, and
  `m = t ∈ {5,6}` when `L > 7`); legality after dropping copies at nonpositive times -/
  pairC : ∀ (m t : ℕ) (s1 s2 : ℝ), 1 ≤ m → 1 ≤ t → pairUsed L m t → s1 ≤ u → s2 ≤ u →
    (m + t ≤ ⌊H⌋₊ ∨ m * max 0 s1 + t * max 0 s2 ≤ h * u + 1) →
    m * wf s1 + t * wf s2 ≤ C.bnd M L m t
  /-- (F3c') if the support-weighted sum exceeds `C_{m,t}`, the window-weighted sum is at most one -/
  pair1 : ∀ (m t : ℕ) (s1 s2 y1 y2 : ℝ), 1 ≤ m → 1 ≤ t → pairUsed L m t → s1 ≤ u → s2 ≤ u →
    (m + t ≤ ⌊H⌋₊ ∨ m * max 0 s1 + t * max 0 s2 ≤ h * u + 1) → y1 ≤ Fs s1 → y2 ≤ Fs s2 →
    (C.bnd M L m t : ℝ) < m * rankR M s1 y1 + t * rankR M s2 y2 → m * wf s1 + t * wf s2 ≤ 1

end Shortcut.W8LOW.P8
