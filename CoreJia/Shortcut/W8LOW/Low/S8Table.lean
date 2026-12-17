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


/-! # W8LOW: the candidate table of Proposition 8.65 (`s8verify.py`)

`candB n e r J t` is the integer screen of the paper (s8.8.txt:50): (L1) with the `n = 6` fixed-point bound,
(L2) `J < (n+3)(r+e)/2`, (L3) when `e = 1`, the divisibility `J ∣ I` for `n = 6, 7` (with `I = J` when `e = 1`),
and (L4) with `h_* = max_{j ∣ J, j < r, (n-1)j ≤ J} (j - r mod j)`.  For `6 ≤ n ≤ 12` and `r ≤ 18` the
survivors are exactly the 46 rows `rows n` (W2: 94 checked, 46 survive). -/

set_option autoImplicit false

namespace Shortcut.W8LOW.Low

/-- `h_*` of (L4). -/
def hstar (n r J : ℕ) : ℕ :=
  ((List.range r).filter fun j => decide (1 ≤ j ∧ J % j = 0 ∧ (n - 1) * j ≤ J)).foldl
    (fun m j => max m (j - r % j)) 0

/-- the possible indices `I` for `n = 6, 7` -/
def orders (n : ℕ) : List ℕ :=
  if n = 6 then [8, 9, 16, 18, 24, 25, 27] else if n = 7 then [9, 16, 18, 25, 27] else []

/-- the integer screen of Proposition 8.65 -/
def candB (n e r J t : ℕ) : Bool :=
  decide (e ≤ 1 ∧ 2 ≤ r ∧ r ≤ 18 ∧ 1 ≤ t ∧ t ≤ r ∧
    (n - 2) * (r - 1) + 2 * t + (if n = 6 then Nat.gcd 2 J else 0) ≤ J ∧
    2 * J < (r + e) * (n + 3) ∧
    (e = 1 → r < n + 3 → (n + 1) * (n + 2) < 2 * ((n + 3) * r - J)) ∧
    ((n = 6 ∨ n = 7) → ∃ I ∈ orders n, J ∣ I ∧ (e = 1 → I = J)) ∧
    (4 * J < (n + 3) * (r + 2 * t + hstar n r J) ∨ 8 * J < (n + 3) * (3 * r + t)))

/-- enumeration as in `s8verify.py` -/
def enum (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  [0, 1].flatMap fun e => (List.range' 2 17).flatMap fun r =>
    (List.range' ((n - 2) * (r - 1) + 2) ((r + e) * (n + 3) / 2 + 1 - ((n - 2) * (r - 1) + 2))).flatMap
      fun J => (List.range' 1 r).filterMap fun t => if candB n e r J t then some (e, r, J, t) else none

/-- the 46 surviving rows `(e, r, J, t)` -/
def rows : ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 6 => [(0, 2, 8, 1), (0, 3, 12, 1), (0, 4, 16, 1), (0, 6, 24, 1), (0, 6, 25, 1), (0, 6, 25, 2), (1, 6, 24, 1), (1, 6, 25, 1), (1, 6, 25, 2)]
  | 7 => [(0, 2, 8, 1), (0, 2, 9, 1), (0, 2, 9, 2), (0, 4, 18, 1), (0, 6, 27, 1)]
  | 8 => [(0, 2, 8, 1), (0, 2, 9, 1), (0, 2, 10, 1), (0, 2, 10, 2), (0, 3, 14, 1), (0, 3, 15, 1), (0, 3, 16, 1), (0, 3, 16, 2), (0, 4, 20, 1), (0, 4, 21, 1)]
  | 9 => [(0, 2, 9, 1), (0, 2, 10, 1), (0, 2, 11, 1), (0, 2, 11, 2), (0, 3, 16, 1), (0, 3, 17, 1)]
  | 10 => [(0, 2, 10, 1), (0, 2, 11, 1), (0, 2, 12, 1), (0, 2, 12, 2), (0, 3, 18, 1), (0, 3, 19, 1)]
  | 11 => [(0, 2, 11, 1), (0, 2, 12, 1), (0, 2, 13, 1), (0, 2, 13, 2), (0, 3, 20, 1)]
  | 12 => [(0, 2, 12, 1), (0, 2, 13, 1), (0, 2, 14, 1), (0, 2, 14, 2), (0, 3, 22, 1)]
  | _ => []

theorem enum_6 : enum 6 = rows 6 := by decide +kernel
theorem enum_7 : enum 7 = rows 7 := by decide +kernel
theorem enum_8 : enum 8 = rows 8 := by decide +kernel
theorem enum_9 : enum 9 = rows 9 := by decide +kernel
theorem enum_10 : enum 10 = rows 10 := by decide +kernel
theorem enum_11 : enum 11 = rows 11 := by decide +kernel
theorem enum_12 : enum 12 = rows 12 := by decide +kernel

theorem mem_enum {n e r J t : ℕ} (hn : 3 ≤ n) (h : candB n e r J t = true) : (e, r, J, t) ∈ enum n := by
  have hc := h
  unfold candB at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨he, hr2, hr18, ht1, htr, hL1, hL2, -, -, -⟩ := h
  unfold enum
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range', List.mem_cons, List.not_mem_nil]
  refine ⟨e, by omega, r, ⟨r - 2, by omega, by omega⟩, J, ⟨J - ((n - 2) * (r - 1) + 2), ?_, ?_⟩,
    t, ⟨t - 1, by omega, by omega⟩, ?_⟩
  · have : 2 * J < (r + e) * (n + 3) := hL2
    have h2 : J ≤ (r + e) * (n + 3) / 2 := by omega
    have h3 : (n - 2) * (r - 1) + 2 ≤ J := by
      have : 2 ≤ 2 * t := by omega
      split_ifs at hL1 <;> omega
    omega
  · have h3 : (n - 2) * (r - 1) + 2 ≤ J := by
      have : 2 ≤ 2 * t := by omega
      split_ifs at hL1 <;> omega
    omega
  · simp [hc]

/-- **The table of Proposition 8.65.** -/
theorem s8_table {n e r J t : ℕ} (hn6 : 6 ≤ n) (hn12 : n ≤ 12) (h : candB n e r J t = true) :
    (e, r, J, t) ∈ rows n := by
  have hm := mem_enum (by omega) h
  interval_cases n
  · rwa [enum_6] at hm
  · rwa [enum_7] at hm
  · rwa [enum_8] at hm
  · rwa [enum_9] at hm
  · rwa [enum_10] at hm
  · rwa [enum_11] at hm
  · rwa [enum_12] at hm

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.s8_table
