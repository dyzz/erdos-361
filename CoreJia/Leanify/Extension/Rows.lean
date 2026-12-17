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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


/-!
# Arithmetic dense rows for the extension bound (prime kernel `p ≥ 5`, any target)

`ExtRows p lo hi T Hh d L V I R` collects the rows that the actual counted layers `L_i`, `V_r`
of a relative source satisfy in the dense regime `L_0 ≥ T(d) > d/2`, for an *arbitrary*
target (no SHORT), with B5 used only on the base `H` (HALF bound `Hh`, CUT). `I`, `R` are the
highest positive ordinary / safe counted layers. Every field is proved from the source in
`Leanify.Extension.SourceRows`.

The two pieces used (see `THEORY.md`):
* piece A: `d ∈ [1/3, 17/36]`, `T = (8d-1)/10 = 2 P5(d)`, `Hh = (5d-1)/6`;
* piece B: `d ∈ [17/36, 1/2]`, `T = 2d - 2/3 = 2(d - 1/3)`, `Hh = 11d/10 - 3/10`.

`ExtArithA p`, `ExtArithB p`: "these rows force `S ≤ p T`" (pure LP statements).
`CoarseA/B N m0`: the grid certificate statements for the tail `p - 1 ≥ m0`.
-/

set_option autoImplicit false

namespace Leanify.Extension

structure ExtRows (p : ℕ) (lo hi T Hh d : ℝ) (L V : ℕ → ℝ) (I R : ℕ) : Prop where
  w1 : lo ≤ d
  w2 : d ≤ hi
  hI : I ≤ p - 1
  hRm : R < p - 1
  hRI : R ≤ I
  L_nonneg : ∀ i, 0 ≤ L i
  V_nonneg : ∀ i, 0 ≤ V i
  L_zero : ∀ i, I < i → L i = 0
  V_zero : ∀ r, R < r → V r = 0
  Lmon : ∀ i, L (i + 1) ≤ L i
  Vmon : ∀ i, V (i + 1) ≤ V i
  contain : ∀ i, V i ≤ L i
  dense : T ≤ L 0
  boxL : ∀ i, L i ≤ d
  boxV : ∀ i, V i ≤ d
  bm : ∀ i j, L i + L j ≤ d + L (min (i + j) (p - 1))
  safeBM : ∀ r s, V r + L s ≤ d + V (min (r + s) (p - 1))
  pair : ∀ r s, r ≤ R → s ≤ I → p - 1 ≤ r + s → V r + L s + L 0 ≤ 2 * d - 1 / 2
  word2 : ∀ r i j, r ≤ R → i ≤ I → j ≤ I → p - 1 ≤ r + i + j →
    V r + L i + L j + L 0 ≤ 4 * d - 1
  wordk : ∀ r k s, r ≤ R → s ≤ I → 3 ≤ k → k ≤ 7 → p - 1 ≤ r + k * s →
    V r + k * L s + L 0 ≤ (k + 2) * d - 1
  half : ∀ r s, r ≤ R → p - 1 ≤ r + 2 * s → L s ≤ Hh
  cut : ∀ r k s, r ≤ R → 3 ≤ k → k ≤ 5 → p - 1 ≤ r + k * s → k * L s ≤ (k + 1) * d - 1

/-- Piece A rows: `[1/3, 17/36]`. -/
abbrev RowsA (p : ℕ) (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ) : Prop :=
  ExtRows p (1 / 3) (17 / 36) ((8 * d - 1) / 10) ((5 * d - 1) / 6) d L V I R

/-- Piece B rows: `[17/36, 1/2]`. -/
abbrev RowsB (p : ℕ) (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ) : Prop :=
  ExtRows p (17 / 36) (1 / 2) (2 * d - 2 / 3) (11 * d / 10 - 3 / 10) d L V I R

def ExtArithA (p : ℕ) : Prop :=
  ∀ (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ), RowsA p d L V I R →
    ∑ i ∈ Finset.range p, (L i + V i) ≤ p * ((8 * d - 1) / 10)

def ExtArithB (p : ℕ) : Prop :=
  ∀ (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ), RowsB p d L V I R →
    ∑ i ∈ Finset.range p, (L i + V i) ≤ p * (2 * d - 2 / 3)

/-- Grid certificate statement, piece A (`N + 1` levels, tail `m ≥ m0`). -/
def CoarseA (N m0 : ℕ) : Prop :=
  ∀ (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ), RowsA (N + 1) d L V I R →
    ∑ a ∈ Finset.range N, (L a + V a) + (N / (m0 : ℝ)) * (L 0 + V 0 - (8 * d - 1) / 10) ≤
      N * ((8 * d - 1) / 10)

/-- Grid certificate statement, piece B. -/
def CoarseB (N m0 : ℕ) : Prop :=
  ∀ (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ), RowsB (N + 1) d L V I R →
    ∑ a ∈ Finset.range N, (L a + V a) + (N / (m0 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤
      N * (2 * d - 2 / 3)

/-- Truncating a sum at the support. -/
theorem sum_support {L : ℕ → ℝ} {I n : ℕ} (hL : ∀ i, I < i → L i = 0) (hI : I < n) :
    ∑ i ∈ Finset.range n, L i = ∑ i ∈ Finset.range (I + 1), L i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = (I + 1) + k := ⟨n - (I + 1), by omega⟩
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range k, L (I + 1 + x) = 0 :=
    Finset.sum_eq_zero fun x _ => hL _ (by omega)
  rw [this, add_zero]

end Leanify.Extension
