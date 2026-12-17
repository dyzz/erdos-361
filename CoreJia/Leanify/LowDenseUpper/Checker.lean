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
# Computable certificate checker for the dense window `[1/4,1/3]` (J = M specialization)

Everything here is integer arithmetic with structural recursion, so that the kernel can
evaluate `check… = true` by `decide +kernel` on large literal certificates.

Variables are the layer masses `L 0, …, L I` (support `I`, `2I < m`).  A `Row` names one
source inequality `∑ coef i * L i ≤ alpha * d + beta` (see `Leanify.LowDenseUpper.row_valid`).
-/

set_option autoImplicit false

namespace Leanify.LowDenseUpper

/-- A word is a list of `(letter, multiplicity)` pairs. -/
abbrev Word := List (ℕ × ℕ)

inductive Row where
  /-- `L i ≤ d` -/
  | box (i : ℕ)
  /-- `L (i+1) - L i ≤ 0` -/
  | nest (i : ℕ)
  /-- `-2 L 0 ≤ -d` -/
  | dense
  /-- `L i + L j - L (min (i+j) m) ≤ d` -/
  | bm (i j : ℕ)
  /-- `2 L 0 + ∑_w L ≤ (|w|+2) d - 1` -/
  | birth (w : Word)
  /-- `L 0 + ∑_w L ≤ d` (`|w| ≤ 3`) or `≤ (|w|+1) d - 1` (`|w| ≥ 4`) -/
  | word (w : Word)
  deriving Repr

def wcount : Word → ℕ → ℕ
  | [], _ => 0
  | p :: w, i => (if p.1 = i then p.2 else 0) + wcount w i

def wlen : Word → ℕ
  | [] => 0
  | p :: w => p.2 + wlen w

def wsum : Word → ℕ
  | [] => 0
  | p :: w => p.1 * p.2 + wsum w

/-- all letters of the word are `≤ I` -/
def wletters (I : ℕ) : Word → Bool
  | [] => true
  | p :: w => decide (p.1 ≤ I) && wletters I w

def ind (a b : ℕ) : ℤ := if a = b then 1 else 0

def coef (m : ℕ) : Row → ℕ → ℤ
  | .box j, i => ind i j
  | .nest j, i => ind i (j + 1) - ind i j
  | .dense, i => -2 * ind i 0
  | .bm j k, i => ind i j + ind i k - ind i (min (j + k) m)
  | .birth w, i => 2 * ind i 0 + (wcount w i : ℤ)
  | .word w, i => ind i 0 + (wcount w i : ℤ)

def alpha : Row → ℤ
  | .box _ => 1
  | .nest _ => 0
  | .dense => -1
  | .bm _ _ => 1
  | .birth w => (wlen w : ℤ) + 2
  | .word w => if wlen w ≤ 3 then 1 else (wlen w : ℤ) + 1

def beta : Row → ℤ
  | .box _ => 0
  | .nest _ => 0
  | .dense => 0
  | .bm _ _ => 0
  | .birth _ => -1
  | .word w => if wlen w ≤ 3 then 0 else -1

def rowOK (m I : ℕ) : Row → Bool
  | .box j => decide (j ≤ I)
  | .nest j => decide (j + 1 ≤ I)
  | .dense => true
  | .bm j k => decide (j ≤ I) && decide (k ≤ I)
  | .birth w => wletters I w && decide (m ≤ wsum w)
  | .word w => wletters I w && decide (m ≤ wsum w)

/-- One leaf: weights `w_k / den`. -/
structure Leaf where
  den : ℕ
  rows : List (Row × ℕ)

def covSum (m : ℕ) (i : ℕ) : List (Row × ℕ) → ℤ
  | [] => 0
  | rw :: rs => (rw.2 : ℤ) * coef m rw.1 i + covSum m i rs

def alphaSum : List (Row × ℕ) → ℤ
  | [] => 0
  | rw :: rs => (rw.2 : ℤ) * alpha rw.1 + alphaSum rs

def betaSum : List (Row × ℕ) → ℤ
  | [] => 0
  | rw :: rs => (rw.2 : ℤ) * beta rw.1 + betaSum rs

def allRowsOK (m I : ℕ) : List (Row × ℕ) → Bool
  | [] => true
  | rw :: rs => rowOK m I rw.1 && allRowsOK m I rs

/-- coverage `covSum i ≥ den` for all `i ≤ I` (checked for `i = I, I-1, …, 0`) -/
def coverOK (m : ℕ) (den : ℤ) (rs : List (Row × ℕ)) : ℕ → Bool
  | 0 => decide (den ≤ covSum m 0 rs)
  | i + 1 => decide (den ≤ covSum m (i + 1) rs) && coverOK m den rs i

/-- A budget is the affine function `(ba * d + bb) / bd`. -/
structure Budget where
  ba : ℤ
  bb : ℤ
  bd : ℕ

/-- endpoint check at `d = x.1 / x.2` -/
def endOK (A B : ℤ) (den : ℕ) (b : Budget) (x : ℕ × ℕ) : Bool :=
  decide ((A * x.1 + B * x.2) * b.bd ≤ (den : ℤ) * (b.ba * x.1 + b.bb * x.2))

def checkLeaf (m I : ℕ) (lo hi : ℕ × ℕ) (b : Budget) (lf : Leaf) : Bool :=
  decide (0 < lf.den) && allRowsOK m I lf.rows && coverOK m lf.den lf.rows I &&
    endOK (alphaSum lf.rows) (betaSum lf.rows) lf.den b lo &&
    endOK (alphaSum lf.rows) (betaSum lf.rows) lf.den b hi

/-- leaves for supports `I, I+1, …` until `2I ≥ m` -/
def checkLeaves (m : ℕ) (lo hi : ℕ × ℕ) (b : Budget) : ℕ → List Leaf → Bool
  | I, [] => decide (m ≤ 2 * I)
  | I, lf :: rest => checkLeaf m I lo hi b lf && checkLeaves m lo hi b (I + 1) rest

/-! ## Budget codes -/

/-- Exact `E` on `[1/4,1/3]`: piece `k` is `[lo,hi]`, value `s d + cn/cd`. -/
structure Piece where
  lo : ℕ × ℕ
  hi : ℕ × ℕ
  s : ℕ
  cn : ℤ
  cd : ℕ

def pieces : List Piece :=
  [⟨(1, 4), (79, 280), 0, 1, 20⟩, ⟨(79, 280), (2, 7), 1, -13, 56⟩,
   ⟨(2, 7), (921, 3080), 0, 3, 56⟩, ⟨(921, 3080), (3, 10), 1, -27, 110⟩,
   ⟨(3, 10), (67, 220), 0, 3, 55⟩, ⟨(67, 220), (1, 3), 1, -1, 4⟩]

inductive Code where
  /-- `E` piece number `k` -/
  | E (k : ℕ)
  /-- staircase partial sum with `J` terms -/
  | P (J : ℕ)

/-- `x ≤ y` for nonnegative fractions -/
def fle (x y : ℕ × ℕ) : Bool := decide (x.1 * y.2 ≤ y.1 * x.2)

def inPiece (lo hi : ℕ × ℕ) (pc : Piece) : Bool := fle pc.lo lo && fle hi pc.hi

/-- prime kind, `p = m + 1`: budget `p * E_k(d)` or `J d - J(J-1)/(2m)` -/
def primeBudget (m : ℕ) : Code → Option Budget
  | .E k => match pieces[k]? with
    | some pc => some ⟨((m + 1 : ℕ) : ℤ) * pc.s * pc.cd, ((m + 1 : ℕ) : ℤ) * pc.cn, pc.cd⟩
    | none => none
  | .P J => some ⟨2 * (m : ℤ) * J, -((J : ℤ) * ((J : ℤ) - 1)), 2 * m⟩

def primeCodeOK (m : ℕ) (lo hi : ℕ × ℕ) : Code → Bool
  | .E k => match pieces[k]? with
    | some pc => inPiece lo hi pc
    | none => false
  | .P J => decide (1 ≤ J) && decide (J ≤ m)

/-- grid kind `(n, P0)`: budget `n (P0 E_k(d) - d) / (P0 - 1)` -/
def gridBudget (n P0 : ℕ) : Code → Option Budget
  | .E k => match pieces[k]? with
    | some pc => some ⟨(n : ℤ) * ((P0 : ℤ) * pc.s - 1) * pc.cd, (n : ℤ) * P0 * pc.cn,
        (P0 - 1) * pc.cd⟩
    | none => none
  | .P _ => none

def gridCodeOK (lo hi : ℕ × ℕ) : Code → Bool
  | .E k => match pieces[k]? with
    | some pc => inPiece lo hi pc
    | none => false
  | .P _ => false

structure Seg where
  lo : ℕ × ℕ
  hi : ℕ × ℕ
  code : Code
  leaves : List Leaf

def checkSegWith (m : ℕ) (bud : Code → Option Budget) (codeOK : ℕ × ℕ → ℕ × ℕ → Code → Bool)
    (s : Seg) : Bool :=
  decide (0 < s.lo.2) && decide (0 < s.hi.2) && fle s.lo s.hi && codeOK s.lo s.hi s.code &&
    match bud s.code with
    | some b => decide (0 < b.bd) && checkLeaves m s.lo s.hi b 0 s.leaves
    | none => false

def checkChain (m : ℕ) (bud : Code → Option Budget) (codeOK : ℕ × ℕ → ℕ × ℕ → Code → Bool) :
    ℕ × ℕ → List Seg → Bool
  | _, [] => false
  | cur, [s] => (s.lo == cur) && (s.hi == (1, 3)) && checkSegWith m bud codeOK s
  | cur, s :: t :: rest => (s.lo == cur) && checkSegWith m bud codeOK s &&
      checkChain m bud codeOK s.hi (t :: rest)

def checkPrime (m : ℕ) (segs : List Seg) : Bool :=
  checkChain m (primeBudget m) (primeCodeOK m) (1, 4) segs

def checkGrid (n P0 : ℕ) (segs : List Seg) : Bool :=
  checkChain n (gridBudget n P0) gridCodeOK (1, 4) segs

end Leanify.LowDenseUpper
