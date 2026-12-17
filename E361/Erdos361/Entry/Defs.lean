module
public import Erdos361.W0.SingleBand
public import Erdos361.W0.Completion
public import Erdos361.W0.QuotientModel
public import Erdos361.W0.FiniteKneser
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section


/-!
# Erdős 361: the original extremal functions and the entry-reduction contracts

`F n m` is the original quantity: the largest `A ⊆ {1,…,m}` such that `n` is not a sum
of distinct elements of `A`.  `G n m` is the variant where repetition is allowed.
The continuous model, its mass and the envelope `S(d)` are the ORIGINAL objects of
`Erdos361.W0Contract`; nothing is redefined here.

`Ring0` and `VariationalUpperZero` are statements, NOT proofs.  `Ring0` is proved in
`Erdos361Entry.Ring0`; `VariationalUpperZero` is the one link of the entry reduction that
is not formalized.  No axiom, placeholder or `sorry`.
-/
noncomputable section
open Filter
namespace Erdos361.Entry
open Erdos361.W0Contract

/-- `n` is a sum of distinct elements of `A`. -/
def IsSubsetSum (A : Finset ℕ) (n : ℕ) : Prop := ∃ B ⊆ A, ∑ x ∈ B, x = n

/-- Admissible sets for the original problem. -/
def FAdm (n m : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 m ∧ ¬ IsSubsetSum A n

/-- Admissible sets when repetition is allowed. -/
def GAdm (n m : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 m ∧ n ∉ AddSubmonoid.closure (A : Set ℕ)

/-- The original extremal function `F(n,m)`; Erdős 361 asks for `F n ⌊c n⌋`. -/
def F (n m : ℕ) : ℕ := sSup {k | ∃ A, FAdm n m A ∧ A.card = k}

/-- The extremal function with repetition allowed. -/
def G (n m : ℕ) : ℕ := sSup {k | ∃ A, GAdm n m A ∧ A.card = k}


/-- Link 0 of the entry reduction (`F = G + o(n)`, uniformly in `m ≤ n`).  Proved as `ring0`. -/
def Ring0 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∀ m, m ≤ n → (F n m : ℝ) ≤ G n m + ε * n


end Erdos361.Entry
