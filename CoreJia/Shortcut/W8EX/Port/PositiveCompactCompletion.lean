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
-- W8EX port: verbatim copy of `CoreJia.PositiveCompactCompletion` (port436), module/namespace renamed (tools/port.py).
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
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.ZMod

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! A compact positive generating set has a genuine closed ordinary completion.

Only finitely many word lengths are kept; the harmless tail [2,∞) is adjoined.
This avoids taking the closure of a possibly nonclosed safe ideal.
-/
noncomputable section
open Set
open scoped Pointwise
namespace Shortcut.W8EX.CoreJia.PositiveCompactCompletion
open _root_.CoreJia

variable {Q : Type*} [AddCommGroup Q]

def words (K : Set (ℝ × Q)) : ℕ → Set (ℝ × Q)
  | 0 => {0}
  | n + 1 => K + words K n

def finiteWords (K : Set (ℝ × Q)) (N : ℕ) : Set (ℝ × Q) :=
  ⋃ n : Fin (N + 1), words K n.val

def completed (K : Set (ℝ × Q)) (N : ℕ) : Set (ℝ × Q) :=
  finiteWords K N ∪ {p | 2 ≤ p.1}

theorem mem_finiteWords_iff {K : Set (ℝ × Q)} {N : ℕ} {p : ℝ × Q} :
    p ∈ finiteWords K N ↔ ∃ n : ℕ, n ≤ N ∧ p ∈ words K n := by
  constructor
  · rintro hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    exact ⟨n.val, Nat.le_of_lt_succ n.isLt, hn⟩
  · rintro ⟨n, hn, hp⟩
    exact Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩, hp⟩

theorem words_add (K : Set (ℝ × Q)) (n m : ℕ) :
    words K (n + m) = words K n + words K m := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simpa only [Nat.succ_add, words, ih] using
      (add_assoc K (words K n) (words K m)).symm

theorem words_compact [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    {K : Set (ℝ × Q)} (hK : IsCompact K) (n : ℕ) :
    IsCompact (words K n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih => exact hK.add ih

theorem completed_closed [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q]
    {K : Set (ℝ × Q)} (hK : IsCompact K) (N : ℕ) :
    IsClosed (completed K N) := by
  have hf : IsCompact (finiteWords K N) :=
    isCompact_iUnion fun n => words_compact hK n.val
  exact hf.isClosed.union (isClosed_le continuous_const continuous_fst)

theorem words_lower {K : Set (ℝ × Q)} {ε : ℝ}
    (hK : ∀ p ∈ K, ε ≤ p.1) {n : ℕ} {p : ℝ × Q} (hp : p ∈ words K n) :
    (n : ℝ) * ε ≤ p.1 := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := hp
    simp [hp0]
  | succ n ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hp
    have hu' := hK u hu
    have hv' := ih hv
    simp only [Prod.fst_add, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Actual words preserve an upper time bound with their exact length. -/
theorem words_upper {K : Set (ℝ × Q)} {d : ℝ}
    (hK : ∀ p ∈ K, p.1 ≤ d) {n : ℕ} {p : ℝ × Q} (hp : p ∈ words K n) :
    p.1 ≤ (n : ℝ) * d := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := hp
    simp [hp0]
  | succ n ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hp
    have hu' := hK u hu
    have hv' := ih hv
    simp only [Prod.fst_add, Nat.cast_add, Nat.cast_one]
    nlinarith

theorem completed_nonnegative {K : Set (ℝ × Q)} {ε : ℝ}
    (hε : 0 ≤ ε) (hK : ∀ p ∈ K, ε ≤ p.1) (N : ℕ)
    {p : ℝ × Q} (hp : p ∈ completed K N) : 0 ≤ p.1 := by
  rcases hp with hp | hp
  · obtain ⟨n, _, hn⟩ := mem_finiteWords_iff.mp hp
    exact (mul_nonneg (Nat.cast_nonneg n) hε).trans (words_lower hK hn)
  · change 2 ≤ p.1 at hp
    linarith

theorem zero_mem_completed (K : Set (ℝ × Q)) (N : ℕ) :
    (0 : ℝ × Q) ∈ completed K N := by
  left
  exact mem_finiteWords_iff.mpr ⟨0, Nat.zero_le _, rfl⟩

theorem subset_completed {K : Set (ℝ × Q)} {N : ℕ} (hN : 1 ≤ N) :
    K ⊆ completed K N := by
  intro p hp
  left
  apply mem_finiteWords_iff.mpr
  refine ⟨1, hN, ?_⟩
  simpa [words] using hp

theorem completed_additive {K : Set (ℝ × Q)} {ε : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ p ∈ K, ε ≤ p.1) {N : ℕ}
    (hN : 2 ≤ ((N : ℝ) + 1) * ε) {p r : ℝ × Q}
    (hp : p ∈ completed K N) (hr : r ∈ completed K N) :
    p + r ∈ completed K N := by
  have hp0 := completed_nonnegative hε hK N hp
  have hr0 := completed_nonnegative hε hK N hr
  rcases hp with hp | hp <;> rcases hr with hr | hr
  · obtain ⟨n, hn, hp⟩ := mem_finiteWords_iff.mp hp
    obtain ⟨m, hm, hr⟩ := mem_finiteWords_iff.mp hr
    by_cases hnm : n + m ≤ N
    · left
      apply mem_finiteWords_iff.mpr
      refine ⟨n + m, hnm, ?_⟩
      rw [words_add]
      exact ⟨p, hp, r, hr, rfl⟩
    · right
      have hnmr : (N : ℝ) + 1 ≤ (n : ℝ) + m := by
        exact_mod_cast (show N + 1 ≤ n + m by omega)
      have hmul := mul_le_mul_of_nonneg_right hnmr hε
      have hp' := words_lower hK hp
      have hr' := words_lower hK hr
      change 2 ≤ p.1 + r.1
      nlinarith
  · right
    change 2 ≤ p.1 + r.1
    change 2 ≤ r.1 at hr
    linarith
  · right
    change 2 ≤ p.1 + r.1
    change 2 ≤ p.1 at hp
    linarith
  · right
    change 2 ≤ p.1 + r.1
    change 2 ≤ p.1 at hp
    linarith

theorem words_subset_zero_or {K J : Set (ℝ × Q)} (hKJ : K ⊆ J)
    (hJ : ∀ p ∈ J, ∀ r ∈ J, p + r ∈ J) {n : ℕ} {p : ℝ × Q}
    (hp : p ∈ words K n) : p = 0 ∨ p ∈ J := by
  induction n generalizing p with
  | zero => exact Or.inl hp
  | succ n ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hp
    rcases ih hv with hv0 | hvJ
    · right
      simpa [hv0] using hKJ hu
    · exact Or.inr (hJ u (hKJ hu) v hvJ)


/-- Word safety suffices to produce an actual globally closed ordinary set.
No additive source container J or closure-safety premise is required. -/
theorem exists_closed_completion_of_words_avoid
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q]
    {K : Set (ℝ × Q)} (hcompact : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hpositive : ∀ p ∈ K, ε ≤ p.1) {z : ℝ × Q} (hz1 : z.1 < 2)
    (hwords : ∀ n : ℕ, z ∉ words K n) :
    ∃ C : Set (ℝ × Q), IsClosed C ∧ K ⊆ C ∧ (0 : ℝ × Q) ∈ C ∧
      (∀ p ∈ C, 0 ≤ p.1) ∧ (∀ p ∈ C, ∀ r ∈ C, p + r ∈ C) ∧ z ∉ C := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hmul : (2 : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have hNpos : 0 < N := by
    by_contra h
    have : N = 0 := by omega
    norm_num [this] at hmul
  have hcut : (2 : ℝ) ≤ ((N : ℝ) + 1) * ε := by nlinarith
  refine ⟨completed K N, completed_closed hcompact N, subset_completed hNpos,
    zero_mem_completed K N, ?_, ?_, ?_⟩
  · intro p hp
    exact completed_nonnegative hε.le hpositive N hp
  · intro p hp r hr
    exact completed_additive hε.le hpositive hcut hp hr
  · rintro (hz | hz)
    · obtain ⟨n, _, hn⟩ := mem_finiteWords_iff.mp hz
      exact hwords n hn
    · exact (not_le_of_gt hz1) hz


end Shortcut.W8EX.CoreJia.PositiveCompactCompletion
