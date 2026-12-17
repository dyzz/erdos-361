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
public import W0Lean.Vendor.Kneser
public import Mathlib.Algebra.BigOperators.Group.List.Basic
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


/-! # WIN ray-price lemma: Kneser tools for trivial stabilisers, and words in `k • A`. -/

set_option autoImplicit false
open scoped Pointwise
namespace Shortcut.WIN.Ray
open Finset

variable {C : Type*} [AddCommGroup C] [DecidableEq C]

/-- Kneser with trivial stabiliser. -/
theorem kneser_triv {P Q : Finset C} (hst : (P + Q).addStab = 0) :
    P.card + Q.card ≤ (P + Q).card + 1 := by
  have hk := Finset.add_kneser P Q
  rw [hst] at hk
  simpa using hk

theorem stab_right_triv {P Q : Finset C} (hP : P.Nonempty) (hst : (P + Q).addStab = 0) :
    Q.addStab = 0 := by
  have h := Finset.subset_addStab_add_right (t := Q) hP
  rw [hst] at h
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp at hst ⊢
    exact hst
  · have hne := hQ.addStab
    exact Finset.Subset.antisymm h (by
      intro x hx
      rw [Finset.mem_zero] at hx
      subst hx
      exact Finset.zero_mem_addStab.mpr hQ)

/-- Iterated Kneser with trivial stabiliser: `k|P| + |Q| ≤ |k•P + Q| + k`. -/
theorem kneser_iter {P Q : Finset C} (hP : P.Nonempty) (hQ : Q.Nonempty) :
    ∀ k : ℕ, (k • P + Q).addStab = 0 → k * P.card + Q.card ≤ (k • P + Q).card + k
  | 0, _ => by simp
  | k + 1, hst => by
    have he : (k + 1) • P + Q = P + (k • P + Q) := by
      rw [succ_nsmul, add_comm (k • P) P, add_assoc]
    rw [he] at hst ⊢
    have h1 := kneser_triv hst
    have h2 := kneser_iter hP hQ k (stab_right_triv hP hst)
    nlinarith

/-- `k • P` with trivial stabiliser: `k|P| + 1 ≤ |k•P| + k`. -/
theorem kneser_nsmul {P : Finset C} (hP : P.Nonempty) (k : ℕ) (hst : (k • P).addStab = 0) :
    k * P.card + 1 ≤ (k • P).card + k := by
  have h0 : (0 : Finset C).Nonempty := ⟨0, by simp⟩
  have := kneser_iter hP h0 k (by rw [add_zero]; exact hst)
  rw [add_zero] at this
  simpa using this

theorem zero_mem_nsmul {A : Finset C} (h0 : (0 : C) ∈ A) (d : ℕ) : (0 : C) ∈ d • A := by
  have := Finset.nsmul_mem_nsmul (n := d) h0
  rwa [nsmul_zero] at this


/-- A point of `k • A` is the sum of a word of length `k` in `A`. -/
theorem mem_nsmul_word {A : Finset C} :
    ∀ (k : ℕ) {x : C}, x ∈ k • A → ∃ L : List C, L.length = k ∧ (∀ y ∈ L, y ∈ A) ∧ L.sum = x
  | 0, x, hx => by
    rw [zero_nsmul, Finset.mem_zero] at hx
    exact ⟨[], rfl, by simp, by simp [hx]⟩
  | k + 1, x, hx => by
    rw [succ_nsmul, Finset.mem_add] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨L, hL, hLA, hLs⟩ := mem_nsmul_word k hu
    exact ⟨v :: L, by simp [hL], by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hv
      · exact hLA y hy, by simp [hLs, add_comm]⟩

/-- A word of length `≤ k` in `A ∋ 0` sums into `k • A`. -/
theorem word_mem_nsmul {A : Finset C} (h0 : (0 : C) ∈ A) :
    ∀ (L : List C), (∀ y ∈ L, y ∈ A) → ∀ k : ℕ, L.length ≤ k → L.sum ∈ k • A
  | [], _, k, _ => by simpa using zero_mem_nsmul h0 k
  | y :: L, hL, k, hk => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [succ_nsmul, List.sum_cons, add_comm y]
    exact Finset.add_mem_add (word_mem_nsmul h0 L (fun x hx => hL x (List.mem_cons_of_mem _ hx)) k'
      (by simp at hk; omega)) (hL y (by simp))

theorem nsmul_elem_mem {A : Finset C} (h0 : (0 : C) ∈ A) {z : C} (hz : z ∈ A) {t k : ℕ}
    (htk : t ≤ k) : t • z ∈ k • A := by
  have := word_mem_nsmul h0 (List.replicate t z) (by
    intro y hy; rw [(List.mem_replicate.mp hy).2]; exact hz) k (by simpa using htk)
  simpa using this

end Shortcut.WIN.Ray
