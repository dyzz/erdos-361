module
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.NormNum.Parity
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


/-! # W8LOW: lem:cj-d23-indices (ii),(iii) — the Chinese-remainder step (old 8.164)

`Bad n` stands for "some subgroup `K ≤ G` of index `n` with `ν ∉ K` exists" (`G/K` cyclic). The paper's
CRT step is the hypothesis `hcrt`; part (i) and the index-5 argument give `n ≤ 5 → ¬ Bad n`. -/

set_option autoImplicit false

namespace Shortcut.W8LOW.Low

/-- **lem:cj-d23-indices (ii)**: no excluded index divides `60`. -/
theorem indices_ii (Bad : ℕ → Prop)
    (hcrt : ∀ a b : ℕ, Nat.Coprime a b → Bad (a * b) → Bad a ∨ Bad b)
    (hsmall : ∀ n : ℕ, n ≤ 5 → ¬ Bad n) : ∀ n : ℕ, n ∣ 60 → ¬ Bad n := by
  have step : ∀ a b : ℕ, Nat.Coprime a b → ¬ Bad a → ¬ Bad b → ¬ Bad (a * b) :=
    fun a b hab ha hb h => (hcrt a b hab h).elim ha hb
  have s : ∀ n : ℕ, n ≤ 5 → ¬ Bad n := hsmall
  have h6 : ¬ Bad 6 := step 2 3 (by decide) (s 2 (by decide)) (s 3 (by decide))
  have h10 : ¬ Bad 10 := step 2 5 (by decide) (s 2 (by decide)) (s 5 (by decide))
  have h12 : ¬ Bad 12 := step 4 3 (by decide) (s 4 (by decide)) (s 3 (by decide))
  have h15 : ¬ Bad 15 := step 3 5 (by decide) (s 3 (by decide)) (s 5 (by decide))
  have h20 : ¬ Bad 20 := step 4 5 (by decide) (s 4 (by decide)) (s 5 (by decide))
  have h30 : ¬ Bad 30 := step 2 15 (by decide) (s 2 (by decide)) h15
  have h60 : ¬ Bad 60 := step 4 15 (by decide) (s 4 (by decide)) h15
  intro n hn
  have hle : n ≤ 60 := Nat.le_of_dvd (by decide) hn
  interval_cases n <;> first
    | (exfalso; revert hn; decide) | (refine s _ ?_; decide) | exact h6 | exact h10 | exact h12 | exact h15 | exact h20 | exact h30
    | exact h60

/-- **lem:cj-d23-indices (iii)**: if index `7` is not excluded, no excluded index divides `420`. -/
theorem indices_iii (Bad : ℕ → Prop)
    (hcrt : ∀ a b : ℕ, Nat.Coprime a b → Bad (a * b) → Bad a ∨ Bad b)
    (hsmall : ∀ n : ℕ, n ≤ 5 → ¬ Bad n) (h7 : ¬ Bad 7) : ∀ n : ℕ, n ∣ 420 → ¬ Bad n := by
  have h60 := indices_ii Bad hcrt hsmall
  intro n hn
  by_cases h7n : 7 ∣ n
  · obtain ⟨m, rfl⟩ := h7n
    have hm : m ∣ 60 := by
      have : 7 * m ∣ 7 * 60 := by simpa using hn
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) this
    have hcop : Nat.Coprime 7 m := Nat.Coprime.coprime_dvd_right hm (by decide)
    exact fun h => (hcrt 7 m hcop h).elim h7 (h60 m hm)
  · apply h60
    have hc : Nat.Coprime n 7 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]; exact h7n
    have : n ∣ 7 * 60 := by simpa using hn
    exact hc.dvd_of_dvd_mul_left this

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.indices_ii
#print axioms Shortcut.W8LOW.Low.indices_iii
