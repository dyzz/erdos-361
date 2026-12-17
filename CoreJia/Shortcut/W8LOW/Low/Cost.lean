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


/-! # W8LOW: Lemma 8.163 (price ratio) and Lemma 8.165 (cost line) of §8.7

`hd d = sup_{k ≥ 1} (2kd-1)/(k(k+1))` (the `h(d)` of §8.7, written with `k = a+1`). -/

set_option autoImplicit false

namespace Shortcut.W8LOW.Low

open Finset

/-- `h(d) = sup_{k≥1} (2kd-1)/(k(k+1))` -/
noncomputable def hd (d : ℝ) : ℝ := ⨆ a : ℕ, (2 * ((a : ℝ) + 1) * d - 1) / (((a : ℝ) + 1) * ((a : ℝ) + 2))

/-- integers avoid the open interval `(m, m+1)` -/
theorem int_gap (a m : ℕ) : (0 : ℝ) ≤ ((a : ℝ) - m) * ((a : ℝ) - m - 1) := by
  rcases le_or_gt a m with h | h
  · have : (a : ℝ) ≤ m := by exact_mod_cast h
    nlinarith
  · have : (m : ℝ) + 1 ≤ a := by exact_mod_cast h
    nlinarith

/-- **8.163(i)**: if `k ≥ 1`, `kd ≤ 1` then `h(d) ≤ d/(k+1)`. -/
theorem hd_le (d : ℝ) (hd0 : 0 ≤ d) (k : ℕ) (hk : 1 ≤ k) (hkd : (k : ℝ) * d ≤ 1) : hd d ≤ d / (k + 1) := by
  unfold hd
  apply ciSup_le
  intro a
  have hpos : (0 : ℝ) < ((a : ℝ) + 1) * ((a : ℝ) + 2) := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  -- `(a+1)(a+2) d - (k+1)(2(a+1)d - 1) ≥ d (a+1-k)(a-k) ≥ 0`
  have hg := int_gap (a + 1) k
  push_cast at hg
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (k : ℝ) * (k + 1) * d ≤ k + 1 := by nlinarith
  nlinarith [mul_nonneg hd0 hg]



/-! ## Lemma 8.165 (cost line) -/

/-- **8.165**: if `|A_{<t}| + |A_{<u-t}| ≤ |A|` for all `t ∈ (0,u)`, then `|A| u / 2 ≤ ∑_A c`
(discrete proof: the cheapest and the dearest element together cost at least `u`). -/
theorem cost_line {α : Type*} [DecidableEq α] (c : α → ℝ) (hc : ∀ x, 0 ≤ c x) {u : ℝ} (hu : 0 < u) :
    ∀ A : Finset α, (∀ t, 0 < t → t < u →
      (A.filter (fun x => c x < t)).card + (A.filter (fun x => c x < u - t)).card ≤ A.card) →
      (A.card : ℝ) * u / 2 ≤ ∑ x ∈ A, c x := by
  intro A
  induction h : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro hA
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [card_eq_zero] at h; subst h; simp
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
        simp only [sum_singleton, Nat.cast_one, one_mul]
        by_contra hlt
        push Not at hlt
        -- `t ∈ (c x, u/2)` makes both counts one
        have := hA ((c x + u / 2) / 2) (by linarith [hc x]) (by linarith)
        rw [filter_singleton, filter_singleton, if_pos (by linarith), if_pos (by linarith)] at this
        simp at this
    · have hne : A.Nonempty := by rw [← card_pos]; omega
      obtain ⟨x, hxA, hxmin⟩ := A.exists_min_image c hne
      obtain ⟨y, hyA, hymax⟩ := A.exists_max_image c hne
      -- if all costs are equal pick `y ≠ x` anyway
      have hex : ∃ y' ∈ A, y' ≠ x ∧ ∀ z ∈ A, c z ≤ c y' := by
        by_cases hyx : y = x
        · obtain ⟨y', hy'A, hy'x⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) x
          refine ⟨y', hy'A, hy'x, fun z hz => ?_⟩
          have := hymax z hz
          have := hxmin y' hy'A
          rw [hyx] at *; linarith
        · exact ⟨y, hyA, hyx, hymax⟩
      obtain ⟨y', hy'A, hy'x, hy'max⟩ := hex
      -- the pair costs at least `u`
      have hpair : u ≤ c x + c y' := by
        by_contra hlt
        push Not at hlt
        have hcx := hc x
        have hcy := hc y'
        set t := (c x + (u - c y')) / 2 with ht
        have h1 := hA t (by linarith) (by linarith)
        have hc1 : 1 ≤ (A.filter (fun z => c z < t)).card :=
          card_pos.2 ⟨x, mem_filter.2 ⟨hxA, by linarith⟩⟩
        have hc2 : (A.filter (fun z => c z < u - t)) = A := by
          apply filter_true_of_mem
          intro z hz; have := hy'max z hz; linarith
        rw [hc2] at h1; omega
      -- induction on `A \ {x, y'}`
      set A' := (A.erase x).erase y' with hA'
      have hcard : A'.card = n - 2 := by
        rw [hA', card_erase_of_mem (mem_erase.2 ⟨hy'x, hy'A⟩), card_erase_of_mem hxA, h]; omega
      have hA'h : ∀ t, 0 < t → t < u →
          (A'.filter (fun z => c z < t)).card + (A'.filter (fun z => c z < u - t)).card ≤ A'.card := by
        intro t ht0 htu
        have h1 := hA t ht0 htu
        have hsub : A' ⊆ A := fun z hz => mem_of_mem_erase (mem_of_mem_erase hz)
        have hxA' : x ∉ A' := by simp [hA']
        have hyA' : y' ∉ A' := by simp [hA']
        -- if `A'` has an element below `s` then so does `x`, which is not in `A'`
        have key : ∀ s, (A'.filter (fun z => c z < s)).Nonempty →
            (A'.filter (fun z => c z < s)).card + 1 ≤ (A.filter (fun z => c z < s)).card := by
          intro s ⟨z, hz⟩
          rw [mem_filter] at hz
          have hxs : c x < s := lt_of_le_of_lt (hxmin z (hsub hz.1)) hz.2
          have : insert x (A'.filter (fun z => c z < s)) ⊆ A.filter (fun z => c z < s) := by
            intro w hw
            rw [mem_insert] at hw
            rcases hw with rfl | hw
            · exact mem_filter.2 ⟨hxA, hxs⟩
            · exact filter_subset_filter _ hsub hw
          have := card_le_card this
          rwa [card_insert_of_notMem (fun hm => hxA' (mem_filter.1 hm).1)] at this
        have hle1 : (A'.filter (fun z => c z < t)).card ≤ A'.card := card_filter_le _ _
        have hle2 : (A'.filter (fun z => c z < u - t)).card ≤ A'.card := card_filter_le _ _
        rcases (A'.filter (fun z => c z < t)).eq_empty_or_nonempty with e1 | e1
        · rw [e1, card_empty]; omega
        rcases (A'.filter (fun z => c z < u - t)).eq_empty_or_nonempty with e2 | e2
        · rw [e2, card_empty]; omega
        have k1 := key t e1
        have k2 := key (u - t) e2
        omega
      have hIH := ih (n - 2) (by omega) A' hcard (by intro t h1 h2; rw [← hcard]; exact hA'h t h1 h2)
      have hsum : ∑ z ∈ A, c z = c x + c y' + ∑ z ∈ A', c z := by
        rw [hA', ← add_sum_erase _ _ hxA, ← add_sum_erase _ _ (mem_erase.2 ⟨hy'x, hy'A⟩)]; ring
      rw [hsum, hcard] at *
      rw [hcard] at hIH
      have hn2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub hn]; push_cast; ring
      rw [hn2] at hIH
      nlinarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.hd_le
#print axioms Shortcut.W8LOW.Low.cost_line
