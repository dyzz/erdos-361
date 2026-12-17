module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.GetD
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


/-! # W8LOW: the birth-time sum of (L4) in prop:cj-lowcut (discrete form)

If `|A_{<t}| + |A_{<u-t}| ≤ r + h` for all `t ∈ (a, u-a)` and all costs are `≥ a`, then
`Σ_A c ≥ h·a + (r-h)u/2` (`birth_sum`). Proof: sorted enumeration `b_0 ≤ … ≤ b_{r-1}` (`sorted_enum`),
pairs `b_i + b_{r+h-1-i} ≥ u` for `h ≤ i < r`, and `pair_sum`. This is the paper's integral over `[a, d-a]`. -/

set_option autoImplicit false

open Finset

namespace Shortcut.W8LOW.Low

/-- pairing sum: `Σ_{i<r} b_i ≥ h a + (r-h) u/2` -/
theorem pair_sum (b : ℕ → ℝ) {r h : ℕ} (hhr : h ≤ r) {a u : ℝ}
    (hp : ∀ i, h ≤ i → i < r → u ≤ b i + b (r + h - 1 - i)) (ha : ∀ i < h, a ≤ b i) :
    h * a + ((r : ℝ) - h) * u / 2 ≤ ∑ i ∈ range r, b i := by
  rw [← Finset.sum_range_add_sum_Ico _ hhr]
  have h1 : (h : ℝ) * a ≤ ∑ i ∈ range h, b i := by
    calc (h : ℝ) * a = ∑ _i ∈ range h, a := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => ha i (Finset.mem_range.1 hi)
  have hrefl : ∑ i ∈ Ico h r, b (r + h - 1 - i) = ∑ i ∈ Ico h r, b i := by
    apply Finset.sum_nbij' (fun i => r + h - 1 - i) (fun i => r + h - 1 - i)
    · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; omega
    · intro i hi; rfl
  have h2 : ((r : ℝ) - h) * u ≤ 2 * ∑ i ∈ Ico h r, b i := by
    calc ((r : ℝ) - h) * u = ∑ _i ∈ Ico h r, u := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hhr]
      _ ≤ ∑ i ∈ Ico h r, (b i + b (r + h - 1 - i)) :=
          Finset.sum_le_sum fun i hi => by simp only [Finset.mem_Ico] at hi; exact hp i hi.1 hi.2
      _ = _ := by rw [Finset.sum_add_distrib, hrefl]; ring
  linarith

/-- sorted enumeration of the values of `c` on `A` -/
theorem sorted_enum {α : Type*} (A : Finset α) (c : α → ℝ) :
    ∃ b : ℕ → ℝ, (∑ i ∈ range A.card, b i = ∑ x ∈ A, c x) ∧ (∀ i < A.card, ∃ x ∈ A, c x = b i) ∧
      ∀ i < A.card, ∀ t, b i < t → i + 1 ≤ (A.filter fun x => c x < t).card := by
  classical
  set L := (A.val.map c).sort (· ≤ ·) with hL
  have hLm : (L : Multiset ℝ) = A.val.map c := Multiset.sort_eq _ _
  have hlen : L.length = A.card := by
    rw [← Multiset.coe_card, hLm, Multiset.card_map]; rfl
  have hsort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  refine ⟨fun i => L.getD i 0, ?_, ?_, ?_⟩
  · have key : ∀ M : List ℝ, ∑ i ∈ range M.length, M.getD i 0 = M.sum := by
      intro M
      induction M with
      | nil => simp
      | cons x l ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
        simp only [List.getD_cons_succ, List.getD_cons_zero, ih]; ring
    show ∑ i ∈ range A.card, L.getD i 0 = ∑ x ∈ A, c x
    rw [← hlen, key, Finset.sum_eq_multiset_sum, ← hLm, Multiset.sum_coe]
  · intro i hi
    have hiL : i < L.length := hlen ▸ hi
    have hmem : L.getD i 0 ∈ (L : Multiset ℝ) := by
      rw [List.getD_eq_getElem _ _ hiL]; exact Multiset.mem_coe.2 (List.getElem_mem hiL)
    rw [hLm, Multiset.mem_map] at hmem
    obtain ⟨x, hx, hcx⟩ := hmem
    exact ⟨x, hx, hcx⟩
  · intro i hi t ht
    have hiL : i < L.length := hlen ▸ hi
    have hcnt : (A.filter fun x => c x < t).card = L.countP (fun v => decide (v < t)) := by
      rw [← Multiset.coe_countP, hLm, Multiset.countP_map, Finset.card_def, Finset.filter_val]
    rw [hcnt]
    change L.getD i 0 < t at ht
    rw [List.getD_eq_getElem _ _ hiL] at ht
    have htake : (L.take (i + 1)).countP (fun v => decide (v < t)) = i + 1 := by
      rw [List.countP_eq_length.2, List.length_take]
      · omega
      · intro v hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        rw [List.getElem_take]
        have hj' : j ≤ i := by rw [List.length_take] at hj; omega
        have := hsort.rel_get_of_le (a := ⟨j, by omega⟩) (b := ⟨i, hiL⟩) hj'
        simp only [List.get_eq_getElem] at this
        simp only [decide_eq_true_eq]; linarith
    calc i + 1 = (L.take (i + 1)).countP (fun v => decide (v < t)) := htake.symm
      _ ≤ L.countP (fun v => decide (v < t)) := by
        conv_rhs => rw [← List.take_append_drop (i + 1) L]
        rw [List.countP_append]; omega

/-- **birth-time sum** -/
theorem birth_sum {α : Type*} (A : Finset α) (c : α → ℝ) {h : ℕ} (hhr : h ≤ A.card) {a u : ℝ}
    (hca : ∀ x ∈ A, a ≤ c x)
    (hN : ∀ t, a < t → t < u - a →
      (A.filter fun x => c x < t).card + (A.filter fun x => c x < u - t).card ≤ A.card + h) :
    h * a + ((A.card : ℝ) - h) * u / 2 ≤ ∑ x ∈ A, c x := by
  classical
  obtain ⟨b, hsum, hval, hcnt⟩ := sorted_enum A c
  rw [← hsum]
  have hba : ∀ i < A.card, a ≤ b i := by
    intro i hi; obtain ⟨x, hx, hcx⟩ := hval i hi; rw [← hcx]; exact hca x hx
  apply pair_sum b hhr
  · intro i hi1 hi2
    set j := A.card + h - 1 - i
    have hj : j < A.card := by omega
    by_contra hlt
    push Not at hlt
    set t := (b i + (u - b j)) / 2
    have ht1 : b i < t := by simp only [t]; linarith
    have ht2 : b j < u - t := by simp only [t]; linarith
    have c1 := hcnt i hi2 t ht1
    have c2 := hcnt j hj (u - t) ht2
    have := hN t (by linarith [hba i hi2]) (by linarith [hba j hj])
    omega
  · intro i hi; exact hba i (by omega)

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.birth_sum
