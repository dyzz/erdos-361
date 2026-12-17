module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
-- W8EX port: verbatim copy of `CoreJia.PrefixPrice` (port436), module/namespace renamed (tools/port.py).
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
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! A common prefix price, built from all finite words.
The finite sequence inequality uses capped subadditivity alone. The word
construction uses an infimum, so no minimum-word attainment or finiteness of
the alphabet is required. Artificial top letters are auxiliary prices only.
-/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.PrefixPrice
open _root_.CoreJia

/-- The first n positive indices; index zero is not charged. -/
def prefixSum (b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, b (j+1)

def CappedSubadditive (m : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ m → j ≤ m → b (min (i+j) m) ≤ b i+b j

@[simp] theorem prefix_zero (b : ℕ → ℝ) : prefixSum b 0 = 0 := by simp [prefixSum]

theorem prefix_succ (b : ℕ → ℝ) (n : ℕ) :
    prefixSum b (n+1) = prefixSum b n+b (n+1) := by simp [prefixSum, Finset.sum_range_succ]

/-- Summing every actual two-part decomposition of n+1. No sign or
monotonicity hypothesis is needed. -/
theorem pair_sum_bound {m n : ℕ} {b : ℕ → ℝ}
    (hsub : CappedSubadditive m b) (hn : n+1 ≤ m) :
    (n : ℝ)*b (n+1) ≤ 2*prefixSum b n := by
  have hpoint (i : ℕ) (hi : i ∈ Finset.range n) :
      b (n+1) ≤ b (i+1)+b (n-i) := by
    have hin := Finset.mem_range.mp hi
    have he : (i+1)+(n-i) = n+1 := by omega
    simpa only [he, min_eq_left hn] using
      hsub (i+1) (n-i) (by omega) (by omega)
  have hsum := Finset.sum_le_sum (s := Finset.range n) hpoint
  have hreverse : (∑ i ∈ Finset.range n, b (n-i)) = prefixSum b n := by
    calc
      (∑ i ∈ Finset.range n, b (n-i)) =
          ∑ i ∈ Finset.range n, b ((n-1-i)+1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hin := Finset.mem_range.mp hi
        congr 1
        omega
      _ = prefixSum b n := Finset.sum_range_reflect (fun i => b (i+1)) n
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_add_distrib, hreverse] at hsum
  change (n : ℝ)*b (n+1) ≤ prefixSum b n+prefixSum b n at hsum
  linarith


theorem point_prefix_bound {m q : ℕ} {b : ℕ → ℝ}
    (hsub : CappedSubadditive m b) (hq : 0 < q) (hqm : q ≤ m) :
    ((q : ℝ)+1)*b q ≤ 2*prefixSum b q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have h := pair_sum_bound hsub hqm
  rw [prefix_succ]
  push_cast
  nlinarith only [h]

/-- Complete finite prefix inequality, including p=0 and m=1. -/
theorem prefix_price {m p : ℕ} {b : ℕ → ℝ} (hm : 0 < m) (hp : p ≤ m)
    (hsub : CappedSubadditive m b) :
    (p : ℝ)*((p : ℝ)+1)*b m ≤ 2*(m : ℝ)*prefixSum b p := by
  have hbase : (m : ℝ)*((m : ℝ)+1)*b m ≤ 2*(m : ℝ)*prefixSum b m := by
    have h := mul_le_mul_of_nonneg_left (point_prefix_bound hsub hm le_rfl)
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    nlinarith only [h]
  apply Nat.decreasingInduction
    (motive := fun k (_ : k ≤ m) =>
      (k : ℝ)*((k : ℝ)+1)*b m ≤ 2*(m : ℝ)*prefixSum b k) ?_ hbase hp
  intro k hk ih
  have hpair := pair_sum_bound hsub (show k+1 ≤ m by omega)
  have hi := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  rw [prefix_succ] at hi
  simp only [Nat.cast_add, Nat.cast_one] at hi
  have hh := mul_le_mul_of_nonneg_left hpair (show (0 : ℝ) ≤ 2*(m : ℝ) by positivity)
  have hscaled : ((k : ℝ)+2)*((k : ℝ)*((k : ℝ)+1)*b m) ≤
      ((k : ℝ)+2)*(2*(m : ℝ)*prefixSum b k) := by nlinarith only [hi,hh]
  exact le_of_mul_le_mul_left hscaled (show (0 : ℝ) < (k : ℝ)+2 by positivity)

theorem prefix_price_div {m p : ℕ} {b : ℕ → ℝ} (hm : 0 < m) (hp : p ≤ m)
    (hsub : CappedSubadditive m b) :
    (p : ℝ)*((p : ℝ)+1)*b m / (2*(m : ℝ)) ≤ prefixSum b p := by
  exact by have hmr : (0 : ℝ) < m := by exact_mod_cast hm
           apply (div_le_iff₀ (by positivity)).mpr
           nlinarith only [prefix_price hm hp hsub]

/-- The positive terms of an increasing finite sequence form one prefix. -/
theorem positive_sum_is_prefix {m n : ℕ} (b : ℕ → ℝ) (d : ℝ)
    (hmono : MonotoneOn b (Icc 0 m)) (hn : n ≤ m) :
    ∃ k ≤ n, (∑ j ∈ Finset.range n, max 0 (d-b (j+1))) =
      (k : ℝ)*d-prefixSum b k := by
  revert hn
  induction n with
  | zero => intro _; exact ⟨0,le_rfl,by simp⟩
  | succ n ih =>
    intro hn
    by_cases hb : b (n+1) < d
    · refine ⟨n+1,le_rfl,?_⟩
      have he (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
          max 0 (d-b (j+1)) = d-b (j+1) := by
        have hjn := Finset.mem_range.mp hj
        have h := hmono (show j+1 ∈ Icc 0 m by constructor <;> omega)
          (show n+1 ∈ Icc 0 m by constructor <;> omega) (by omega)
        exact max_eq_right (sub_nonneg.mpr (h.trans hb.le))
      rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, prefixSum]
    · obtain ⟨k,hkn,he⟩ := ih (by omega)
      refine ⟨k,by omega,?_⟩
      rw [Finset.sum_range_succ, max_eq_left (sub_nonpos.mpr (le_of_not_gt hb)), add_zero]
      exact he

private theorem sum_successors (k : ℕ) :
    (∑ j ∈ Finset.range k, ((j : ℝ)+1)) = (k : ℝ)*((k : ℝ)+1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

/-- The common price simultaneously controls all positive parts; no layerwise
choice of unrelated prices is made. -/
theorem positive_part_majorant {m n : ℕ} {b : ℕ → ℝ} (hm : 0 < m) (hn : n ≤ m)
    (hsub : CappedSubadditive m b) (hmono : MonotoneOn b (Icc 0 m)) (d : ℝ) :
    (∑ j ∈ Finset.range n, max 0 (d-b (j+1))) ≤
      ∑ j ∈ Finset.range n, max 0 (d-b m*((j : ℝ)+1)/m) := by
  obtain ⟨k,hkn,he⟩ := positive_sum_is_prefix b d hmono hn
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hlinear : (∑ j ∈ Finset.range k, (d-b m*((j : ℝ)+1)/m)) =
      (k : ℝ)*d-(k : ℝ)*((k : ℝ)+1)*b m/(2*(m : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_successors]
    field_simp
  rw [he]
  calc
    (k : ℝ)*d-prefixSum b k ≤
        (k : ℝ)*d-(k : ℝ)*((k : ℝ)+1)*b m/(2*(m : ℝ)) := by
      linarith only [prefix_price_div hm (hkn.trans hn) hsub]
    _ = ∑ j ∈ Finset.range k, (d-b m*((j : ℝ)+1)/m) := hlinear.symm
    _ ≤ ∑ j ∈ Finset.range k, max 0 (d-b m*((j : ℝ)+1)/m) :=
      Finset.sum_le_sum (fun _ _ => le_max_right _ _)
    _ ≤ ∑ j ∈ Finset.range n, max 0 (d-b m*((j : ℝ)+1)/m) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn)
        (fun _ _ _ => le_max_left _ _)

section Words
variable {L : Type*}

def wordGrade (grade : L → ℕ) (w : List L) : ℕ := (w.map grade).sum

def wordCost (cost : L → ℝ) (w : List L) : ℝ := (w.map cost).sum

def wordCosts (grade : L → ℕ) (cost : L → ℝ) (k : ℕ) : Set ℝ :=
  {c | ∃ w : List L, k ≤ wordGrade grade w ∧ c = wordCost cost w}

def wordPrice (grade : L → ℕ) (cost : L → ℝ) (k : ℕ) : ℝ :=
  sInf (wordCosts grade cost k)

theorem wordCost_nonneg {cost : L → ℝ} (hc : ∀ a, 0 ≤ cost a) (w : List L) :
    0 ≤ wordCost cost w := by
  induction w with
  | nil => simp [wordCost]
  | cons a w ih => simpa only [wordCost, List.map_cons, List.sum_cons] using add_nonneg (hc a) ih

theorem wordCosts_bddBelow (grade : L → ℕ) {cost : L → ℝ} (hc : ∀ a, 0 ≤ cost a)
    (k : ℕ) : BddBelow (wordCosts grade cost k) := by
  refine ⟨0,?_⟩
  rintro c ⟨w,_,rfl⟩
  exact wordCost_nonneg hc w

theorem wordCosts_nonempty (grade : L → ℕ) (cost : L → ℝ) (a : L) {k : ℕ}
    (hk : k ≤ grade a) : (wordCosts grade cost k).Nonempty := by
  refine ⟨wordCost cost [a],[a],?_,rfl⟩
  simpa [wordGrade] using hk

theorem wordPrice_le_word (grade : L → ℕ) {cost : L → ℝ} (hc : ∀ a, 0 ≤ cost a)
    (w : List L) {k : ℕ} (hk : k ≤ wordGrade grade w) :
    wordPrice grade cost k ≤ wordCost cost w :=
  csInf_le (wordCosts_bddBelow grade hc k) ⟨w,hk,rfl⟩

theorem wordPrice_le_letter (grade : L → ℕ) {cost : L → ℝ} (hc : ∀ a, 0 ≤ cost a)
    (a : L) {k : ℕ} (hk : k ≤ grade a) : wordPrice grade cost k ≤ cost a := by
  simpa [wordCost] using wordPrice_le_word grade hc [a] (by simpa [wordGrade] using hk)



theorem wordPrice_monotone (grade : L → ℕ) {cost : L → ℝ} (hc : ∀ a, 0 ≤ cost a)
    (a : L) {m : ℕ} (ha : grade a = m) : MonotoneOn (wordPrice grade cost) (Icc 0 m) := by
  intro i hi j hj hij
  apply csInf_le_csInf (wordCosts_bddBelow grade hc i)
    (wordCosts_nonempty grade cost a (by simpa only [ha] using hj.2))
  rintro c ⟨w,hw,he⟩
  exact ⟨w,hij.trans hw,he⟩

/-- Two infimum lower-bound arguments prove concatenation directly. -/
theorem wordPrice_capped_subadditive (grade : L → ℕ) {cost : L → ℝ}
    (hc : ∀ a, 0 ≤ cost a) (a : L) {m : ℕ} (ha : grade a = m) :
    CappedSubadditive m (wordPrice grade cost) := by
  intro i j hi hj
  have hneI := wordCosts_nonempty grade cost a (by simpa only [ha] using hi)
  have hneJ := wordCosts_nonempty grade cost a (by simpa only [ha] using hj)
  have hconcat (x : ℝ) (hx : x ∈ wordCosts grade cost i)
      (y : ℝ) (hy : y ∈ wordCosts grade cost j) :
      wordPrice grade cost (min (i+j) m) ≤ x+y := by
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    have hg : min (i+j) m ≤ wordGrade grade (u++v) := by
      simp only [wordGrade, List.map_append, List.sum_append]
      exact (Nat.min_le_left _ _).trans (Nat.add_le_add hu hv)
    simpa only [wordCost, List.map_append, List.sum_append] using
      wordPrice_le_word grade hc (u++v) hg
  have hx (x : ℝ) (hx : x ∈ wordCosts grade cost i) :
      wordPrice grade cost (min (i+j) m) ≤ x+wordPrice grade cost j := by
    have h : wordPrice grade cost (min (i+j) m)-x ≤ wordPrice grade cost j := by
      apply le_csInf hneJ
      intro y hy
      linarith only [hconcat x hx y hy]
    linarith only [h]
  have h : wordPrice grade cost (min (i+j) m)-wordPrice grade cost j ≤ wordPrice grade cost i := by
    apply le_csInf hneI
    intro x hxi
    linarith only [hx x hxi]
  linarith only [h]

/-- Every crossing word pays B; the actual designated top letter pays exactly
B. These two facts identify the same infimum at the cap. -/
theorem wordPrice_top (grade : L → ℕ) {cost : L → ℝ} (hc : ∀ a, 0 ≤ cost a)
    (a : L) {m : ℕ} {B : ℝ} (ha : grade a = m) (hcost : cost a = B)
    (hcross : ∀ w : List L, m ≤ wordGrade grade w → B ≤ wordCost cost w) :
    wordPrice grade cost m = B := by
  apply le_antisymm
  · simpa only [hcost] using wordPrice_le_letter grade hc a (by omega)
  · apply le_csInf (wordCosts_nonempty grade cost a (by omega))
    rintro c ⟨w,hw,rfl⟩
    exact hcross w hw

theorem letter_cost_le_wordCost {cost : L → ℝ} (hc : ∀ a, 0 ≤ cost a)
    (a : L) (w : List L) (ha : a ∈ w) : cost a ≤ wordCost cost w := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simpa only [wordCost, List.map_cons, List.sum_cons] using
        le_add_of_nonneg_right (wordCost_nonneg hc w)
    · have h := ih ha
      have hn := hc b
      change cost a ≤ cost b+wordCost cost w
      linarith
end Words

/-- The artificial letter is `none`; real prefix letters are `some i`. -/
def augmentedGrade (m : ℕ) {p : ℕ} : Option (Fin p) → ℕ
  | none => m
  | some i => i.val+1

def augmentedCost (β : ℕ → ℝ) (B : ℝ) {p : ℕ} : Option (Fin p) → ℝ
  | none => B
  | some i => β (i.val+1)

/-- Complete all-word prefix consumer. The artificial cap and its mixed
words are constructed internally; only the actual prefix-word guard is input. -/
theorem prefix_bound_of_crossing_words {m p : ℕ} (hm : 0 < m) (hp : p ≤ m)
    (β : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hβ : ∀ j, 1 ≤ j → j ≤ p → 0 ≤ β j)
    (hcross : ∀ w : List ℕ, (∀ j ∈ w, 1 ≤ j ∧ j ≤ p) → m ≤ w.sum →
      B ≤ (w.map β).sum) :
    (p : ℝ)*((p : ℝ)+1)*B/(2*(m : ℝ)) ≤ prefixSum β p := by
  classical
  let grade : Option (Fin p) → ℕ := augmentedGrade m
  let cost : Option (Fin p) → ℝ := augmentedCost β B
  have hc (a : Option (Fin p)) : 0 ≤ cost a := by
    cases a with
    | none => exact hB
    | some i => exact hβ (i.val+1) (by omega) (by have := i.isLt; omega)
  have ht : grade none = m := rfl
  have hcost : cost none = B := rfl
  have hall (w : List (Option (Fin p))) (hw : m ≤ wordGrade grade w) : B ≤ wordCost cost w := by
    by_cases hnone : none ∈ w
    · simpa only [hcost] using letter_cost_le_wordCost hc none w hnone
    · let u : List ℕ := w.map grade
      have hu (j : ℕ) (hj : j ∈ u) : 1 ≤ j ∧ j ≤ p := by
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
        cases a with
        | none => exact (hnone ha).elim
        | some i => change 1 ≤ i.val+1 ∧ i.val+1 ≤ p; have := i.isLt; omega
      have hsum : (u.map β).sum = wordCost cost w := by
        unfold u wordCost
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro a ha
        cases a with
        | none => exact (hnone ha).elim
        | some i => rfl
      have h := hcross u hu hw
      rwa [hsum] at h
  have htop := wordPrice_top grade hc none ht hcost hall
  have hsub := wordPrice_capped_subadditive grade hc none ht
  have hprice := prefix_price_div hm hp hsub
  rw [htop] at hprice
  apply hprice.trans
  unfold prefixSum
  apply Finset.sum_le_sum
  intro i hi
  have hip := Finset.mem_range.mp hi
  simpa only [cost, augmentedCost] using
    wordPrice_le_letter grade hc (some ⟨i,hip⟩) (by rfl)

end Shortcut.W8EX.CoreJia.PrefixPrice

