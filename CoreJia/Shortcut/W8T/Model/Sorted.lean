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


/-! # Increasing rearrangement of a real function on a finite set (used in `lem:cj-doubleprime`) -/

set_option autoImplicit false

open Finset

namespace Shortcut.W8T.Model
variable {α : Type*}

/-- `s` is the increasing rearrangement of `f` on `F` -/
structure IsSorted (F : Finset α) (f : α → ℝ) (s : ℕ → ℝ) : Prop where
  mono : ∀ i j, i ≤ j → j < F.card → s i ≤ s j
  le_iff : ∀ i < F.card, ∀ τ, s i ≤ τ ↔ i < (F.filter fun x => f x ≤ τ).card
  sum : ∑ i ∈ range F.card, s i = ∑ x ∈ F, f x

theorem exists_sorted (F : Finset α) (f : α → ℝ) : ∃ s, IsSorted F f s := by
  classical
  set m := F.card with hm
  let g : Fin m → ℝ := fun i => f (F.equivFin.symm i)
  let π := Tuple.sort g
  have hmono : Monotone (g ∘ π) := Tuple.monotone_sort g
  let s : ℕ → ℝ := fun i => if h : i < m then g (π ⟨i, h⟩) else 0
  have hs : ∀ i (h : i < m), s i = g (π ⟨i, h⟩) := fun i h => by simp [s, h]
  have hm' : ∀ i j, i ≤ j → j < m → s i ≤ s j := fun i j hij hj => by
    rw [hs i (hij.trans_lt hj), hs j hj]; exact hmono (by exact_mod_cast hij)
  -- counting
  have hcount : ∀ τ, (F.filter fun x => f x ≤ τ).card = ((range m).filter fun i => s i ≤ τ).card := by
    intro τ
    symm
    apply Finset.card_bij (fun i hi => ((F.equivFin.symm (π ⟨i, mem_range.1 (mem_filter.1 hi).1⟩) : F) : α))
    · intro i hi
      have := (mem_filter.1 hi)
      rw [hs i (mem_range.1 this.1)] at this
      exact mem_filter.2 ⟨Subtype.prop _, this.2⟩
    · intro i hi j hj h
      have := π.injective (F.equivFin.symm.injective (Subtype.ext h))
      simpa using this
    · intro x hx
      obtain ⟨hxF, hxτ⟩ := mem_filter.1 hx
      refine ⟨(π.symm (F.equivFin ⟨x, hxF⟩)).val, ?_, by simp⟩
      refine mem_filter.2 ⟨mem_range.2 (Fin.isLt _), ?_⟩
      rw [hs _ (Fin.isLt _)]
      simpa [g] using hxτ
  refine ⟨s, hm', ?_, ?_⟩
  · intro i hi τ
    rw [hcount]
    constructor
    · intro h
      have : range (i + 1) ⊆ (range m).filter fun i => s i ≤ τ := fun j hj => by
        rw [mem_range] at hj
        exact mem_filter.2 ⟨mem_range.2 (by omega), (hm' j i (by omega) hi).trans h⟩
      have := Finset.card_le_card this
      rw [card_range] at this; omega
    · intro h
      by_contra hc
      have : ((range m).filter fun i => s i ≤ τ) ⊆ range i := fun j hj => by
        obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
        rw [mem_range] at hj1 ⊢
        by_contra hji
        exact hc ((hm' i j (not_lt.1 hji) hj1).trans hj2)
      have := Finset.card_le_card this
      rw [card_range] at this; omega
  · rw [← hm, Finset.sum_range]
    calc ∑ i : Fin m, s i = ∑ i : Fin m, g (π i) := Finset.sum_congr rfl fun i _ => hs i i.2
      _ = ∑ i : Fin m, g i := Equiv.sum_comp π g
      _ = ∑ x : F, f x := Equiv.sum_comp F.equivFin.symm (fun x : F => f x)
      _ = ∑ x ∈ F, f x := Finset.sum_coe_sort F f

namespace IsSorted
variable {F : Finset α} {f : α → ℝ} {s : ℕ → ℝ}

/-- `s i < τ` has more than `i` witnesses `f x < τ` -/
theorem lt_count (h : IsSorted F f s) {i : ℕ} (hi : i < F.card) {τ : ℝ} (hlt : s i < τ) :
    i + 1 ≤ (F.filter fun x => f x < τ).card :=
  le_trans ((h.le_iff i hi _).1 le_rfl) (card_le_card fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨h1, h2.trans_lt hlt⟩)

theorem count (h : IsSorted F f s) {i : ℕ} (hi : i < F.card) : i + 1 ≤ (F.filter fun x => f x ≤ s i).card :=
  (h.le_iff i hi _).1 le_rfl

/-- every value is attained or exceeded: a lower bound of `f` on `F` bounds `s` -/
theorem ge (h : IsSorted F f s) {τ : ℝ} (hF : ∀ x ∈ F, τ ≤ f x) {i : ℕ} (hi : i < F.card) : τ ≤ s i := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos _) (h.count hi))
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  exact (hF x h1).trans h2

theorem le (h : IsSorted F f s) {τ : ℝ} (hF : ∀ x ∈ F, f x ≤ τ) {i : ℕ} (hi : i < F.card) : s i ≤ τ := by
  rw [h.le_iff i hi, Finset.filter_true_of_mem hF]; exact hi

/-- comparison: `G ⊆ F`, `f ≤ g` on `G` -/
theorem le_of_subset (h : IsSorted F f s) {G : Finset α} {g : α → ℝ} {t : ℕ → ℝ} (ht : IsSorted G g t)
    (hGF : G ⊆ F) (hfg : ∀ x ∈ G, f x ≤ g x) {i : ℕ} (hi : i < G.card) : s i ≤ t i := by
  rw [h.le_iff i (hi.trans_le (card_le_card hGF))]
  refine lt_of_lt_of_le (Nat.lt_of_succ_le (ht.count hi)) (card_le_card fun x hx => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨hGF h1, (hfg x h1).trans h2⟩

theorem sum_le (h : IsSorted F f s) {G : Finset α} (hGF : G ⊆ F) : ∑ i ∈ range G.card, s i ≤ ∑ x ∈ G, f x := by
  obtain ⟨t, ht⟩ := exists_sorted G f
  rw [← ht.sum]
  exact Finset.sum_le_sum fun i hi => h.le_of_subset ht hGF (fun _ _ => le_rfl) (mem_range.1 hi)

end IsSorted

end Shortcut.W8T.Model
