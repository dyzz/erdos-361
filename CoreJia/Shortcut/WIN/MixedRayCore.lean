module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section


/-! Finite steps for the ordinary-family version of Proposition 8.56. -/
set_option autoImplicit false
namespace Shortcut.WIN.MixedRay
open Finset

/-- Reverse the last 2r-k costs, where k is twice the target mass rounded down. -/
theorem reverse_tail {v : ℕ → ℝ} {l s : ℕ}
    (hs : 2 * (∑ i ∈ range s, v (l+i)) < (s : ℝ)) :
    ∃ i j : ℕ, i < s ∧ j < s ∧ i + j + 1 = s ∧ v (l+i) + v (l+j) < 1 := by
  by_contra hx
  have he : (s : ℝ) ≤ ∑ i ∈ range s, (v (l+i) + v (l+(s-1-i))) := by
    calc
      (s : ℝ) = ∑ _i ∈ range s, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        exact le_of_not_gt (fun h => hx ⟨i, s-1-i, hi', by omega, by omega, h⟩)
  rw [sum_add_distrib] at he
  have hrev : (∑ i ∈ range s, v (l+(s-1-i))) = ∑ i ∈ range s, v (l+i) := by
    refine sum_bij' (fun i _ => s-1-i) (fun i _ => s-1-i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_range] at *
      omega
    · intro i _
      rfl
  linarith

/-- Two prefixes of a cost-sorted array, including the short case k < r. -/
theorem two_prefixes {v : ℕ → ℝ} {k r : ℕ}
    (hv : ∀ i < r, 0 ≤ v i) (hv0 : v 0 = 0) (hlt : ∀ i < r, v i < 1)
    (hm : ∀ i j, i ≤ j → j < r → v i ≤ v j)
    (he : (k : ℝ) < 2 * ((r : ℝ) - ∑ i ∈ range r, v i)) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≤ r ∧ y ≤ r ∧ k < x+y ∧
      ∀ i < x, ∀ j < y, v i + v j < 1 := by
  by_cases hkr : k < r
  · refine ⟨1,r,by omega,by omega,by omega,le_rfl,by omega,?_⟩
    intro i hi j hj
    rw [show i = 0 by omega, hv0, zero_add]
    exact hlt j hj
  have hn : 0 ≤ ∑ i ∈ range r, v i := sum_nonneg (fun i hi => hv i (mem_range.mp hi))
  have hk : k < 2*r := by
    have : (k : ℝ) < 2*(r : ℝ) := by linarith
    exact_mod_cast this
  let l := k-r
  let s := 2*r-k
  have hls : l+s = r := by unfold l s; omega
  have heq : (∑ i ∈ range l, v i) + (∑ i ∈ range s, v (l+i)) = ∑ i ∈ range r, v i := by
    rw [← sum_range_add, hls]
  have hnl : 0 ≤ ∑ i ∈ range l, v i :=
    sum_nonneg (fun i hi => hv i (by have := mem_range.mp hi; omega))
  have hs : (s : ℝ) + k = 2*(r : ℝ) := by
    exact_mod_cast (show s+k = 2*r by unfold s; omega)
  obtain ⟨i,j,hi,hj,heij,hij⟩ := reverse_tail (v := v) (l := l) (s := s) (by linarith)
  have hl : l+r = k := by unfold l; omega
  refine ⟨l+i+1,l+j+1,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro a ha b hb
  exact lt_of_le_of_lt (add_le_add (hm a (l+i) (by omega) (by omega))
    (hm b (l+j) (by omega) (by omega))) hij



end Shortcut.WIN.MixedRay
