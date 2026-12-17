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
public import Erdos361Final.Models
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


/-! Numeric assembly backend only. These lemmas do not assert that an arbitrary
physical object satisfies their rows. That source bridge must be proved separately. -/
set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.Final

theorem stair_five_small {d : ℝ} (hd : 0≤d) (h : d≤1/4) : stair 5 d=d/5 := by
  unfold stair
  norm_num [Finset.sum_range_succ]
  rw [max_eq_right hd, max_eq_left (by linarith only [h] : d-1/4≤0),
    max_eq_left (by linarith only [h] : d-1/2≤0), max_eq_left (by linarith only [h] : d-3/4≤0)]
  ring

theorem stair_five_large {d : ℝ} (hd : 1/4≤d) (h : d≤1/2) :
    stair 5 d=(2*d-1/4)/5 := by
  unfold stair
  norm_num [Finset.sum_range_succ]
  rw [max_eq_right (by linarith only [hd] : 0≤d), max_eq_right (by linarith only [hd] : 0≤d-1/4),
    max_eq_left (by linarith only [h] : d-1/2≤0), max_eq_left (by linarith only [h] : d-3/4≤0)]
  ring

/-- All zero-mass cases and both d regimes of the half-density arithmetic. -/
theorem half_arithmetic {d e a₁ a₂ a₃ a₄ : ℝ}
    (hd : 0<d) (hdmax : d≤1/2) (he : 0≤e) (hemax : e≤d/2)
    (h₁ : 0≤a₁) (h₂ : 0≤a₂) (h₃ : 0≤a₃)
    (h32 : a₃≤a₂) (h4 : a₄=0)
    (hstart : a₁≤max 0 (d-1/4+e/2))
    (href : 1/4≤d → a₁≤max (e/2) (d-1/4))
    (hsum : 2*a₂≤e) (hcross : 0<a₃ → a₁+a₃≤e)
    (hpositive : 0<a₂ → 1/3<d) :
    (d-e+a₁+a₂+a₃+a₄)/5 ≤ stair 5 d := by
  subst a₄
  by_cases hsmall : d≤1/4
  · rw [stair_five_small hd.le hsmall]
    have hz : a₂=0 := by by_contra hn; have := hpositive (lt_of_le_of_ne h₂ (Ne.symm hn)); linarith only [hd, hsmall, this]
    have hz3 : a₃=0 := by linarith only [h32, hz, h₃]
    have hh : max 0 (d-1/4+e/2)≤e/2 := max_le (by linarith only [he]) (by linarith only [hsmall])
    linarith only [h32, hh, hstart, hsum, hz]
  · have hlarge : 1/4≤d := le_of_lt (lt_of_not_ge hsmall)
    rw [stair_five_large hlarge hdmax]
    by_cases hz : a₂=0
    · have hz3 : a₃=0 := by linarith only [h32, hz, h₃]
      have he0 : 0≤d-1/4+e/2 := by linarith only [he, hsmall]
      rw [max_eq_right he0] at hstart
      linarith only [h32, hstart, hsum, hz]
    · have hp : 1/3<d := hpositive (lt_of_le_of_ne h₂ (Ne.symm hz))
      by_cases hz3 : a₃=0
      · have hh := href hlarge
        rw [max_eq_right (by linarith only [hemax, hp] : e/2≤d-1/4)] at hh
        linarith only [h32, hh, hsum]
      · have hh := hcross (lt_of_le_of_ne h₃ (Ne.symm hz3))
        linarith only [hemax, hh, hp, hsum]

/-- Candidate comparison and the two receivers use one original mass vector. -/
theorem joint_rows {x a₁ a₂ a₃ a₄ C E : ℝ}
    (h3 : a₃≤a₂) (h4 : a₄≤a₂)
    (hrecv : a₁+a₂≤2*C) (hfour : x+2*a₂+a₄≤4*E) :
    x+a₁+a₂+a₃+a₄≤(x+8*E+6*C)/3 ∧
    x+a₁+a₂+a₃+a₄≤4*E+a₁ := by
  constructor <;> linarith

/-- Uniform intersection of the decreasing and increasing budget lines. -/
theorem crossing_lines {W d e C E : ℝ}
    (hdec : W≤d/3+2*C+8*E/3-e/3)
    (hinc : W≤2*C+2*E-1/2+5*e/2) :
    W≤(5*d+44*E-1)/17+2*C := by
  linarith only [hdec, hinc]

/-- Exact high-window arithmetic, with each of the three structural cases explicit. -/
theorem high_window_arithmetic {d x a₁ a₂ a₃ a₄ C E : ℝ}
    (hd : 4/9≤d) (hdmax : d≤13/28)
    (hx : x<d/2) (h₃ : a₃≤a₂) (h₄ : a₄≤a₂)
    (hc : C≤d-1/3) (he : E≤d-1/3)
    (hrecv : a₁+a₂≤2*C) (hfour : x+2*a₂+a₄≤4*E)
    (htop : d/3<x → a₄≤max 0 (6*(d-x)-d-1)) :
    (x+a₁+a₂+a₃+a₄)/5≤stair 5 d := by
  rw [stair_five_large (by linarith only [hd]) (by linarith only [hdmax])]
  have hj := (joint_rows h₃ h₄ hrecv hfour).1
  by_cases hx3 : x≤d/3
  · linarith only [hc, hdmax, he, hfour, hrecv, hx, hx3, h₃, h₄]
  · have hx3' : d/3<x := lt_of_not_ge hx3
    have hz := htop hx3'
    by_cases hZ : 6*(d-x)-d-1≤0
    · rw [max_eq_left hZ] at hz
      linarith only [hZ, hc, hdmax, he, hfour, hrecv, hx, hz, h₃]
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hZ))] at hz
      have hdec : x+a₁+a₂+a₃+a₄≤d/3+2*C+8*E/3-(d-x)/3 := by linarith only [hfour, hrecv, h₃, h₄]
      have hinc : x+a₁+a₂+a₃+a₄≤2*C+2*E-1/2+5*(d-x)/2 := by linarith only [hfour, hrecv, hz, h₃]
      have h := crossing_lines hdec hinc
      linarith only [hc, hdmax, he, hfour, hrecv, hz, h₃, h₄]

theorem left_window_arithmetic {d x a₁ a₂ a₃ a₄ C E : ℝ}
    (hd : 1/3≤d) (hdmax : d≤3/8)
    (h₃ : a₃≤a₂) (hfour : x+2*a₂+a₄≤4*E)
    (h₁ : a₁≤C+(d-1/3)) (hc : C≤1/12) (he : E≤d/4) :
    (x+a₁+a₂+a₃+a₄)/5≤stair 5 d := by
  rw [stair_five_large (by linarith only [hd]) (by linarith only [hdmax])]
  linarith only [hc, he, hfour, h₁, h₃]

theorem middle_window_arithmetic {d x a₁ a₂ a₃ a₄ C E : ℝ}
    (hd : 3/8≤d) (hdmax : d≤4/9) (hx : x<d/2)
    (h₃ : a₃≤a₂) (h₄ : a₄≤a₂)
    (hrecv : a₁+a₂≤2*C) (hfour : x+2*a₂+a₄≤4*E)
    (hc : C≤d/4) (he : E≤d/4) :
    (x+a₁+a₂+a₃+a₄)/5≤stair 5 d := by
  rw [stair_five_large (by linarith only [hd]) (by linarith only [hdmax])]
  have hh := (joint_rows h₃ h₄ hrecv hfour).1
  linarith only [hc, hd, he, hfour, hrecv, hx, h₃, h₄]

#print axioms half_arithmetic
#print axioms high_window_arithmetic
#print axioms left_window_arithmetic
#print axioms middle_window_arithmetic
end Erdos361.A5Payment
