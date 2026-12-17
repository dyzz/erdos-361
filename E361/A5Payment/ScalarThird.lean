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
public import W0Lean.Foundations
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

set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.W0Contract Erdos361.W0Foundations
theorem gamma_third_0 {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    intervalMass (gamma 0) d≤d/3 := by
  have hm := intervalMass_gamma_le_sum 0 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [hdmax]))
  norm_num [Finset.sum_range_succ] at hm
  linarith only [hd, hm]
theorem gamma_third_1 {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    intervalMass (gamma 1) d≤d/3 := by
  by_cases h0 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 1 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [hd, hm]
  have hm := intervalMass_gamma_le_sum_trunc 1 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0, hdmax])) (by norm_num <;> linarith only [h0])
  norm_num [Finset.sum_range_succ] at hm
  linarith only [hdmax, hm]
theorem gamma_third_2 {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    intervalMass (gamma 2) d≤d/3 := by
  by_cases h0 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum 2 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [hd, hm]
  by_cases h1 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 2 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0, h1])) (by norm_num <;> linarith only [h0])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h0, h1, hm]
  have hm := intervalMass_gamma_le_sum 2 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [hdmax]))
  norm_num [Finset.sum_range_succ] at hm
  linarith only [h1, hdmax, hm]
theorem gamma_third_3 {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    intervalMass (gamma 3) d≤d/3 := by
  by_cases h0 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 3 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [hd, hm]
  by_cases h1 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 3 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0, h1])) (by norm_num <;> linarith only [h0])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h0, h1, hm]
  by_cases h2 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 3 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h1, h2, hm]
  have hm := intervalMass_gamma_le_sum_trunc 3 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2, hdmax])) (by norm_num <;> linarith only [h2])
  norm_num [Finset.sum_range_succ] at hm
  linarith only [h2, hdmax, hm]
theorem gamma_third_4 {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    intervalMass (gamma 4) d≤d/3 := by
  by_cases h0 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum 4 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [hd, hm]
  by_cases h1 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 4 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0, h1])) (by norm_num <;> linarith only [h0])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h0, h1, hm]
  by_cases h2 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 4 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h1, h2, hm]
  by_cases h3 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 4 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2, h3])) (by norm_num <;> linarith only [h2])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h2, h3, hm]
  have hm := intervalMass_gamma_le_sum 4 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [hdmax]))
  norm_num [Finset.sum_range_succ] at hm
  linarith only [h2, hdmax, hm]
theorem gamma_third_5 {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    intervalMass (gamma 5) d≤d/3 := by
  by_cases h0 : d≤(1/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 5 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [hd, hm]
  by_cases h1 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 5 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0, h1])) (by norm_num <;> linarith only [h0])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h0, h1, hm]
  by_cases h2 : d≤(2/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 5 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h1, h2, hm]
  by_cases h3 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 5 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2, h3])) (by norm_num <;> linarith only [h2])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h2, h3, hm]
  by_cases h4 : d≤(3/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 5 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h4]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h3, h4, hm]
  have hm := intervalMass_gamma_le_sum_trunc 5 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h3, hdmax])) (by norm_num <;> linarith only [h4])
  norm_num [Finset.sum_range_succ] at hm
  linarith only [h3, hdmax, hm]
theorem gamma_third_6 {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    intervalMass (gamma 6) d≤d/3 := by
  by_cases h0 : d≤(1/8:ℝ)
  · have hm := intervalMass_gamma_le_sum 6 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [hd, hm]
  by_cases h1 : d≤(1/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 6 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0, h1])) (by norm_num <;> linarith only [h0])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h0, h1, hm]
  by_cases h2 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum 6 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h1, h2, hm]
  by_cases h3 : d≤(2/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 6 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2, h3])) (by norm_num <;> linarith only [h2])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h2, h3, hm]
  by_cases h4 : d≤(3/8:ℝ)
  · have hm := intervalMass_gamma_le_sum 6 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h4]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h2, h4, hm]
  by_cases h5 : d≤(3/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 6 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h4, h5])) (by norm_num <;> linarith only [h4])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h4, h5, hm]
  have hm := intervalMass_gamma_le_sum 6 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [hdmax]))
  norm_num [Finset.sum_range_succ] at hm
  linarith only [h5, hdmax, hm]
theorem gamma_third_7 {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    intervalMass (gamma 7) d≤d/3 := by
  by_cases h0 : d≤(1/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 7 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [hd, hm]
  by_cases h1 : d≤(1/8:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 7 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h0, h1])) (by norm_num <;> linarith only [h0])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h0, h1, hm]
  by_cases h2 : d≤(2/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 7 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h1, h2, hm]
  by_cases h3 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 7 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h2, h3])) (by norm_num <;> linarith only [h2])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h2, h3, hm]
  by_cases h4 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 7 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h4]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h3, h4, hm]
  by_cases h5 : d≤(3/8:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 7 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h4, h5])) (by norm_num <;> linarith only [h4])
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h4, h5, hm]
  by_cases h6 : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 7 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith only [h6]))
    norm_num [Finset.sum_range_succ] at hm
    linarith only [h4, h6, hm]
  have hm := intervalMass_gamma_le_sum_trunc 7 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith only [h4, hdmax])) (by norm_num <;> linarith only [h6])
  norm_num [Finset.sum_range_succ] at hm
  linarith only [h4, hdmax, hm]
theorem envelope_third {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) : envelope d≤d/3 := by
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨k,rfl⟩
  by_cases hk : k<8
  · interval_cases k
    · exact gamma_third_0 hd hdmax
    · exact gamma_third_1 hd hdmax
    · exact gamma_third_2 hd hdmax
    · exact gamma_third_3 hd hdmax
    · exact gamma_third_4 hd hdmax
    · exact gamma_third_5 hd hdmax
    · exact gamma_third_6 hd hdmax
    · exact gamma_third_7 hd hdmax
  · have hk8 : (8:ℝ)≤k := by exact_mod_cast (Nat.le_of_not_gt hk)
    have hm := intervalMass_gamma_le_quadratic k hd
    have hh : (d*d+d)/(2*((k:ℝ)+1))≤(d*d+d)/18 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      linarith only [hk8]
    have hsq : d*d≤d/2 := by nlinarith only [hd, hdmax]
    linarith only [hh, hm, hsq]
#print axioms envelope_third
end Erdos361.A5Payment
