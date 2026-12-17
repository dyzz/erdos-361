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
public import W0Lean.Foundations

@[expose] public section


/-!
# Corner values of the envelope (milestones M2/M4, exemplars)

Two of the 22 turning points of the Erdos #361 progress function are pinned
unconditionally: the envelope equals 1/12 at d = 23/60 and 3/28 at d = 37/84.
Every finite index k <= 25 (resp. k <= 30) is handled by the band-sum bound of
W0Lean.Foundations (full or truncated form, according to whether the last
contributing band ends before d), and the infinite tail k >= 26 (resp. k >= 31)
is handled by the quadratic tail bound. The exhibit indices k = 2 (resp. k = 1)
attain the value exactly.

No `sorry`, no new axioms. The remaining 20 corners follow the same pattern.
-/

noncomputable section

open MeasureTheory Set

namespace Erdos361.W0Corners

open Erdos361.W0Contract (gamma intervalMass envelope)
open Erdos361.W0Foundations (hj0_of_le sum_range_succ_one intervalMass_lt_top
  intervalMass_gamma_le_sum intervalMass_gamma_le_sum_trunc
  intervalMass_gamma_le_quadratic envelope_bddAbove)

theorem envelope_23_60 : envelope ((23:ℝ) / 60) = ((1:ℝ) / 12) := by
  have hkxe : intervalMass (gamma 2) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 2 1 (hj0_of_le (j0 := 1) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have hkxg : ((1:ℝ) / 12) ≤ intervalMass (gamma 2) ((23:ℝ) / 60) := by
    have hsub : Set.Ioo ((1:ℝ) / 4) ((1:ℝ) / 3) ⊆ gamma 2 ∩ Set.Icc 0 ((23:ℝ) / 60) := by
      rintro t ⟨h1, h2⟩
      have hg : t ∈ gamma 2 := Set.mem_iUnion.mpr ⟨0, by norm_num [Set.mem_Ioo]; exact ⟨h1, h2⟩⟩
      exact ⟨hg, ⟨by linarith, by linarith⟩⟩
    have hv : volume (Set.Ioo ((1:ℝ) / 4) ((1:ℝ) / 3)) = ENNReal.ofReal (((1:ℝ) / 12)) := by
      rw [Real.volume_Ioo]
      congr 1
      norm_num
    calc ((1:ℝ) / 12)
        = (ENNReal.ofReal ((1:ℝ) / 12)).toReal := (ENNReal.toReal_ofReal (by norm_num)).symm
      _ = (volume (Set.Ioo ((1:ℝ) / 4) ((1:ℝ) / 3))).toReal := by rw [hv]
      _ ≤ intervalMass (gamma 2) ((23:ℝ) / 60) := by
          rw [Erdos361.W0Contract.intervalMass]
          exact ENNReal.toReal_mono (intervalMass_lt_top _ _).ne (measure_mono hsub)
  have hge : ((1:ℝ) / 12) ≤ envelope ((23:ℝ) / 60) := by
    refine le_csSup (envelope_bddAbove _ (by norm_num)) ⟨2, le_antisymm hkxe hkxg⟩
  refine le_antisymm ?_ hge
  refine csSup_le (Set.range_nonempty _) fun y hy => ?_
  obtain ⟨k, rfl⟩ := hy
  have ub0 : intervalMass (gamma 0) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 0 0 (hj0_of_le (j0 := 0) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub1 : intervalMass (gamma 1) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 1 (by norm_num : (1:ℕ) ≤ 1) (hj0_of_le (j0 := 1) (by norm_num)) (by norm_num : (((1:ℕ):ℝ) / ((((1:ℕ):ℝ) + 2)) < ((23:ℝ) / 60)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub2 : intervalMass (gamma 2) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 2 1 (hj0_of_le (j0 := 1) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub3 : intervalMass (gamma 3) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 3 1 (hj0_of_le (j0 := 1) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub4 : intervalMass (gamma 4) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 4 (by norm_num : (1:ℕ) ≤ 2) (hj0_of_le (j0 := 2) (by norm_num)) (by norm_num : (((2:ℕ):ℝ) / ((((4:ℕ):ℝ) + 2)) < ((23:ℝ) / 60)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub5 : intervalMass (gamma 5) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 5 2 (hj0_of_le (j0 := 2) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub6 : intervalMass (gamma 6) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 6 (by norm_num : (1:ℕ) ≤ 3) (hj0_of_le (j0 := 3) (by norm_num)) (by norm_num : (((3:ℕ):ℝ) / ((((6:ℕ):ℝ) + 2)) < ((23:ℝ) / 60)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub7 : intervalMass (gamma 7) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 7 3 (hj0_of_le (j0 := 3) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub8 : intervalMass (gamma 8) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 8 3 (hj0_of_le (j0 := 3) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub9 : intervalMass (gamma 9) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 9 (by norm_num : (1:ℕ) ≤ 4) (hj0_of_le (j0 := 4) (by norm_num)) (by norm_num : (((4:ℕ):ℝ) / ((((9:ℕ):ℝ) + 2)) < ((23:ℝ) / 60)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub10 : intervalMass (gamma 10) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 10 4 (hj0_of_le (j0 := 4) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub11 : intervalMass (gamma 11) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 11 4 (hj0_of_le (j0 := 4) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub12 : intervalMass (gamma 12) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 12 5 (hj0_of_le (j0 := 5) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub13 : intervalMass (gamma 13) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 13 5 (hj0_of_le (j0 := 5) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub14 : intervalMass (gamma 14) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 14 (by norm_num : (1:ℕ) ≤ 6) (hj0_of_le (j0 := 6) (by norm_num)) (by norm_num : (((6:ℕ):ℝ) / ((((14:ℕ):ℝ) + 2)) < ((23:ℝ) / 60)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub15 : intervalMass (gamma 15) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 15 6 (hj0_of_le (j0 := 6) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub16 : intervalMass (gamma 16) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 16 6 (hj0_of_le (j0 := 6) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub17 : intervalMass (gamma 17) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 17 7 (hj0_of_le (j0 := 7) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub18 : intervalMass (gamma 18) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 18 7 (hj0_of_le (j0 := 7) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub19 : intervalMass (gamma 19) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 19 (by norm_num : (1:ℕ) ≤ 8) (hj0_of_le (j0 := 8) (by norm_num)) (by norm_num : (((8:ℕ):ℝ) / ((((19:ℕ):ℝ) + 2)) < ((23:ℝ) / 60)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub20 : intervalMass (gamma 20) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 20 8 (hj0_of_le (j0 := 8) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub21 : intervalMass (gamma 21) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 21 8 (hj0_of_le (j0 := 8) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub22 : intervalMass (gamma 22) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 22 9 (hj0_of_le (j0 := 9) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub23 : intervalMass (gamma 23) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 23 9 (hj0_of_le (j0 := 9) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub24 : intervalMass (gamma 24) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 24 9 (hj0_of_le (j0 := 9) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub25 : intervalMass (gamma 25) ((23:ℝ) / 60) ≤ ((1:ℝ) / 12) := by
    refine le_trans (intervalMass_gamma_le_sum 25 10 (hj0_of_le (j0 := 10) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  rcases Nat.lt_or_ge k 26 with hk | hk
  · interval_cases k
    · exact ub0
    · exact ub1
    · exact ub2
    · exact ub3
    · exact ub4
    · exact ub5
    · exact ub6
    · exact ub7
    · exact ub8
    · exact ub9
    · exact ub10
    · exact ub11
    · exact ub12
    · exact ub13
    · exact ub14
    · exact ub15
    · exact ub16
    · exact ub17
    · exact ub18
    · exact ub19
    · exact ub20
    · exact ub21
    · exact ub22
    · exact ub23
    · exact ub24
    · exact ub25
  · -- quadratic tail for the infinite tail of indices
    have hmono : ((((23:ℝ) / 60) * ((23:ℝ) / 60)) + ((23:ℝ) / 60)) / (2 * ((k:ℝ) + 1)) ≤ ((((23:ℝ) / 60) * ((23:ℝ) / 60)) + ((23:ℝ) / 60)) / ((2:ℝ) * 27) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h27 : ((2:ℝ) * 27) ≤ 2 * ((k:ℝ) + 1) := by
        have hk' : ((26:ℝ) ≤ (k:ℝ)) := Nat.cast_le.mpr hk
        linarith
      exact mul_le_mul_of_nonneg_left h27 (by positivity)
    refine le_trans (intervalMass_gamma_le_quadratic k (by norm_num)) ?_
    refine le_trans (add_le_add (le_refl (((23:ℝ) / 60) * ((23:ℝ) / 60) / 2)) hmono) ?_
    norm_num

theorem envelope_37_84 : envelope ((37:ℝ) / 84) = ((3:ℝ) / 28) := by
  have hkxe : intervalMass (gamma 1) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 1 (by norm_num : (1:ℕ) ≤ 1) (hj0_of_le (j0 := 1) (by norm_num)) (by norm_num : (((1:ℕ):ℝ) / ((((1:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have hkxg : ((3:ℝ) / 28) ≤ intervalMass (gamma 1) ((37:ℝ) / 84) := by
    have hsub : Set.Ioc ((1:ℝ) / 3) ((37:ℝ) / 84) ⊆ gamma 1 ∩ Set.Icc 0 ((37:ℝ) / 84) := by
      rintro t ⟨h1, h2⟩
      have hg : t ∈ gamma 1 := Set.mem_iUnion.mpr ⟨0, by norm_num [Set.mem_Ioo]; exact ⟨h1, by linarith⟩⟩
      exact ⟨hg, ⟨by linarith, by linarith⟩⟩
    have hv : volume (Set.Ioc ((1:ℝ) / 3) ((37:ℝ) / 84)) = ENNReal.ofReal (((3:ℝ) / 28)) := by
      rw [Real.volume_Ioc]
      congr 1
      norm_num
    calc ((3:ℝ) / 28)
        = (ENNReal.ofReal ((3:ℝ) / 28)).toReal := (ENNReal.toReal_ofReal (by norm_num)).symm
      _ = (volume (Set.Ioc ((1:ℝ) / 3) ((37:ℝ) / 84))).toReal := by rw [hv]
      _ ≤ intervalMass (gamma 1) ((37:ℝ) / 84) := by
          rw [Erdos361.W0Contract.intervalMass]
          exact ENNReal.toReal_mono (intervalMass_lt_top _ _).ne (measure_mono hsub)
  have hge : ((3:ℝ) / 28) ≤ envelope ((37:ℝ) / 84) := by
    refine le_csSup (envelope_bddAbove _ (by norm_num)) ⟨1, le_antisymm hkxe hkxg⟩
  refine le_antisymm ?_ hge
  refine csSup_le (Set.range_nonempty _) fun y hy => ?_
  obtain ⟨k, rfl⟩ := hy
  have ub0 : intervalMass (gamma 0) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 0 0 (hj0_of_le (j0 := 0) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub1 : intervalMass (gamma 1) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 1 (by norm_num : (1:ℕ) ≤ 1) (hj0_of_le (j0 := 1) (by norm_num)) (by norm_num : (((1:ℕ):ℝ) / ((((1:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub2 : intervalMass (gamma 2) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 2 1 (hj0_of_le (j0 := 1) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub3 : intervalMass (gamma 3) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 3 (by norm_num : (1:ℕ) ≤ 2) (hj0_of_le (j0 := 2) (by norm_num)) (by norm_num : (((2:ℕ):ℝ) / ((((3:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub4 : intervalMass (gamma 4) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 4 2 (hj0_of_le (j0 := 2) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub5 : intervalMass (gamma 5) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 5 (by norm_num : (1:ℕ) ≤ 3) (hj0_of_le (j0 := 3) (by norm_num)) (by norm_num : (((3:ℕ):ℝ) / ((((5:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub6 : intervalMass (gamma 6) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 6 3 (hj0_of_le (j0 := 3) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub7 : intervalMass (gamma 7) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 7 3 (hj0_of_le (j0 := 3) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub8 : intervalMass (gamma 8) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 8 (by norm_num : (1:ℕ) ≤ 4) (hj0_of_le (j0 := 4) (by norm_num)) (by norm_num : (((4:ℕ):ℝ) / ((((8:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub9 : intervalMass (gamma 9) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 9 4 (hj0_of_le (j0 := 4) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub10 : intervalMass (gamma 10) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 10 (by norm_num : (1:ℕ) ≤ 5) (hj0_of_le (j0 := 5) (by norm_num)) (by norm_num : (((5:ℕ):ℝ) / ((((10:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub11 : intervalMass (gamma 11) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 11 5 (hj0_of_le (j0 := 5) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub12 : intervalMass (gamma 12) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 12 (by norm_num : (1:ℕ) ≤ 6) (hj0_of_le (j0 := 6) (by norm_num)) (by norm_num : (((6:ℕ):ℝ) / ((((12:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub13 : intervalMass (gamma 13) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 13 6 (hj0_of_le (j0 := 6) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub14 : intervalMass (gamma 14) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 14 (by norm_num : (1:ℕ) ≤ 7) (hj0_of_le (j0 := 7) (by norm_num)) (by norm_num : (((7:ℕ):ℝ) / ((((14:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub15 : intervalMass (gamma 15) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 15 7 (hj0_of_le (j0 := 7) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub16 : intervalMass (gamma 16) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 16 7 (hj0_of_le (j0 := 7) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub17 : intervalMass (gamma 17) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 17 8 (hj0_of_le (j0 := 8) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub18 : intervalMass (gamma 18) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 18 8 (hj0_of_le (j0 := 8) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub19 : intervalMass (gamma 19) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 19 9 (hj0_of_le (j0 := 9) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub20 : intervalMass (gamma 20) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 20 9 (hj0_of_le (j0 := 9) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub21 : intervalMass (gamma 21) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 21 (by norm_num : (1:ℕ) ≤ 10) (hj0_of_le (j0 := 10) (by norm_num)) (by norm_num : (((10:ℕ):ℝ) / ((((21:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub22 : intervalMass (gamma 22) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 22 10 (hj0_of_le (j0 := 10) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub23 : intervalMass (gamma 23) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum_trunc 23 (by norm_num : (1:ℕ) ≤ 11) (hj0_of_le (j0 := 11) (by norm_num)) (by norm_num : (((11:ℕ):ℝ) / ((((23:ℕ):ℝ) + 2)) < ((37:ℝ) / 84)))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub24 : intervalMass (gamma 24) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 24 11 (hj0_of_le (j0 := 11) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub25 : intervalMass (gamma 25) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 25 11 (hj0_of_le (j0 := 11) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub26 : intervalMass (gamma 26) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 26 12 (hj0_of_le (j0 := 12) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub27 : intervalMass (gamma 27) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 27 12 (hj0_of_le (j0 := 12) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub28 : intervalMass (gamma 28) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 28 13 (hj0_of_le (j0 := 13) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub29 : intervalMass (gamma 29) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 29 13 (hj0_of_le (j0 := 13) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  have ub30 : intervalMass (gamma 30) ((37:ℝ) / 84) ≤ ((3:ℝ) / 28) := by
    refine le_trans (intervalMass_gamma_le_sum 30 14 (hj0_of_le (j0 := 14) (by norm_num))) ?_
    rw [sum_range_succ_one]
    norm_num
  rcases Nat.lt_or_ge k 31 with hk | hk
  · interval_cases k
    · exact ub0
    · exact ub1
    · exact ub2
    · exact ub3
    · exact ub4
    · exact ub5
    · exact ub6
    · exact ub7
    · exact ub8
    · exact ub9
    · exact ub10
    · exact ub11
    · exact ub12
    · exact ub13
    · exact ub14
    · exact ub15
    · exact ub16
    · exact ub17
    · exact ub18
    · exact ub19
    · exact ub20
    · exact ub21
    · exact ub22
    · exact ub23
    · exact ub24
    · exact ub25
    · exact ub26
    · exact ub27
    · exact ub28
    · exact ub29
    · exact ub30
  · -- quadratic tail for the infinite tail of indices
    have hmono : ((((37:ℝ) / 84) * ((37:ℝ) / 84)) + ((37:ℝ) / 84)) / (2 * ((k:ℝ) + 1)) ≤ ((((37:ℝ) / 84) * ((37:ℝ) / 84)) + ((37:ℝ) / 84)) / ((2:ℝ) * 32) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h27 : ((2:ℝ) * 32) ≤ 2 * ((k:ℝ) + 1) := by
        have hk' : ((31:ℝ) ≤ (k:ℝ)) := Nat.cast_le.mpr hk
        linarith
      exact mul_le_mul_of_nonneg_left h27 (by positivity)
    refine le_trans (intervalMass_gamma_le_quadratic k (by norm_num)) ?_
    refine le_trans (add_le_add (le_refl (((37:ℝ) / 84) * ((37:ℝ) / 84) / 2)) hmono) ?_
    norm_num

end Erdos361.W0Corners
