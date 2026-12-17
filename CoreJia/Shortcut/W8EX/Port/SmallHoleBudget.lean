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
-- W8EX port: verbatim copy of `CoreJia.SmallHoleBudget` (port436), module/namespace renamed (tools/port.py).
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! The uniform BMAX estimate used in the original smallest-window proof.
The bound covers every natural reciprocal index and every finite hole sum;
there is no numerical truncation. This is an arithmetic input, not a proof
of ZeroTopSmall: the actual continuous growth and conductor are separate. -/
noncomputable section
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.SmallHoleBudget
open _root_.CoreJia

def finiteHoleSum (d b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, max 0 (d-((i : ℝ)+1)*b)

theorem triangular_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ)+1)) = (n : ℝ)*((n : ℝ)+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem arithmetic_sum (d b : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (d-((i : ℝ)+1)*b)) =
      (n : ℝ)*d-(n : ℝ)*((n : ℝ)+1)*b/2 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, triangular_sum]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- The only small integer exception to the continuous quadratic estimate
is N=6; the integer gap between 3 and 4 supplies its exact improvement. -/
theorem integer_parabola_bound {N : ℕ} (hN : 6 ≤ N) (r : ℕ) :
    (r : ℝ)*((N : ℝ)+1-r) ≤ (2/7 : ℝ)*N*((N : ℝ)+1) := by
  by_cases h6 : N=6
  · subst N
    by_cases hr : r ≤ 3
    · have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
      have hp : 0 ≤ (3-(r : ℝ))*(4-r) := mul_nonneg (by linarith) (by linarith)
      norm_num only [Nat.cast_ofNat]
      nlinarith
    · have hr' : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
      have hp : 0 ≤ ((r : ℝ)-3)*(r-4) := mul_nonneg (by linarith) (by linarith)
      norm_num only [Nat.cast_ofNat]
      nlinarith
  · have h7 : (7 : ℝ) ≤ N := by exact_mod_cast (show 7 ≤ N by omega)
    have hp : 0 ≤ ((N : ℝ)+1)*((N : ℝ)-7) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (2*(r : ℝ)-((N : ℝ)+1))]

/-- Every quadratic partial sum is controlled by the same two genuine band
lower bounds. The comparison holds for all real d, not just sampled cells. -/
theorem quadratic_bound {N : ℕ} (hN : 6 ≤ N) {d b : ℝ}
    (hb1 : 2/((N : ℝ)*((N : ℝ)+1)) ≤ b)
    (hb2 : 2*(d-1/(N : ℝ)) ≤ b) (r : ℕ) :
    (r : ℝ)*d-(r : ℝ)*((r : ℝ)+1)*b/2 ≤ 2/7 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (0 : ℝ) < (N : ℝ)+1 := by positivity
  have hden : (0 : ℝ) < (N : ℝ)*((N : ℝ)+1) := mul_pos hN0 hN1
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hrr : (0 : ℝ) ≤ (r : ℝ)*((r : ℝ)+1) := by positivity
  let a : ℝ := ((N : ℝ)+2)/((N : ℝ)*((N : ℝ)+1))
  have hquad : (r : ℝ)*d-(r : ℝ)*((r : ℝ)+1)*b/2 ≤
      (r : ℝ)*((N : ℝ)+1-r)/((N : ℝ)*((N : ℝ)+1)) := by
    by_cases hda : d ≤ a
    · have hm := mul_le_mul_of_nonneg_left hb1 hrr
      have hd := mul_le_mul_of_nonneg_left hda hr
      calc
        (r : ℝ)*d-(r : ℝ)*((r : ℝ)+1)*b/2 ≤
            (r : ℝ)*a-(r : ℝ)*((r : ℝ)+1)/((N : ℝ)*((N : ℝ)+1)) := by
          simp only [div_eq_mul_inv] at hm ⊢
          nlinarith only [hm,hd]
        _ = _ := by dsimp [a]; ring
    · have had : a ≤ d := le_of_not_ge hda
      have hm := mul_le_mul_of_nonneg_left hb2 hrr
      have hd := mul_le_mul_of_nonneg_left had (sq_nonneg (r : ℝ))
      calc
        (r : ℝ)*d-(r : ℝ)*((r : ℝ)+1)*b/2 ≤
            -(r : ℝ)^2*a+(r : ℝ)*((r : ℝ)+1)/(N : ℝ) := by
          simp only [div_eq_mul_inv] at hm ⊢
          nlinarith only [hm,hd]
        _ = _ := by
          dsimp [a]
          field_simp
          ring
  apply hquad.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [integer_parabola_bound hN r]

/-- BMAX, for every finite truncation. The step with a positive last term
has every preceding term positive; otherwise the existing bound persists. -/
theorem finite_hole_bound {N : ℕ} (hN : 6 ≤ N) {d b : ℝ}
    (hb1 : 2/((N : ℝ)*((N : ℝ)+1)) ≤ b)
    (hb2 : 2*(d-1/(N : ℝ)) ≤ b) (n : ℕ) : finiteHoleSum d b n ≤ 2/7 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 ≤ b := (show 0 ≤ 2/((N : ℝ)*((N : ℝ)+1)) by positivity).trans hb1
  induction n with
  | zero => norm_num [finiteHoleSum]
  | succ n ih =>
    by_cases hlast : d-((n : ℝ)+1)*b ≤ 0
    · simpa only [finiteHoleSum, Finset.sum_range_succ,
        max_eq_left hlast,add_zero] using ih
    · have hall : ∀ i ∈ Finset.range (n+1), 0 ≤ d-((i : ℝ)+1)*b := by
        intro i hi
        have hi' : (i : ℝ) ≤ n := by
          exact_mod_cast (show i ≤ n by have := Finset.mem_range.mp hi; omega)
        have hm := mul_le_mul_of_nonneg_right hi' hb
        linarith
      have he : finiteHoleSum d b (n+1) =
          (n+1 : ℕ)*d-(n+1 : ℕ)*((n+1 : ℕ)+1)*b/2 := by
        unfold finiteHoleSum
        rw [Finset.sum_congr rfl (fun i hi => max_eq_right (hall i hi))]
        exact arithmetic_sum d b (n+1)
      rw [he]
      exact quadratic_bound hN hb1 hb2 (n+1)


end Shortcut.W8EX.CoreJia.SmallHoleBudget

