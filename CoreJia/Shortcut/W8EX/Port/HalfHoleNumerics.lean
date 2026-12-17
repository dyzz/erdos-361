module
-- W8EX port: verbatim copy of `CoreJia.HalfHoleNumerics` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.SmallHoleBudget

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Finite half-hole algebra. Every requested truncation is bounded by one
explicit larger truncation of the same hinge sum. No infinite sum, tail
attainment, or model conclusion is assumed. -/
noncomputable section
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.HalfHoleNumerics
open _root_.CoreJia
open SmallHoleBudget

theorem hole_cutoff_mono {x y : ℝ} (hxy : x≤y) (b : ℝ) (n : ℕ) :
    finiteHoleSum x b n≤finiteHoleSum y b n := by
  exact Finset.sum_le_sum (fun _ _ => max_le_max le_rfl (sub_le_sub_right hxy _))

theorem hole_step_antitone {b c : ℝ} (hbc : b≤c) (d : ℝ) (n : ℕ) :
    finiteHoleSum d c n≤finiteHoleSum d b n := by
  exact by apply Finset.sum_le_sum
           intro i _
           apply max_le_max le_rfl
           exact sub_le_sub_left (mul_le_mul_of_nonneg_left hbc (by positivity)) d

theorem hole_length_mono (d b : ℝ) {n k : ℕ} (hnk : n≤k) :
    finiteHoleSum d b n≤finiteHoleSum d b k := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk)
  intro _ _ _
  exact le_max_left _ _

/-- The shift is exact already at finite length, with the first hinge
explicitly separated. -/
theorem hole_shift (v b : ℝ) (n : ℕ) :
    finiteHoleSum (v+b) b (n+1)=max 0 v+finiteHoleSum v b n := by
  unfold finiteHoleSum
  rw [Finset.sum_range_succ']
  have he (i : ℕ) : v+b-(((i+1:ℕ):ℝ)+1)*b=v-((i:ℝ)+1)*b := by
    push_cast
    ring
  simp only [he,Nat.cast_zero,zero_add,one_mul,add_sub_cancel_right]
  ring

theorem hole_shift_le {v : ℝ} (hv : 0≤v) (b : ℝ) (n : ℕ) :
    finiteHoleSum (v+b) b n≤v+finiteHoleSum v b n := by
  calc
    finiteHoleSum (v+b) b n≤finiteHoleSum (v+b) b (n+1) :=
      hole_length_mono _ _ (Nat.le_succ n)
    _ = _ := by rw [hole_shift,max_eq_right hv]

/-- The actual e≤d range absorbs the first hinge, including its zero
endpoint. The length need not cover all positive terms. -/
theorem absorb_first {d e : ℝ} (hed : e≤d) (n : ℕ) :
    e+finiteHoleSum d e n≤d+finiteHoleSum (d-e) e n := by
  have h := hole_shift_le (sub_nonneg.mpr hed) e n
  simp only [sub_add_cancel] at h
  linarith

theorem hole_double_shift {d w : ℝ} (hw : 0≤w) (hwd : 2*w≤d) (n : ℕ) :
    finiteHoleSum d w (n+2)=(d-w)+(d-2*w)+finiteHoleSum (d-2*w) w n := by
  have h1 := hole_shift (d-w) w (n+1)
  have h2 := hole_shift (d-2*w) w n
  have he : d-2*w+w=d-w := by ring
  rw [he,max_eq_right (sub_nonneg.mpr hwd)] at h2
  rw [sub_add_cancel,max_eq_right (show 0≤d-w by linarith),h2] at h1
  simpa [Nat.add_assoc,add_assoc] using h1

/-- If actual positive mass exceeds twice the comparison price, every
finite common-hole budget is strictly below twice one explicit truncation
at that same price. Strictness comes from e+t>2w. -/
theorem finite_hh_comparison {d e t w : ℝ}
    (hed : e≤d) (htw : t≤w) (hw : 0≤w) (hwd : w≤d/2)
    (hlarge : 2*w<e+t) (N k : ℕ) :
    d-t+finiteHoleSum d e N+finiteHoleSum (d-t) e k<
      2*finiteHoleSum d w (N+k+2) := by
  let v := d-2*w
  have hv : 0≤v := by dsimp [v]; linarith
  have hwe : w≤e := by linarith
  have hsmall : d-t<v+e := by dsimp [v]; linarith
  have hcut := hole_cutoff_mono hsmall.le e k
  have hshift := hole_shift_le hv e k
  have hfirst := absorb_first hed N
  have hhead : finiteHoleSum (d-e) e N≤finiteHoleSum (d-w) w N :=
    (hole_cutoff_mono (sub_le_sub_left hwe d) e N).trans
      (hole_step_antitone hwe (d-w) N)
  have htail := hole_step_antitone hwe v k
  have hshiftw : finiteHoleSum (d-w) w N≤v+finiteHoleSum v w N := by
    have h := hole_shift_le hv w N
    have he : v+w=d-w := by dsimp [v]; ring
    simpa only [he] using h
  have hN := hole_length_mono v w (show N≤N+k by omega)
  have hk := hole_length_mono v w (show k≤N+k by omega)
  have hdouble := hole_double_shift hw (show 2*w≤d by linarith) (N+k)
  change finiteHoleSum d w (N+k+2)=(d-w)+v+finiteHoleSum v w (N+k) at hdouble
  have hvdef : v=d-2*w := rfl
  linarith

/-- The full closed half-hole boundary is paid: all finite geometric
budgets are strictly less than 1, with arbitrary natural truncations. -/
theorem finite_hh_strict {d e t w : ℝ}
    (hed : e≤d) (htw : t≤w) (hw : 0≤w) (hwd : w≤d/2)
    (hlarge : 2*w<e+t)
    (hhalf : ∀ n : ℕ, finiteHoleSum d w n≤1/2) (N k : ℕ) :
    d-t+finiteHoleSum d e N+finiteHoleSum (d-t) e k<1 := by
  have h := finite_hh_comparison hed htw hw hwd hlarge N k
  have hh := hhalf (N+k+2)
  linarith

end Shortcut.W8EX.CoreJia.HalfHoleNumerics

