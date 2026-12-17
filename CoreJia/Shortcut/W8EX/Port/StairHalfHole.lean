module
-- W8EX port: verbatim copy of `CoreJia.StairHalfHole` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.HalfHoleNumerics
public import Shortcut.W8EX.Port.TriangleBounds
public import Erdos361Final.Statement

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! The original staircase pays the full half-hole threshold through the
closed cutoff 1/(ell-2). The argument covers every finite truncation and
uses the literal first two original staircase terms. -/
noncomputable section
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.StairHalfHole
open _root_.CoreJia
open SmallHoleBudget HalfHoleNumerics Erdos361.Final

private theorem integer_parabola (m r : ℕ) :
    (r:ℝ)*(2*(m:ℝ)+1-r)≤(m:ℝ)*((m:ℝ)+1) := by
  have hprod : 0≤((m:ℝ)-r)*((m:ℝ)+1-r) := by
    by_cases hr : r≤m
    · have hr' : (r:ℝ)≤m := by exact_mod_cast hr
      exact mul_nonneg (by linarith) (by linarith)
    · have hr' : (m:ℝ)+1≤r := by exact_mod_cast (show m+1≤r by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith

theorem quadratic_half_first {m : ℕ} {d b : ℝ} (hd : 0 ≤ d)
    (hmd : (m : ℝ) * d ≤ 1) (hprice : d ≤ ((m : ℝ) + 1) * b) (r : ℕ) :
    (r:ℝ)*d-(r:ℝ)*((r:ℝ)+1)*b/2≤1/2 := by
  have hden : 0<(m:ℝ)+1 := by positivity
  have hp := mul_le_mul_of_nonneg_left hprice
    (show 0≤(r:ℝ)*((r:ℝ)+1) by positivity)
  have hr := mul_le_mul_of_nonneg_right (integer_parabola m r) hd
  have hm := mul_le_mul_of_nonneg_right hmd hden.le
  have hscaled : ((m:ℝ)+1)*
      ((r:ℝ)*d-(r:ℝ)*((r:ℝ)+1)*b/2)≤((m:ℝ)+1)*(1/2) := by
    nlinarith only [hp,hr,hm]
  exact le_of_mul_le_mul_left hscaled hden

theorem quadratic_half_second {m : ℕ} (hm : 2 ≤ m) {d b : ℝ}
    (hlo : 1 ≤ (m : ℝ) * d) (hhi : ((m : ℝ) - 1) * d ≤ 1)
    (hprice : 2 * (m : ℝ) * d - 1 ≤ (m : ℝ) * ((m : ℝ) + 1) * b) (r : ℕ) :
    (r:ℝ)*d-(r:ℝ)*((r:ℝ)+1)*b/2≤1/2 := by
  have hm' : (2:ℝ)≤m := by exact_mod_cast hm
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg _
  have hfac : 0≤((m:ℝ)-r)*((m:ℝ)+r+1-2*(r:ℝ)*(m:ℝ)*d) := by
    by_cases hr : r<m
    · have hr' : (r:ℝ)≤(m:ℝ)-1 := by
        have h : (r:ℝ)+1≤m := by exact_mod_cast (show r+1≤m by omega)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hhi
        (show 0≤2*(r:ℝ)*(m:ℝ) by positivity)
      have hpos := mul_nonneg (show 0≤(m:ℝ)+1 by positivity)
        (show 0≤(m:ℝ)-1-r by linarith)
      have hscaled : 0≤((m:ℝ)-1)*((m:ℝ)+r+1-2*(r:ℝ)*(m:ℝ)*d) := by
        nlinarith only [hmul,hpos]
      have hin : 0≤(m:ℝ)+r+1-2*(r:ℝ)*(m:ℝ)*d :=
        nonneg_of_mul_nonneg_right hscaled (by linarith)
      exact mul_nonneg (by linarith) hin
    · by_cases he : r=m
      · simp only [he,sub_self,zero_mul,le_refl]
      · have hr' : (m:ℝ)+1≤r := by exact_mod_cast (show m+1≤r by omega)
        have hmul := mul_le_mul_of_nonneg_left hlo (show 0≤2*(r:ℝ) by positivity)
        apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
        nlinarith only [hmul,hr']
  have hp := mul_le_mul_of_nonneg_left hprice
    (show 0≤(r:ℝ)*((r:ℝ)+1) by positivity)
  have hden : 0<(m:ℝ)*((m:ℝ)+1) := by positivity
  have hscaled : ((m:ℝ)*((m:ℝ)+1))*
      ((r:ℝ)*d-(r:ℝ)*((r:ℝ)+1)*b/2)≤
      ((m:ℝ)*((m:ℝ)+1))*(1/2) := by
    nlinarith only [hfac,hp]
  exact le_of_mul_le_mul_left hscaled hden

theorem stair_first_price {ℓ : ℕ} (hℓ : 2≤ℓ) {d : ℝ} (hd : 0≤d) :
    d≤(ℓ:ℝ)*stair ℓ d := by
  have hℓ0 : (0:ℝ)<ℓ := by exact_mod_cast (show 0<ℓ by omega)
  have h := Finset.single_le_sum
    (f:=fun j : ℕ => max 0 (d-(j:ℝ)/(ℓ-1:ℕ)))
    (fun _ _ => le_max_left _ _)
    (Finset.mem_range.mpr (show 0<ℓ-1 by omega))
  simp only [Nat.cast_zero,zero_div,sub_zero,max_eq_right hd] at h
  have he : (ℓ:ℝ)*stair ℓ d=
      ∑ j ∈ Finset.range (ℓ-1), max 0 (d-(j:ℝ)/(ℓ-1:ℕ)) := by
    unfold stair
    field_simp
  rw [he]
  exact h

theorem stair_second_price {ℓ : ℕ} (hℓ : 3≤ℓ) (d : ℝ) :
    2*d-1/(ℓ-1:ℕ)≤(ℓ:ℝ)*stair ℓ d := by
  have hℓ0 : (0:ℝ)<ℓ := by exact_mod_cast (show 0<ℓ by omega)
  have hsmall : (∑ j ∈ Finset.range 2, (d-(j:ℝ)/(ℓ-1:ℕ)))≤
      ∑ j ∈ Finset.range 2, max 0 (d-(j:ℝ)/(ℓ-1:ℕ)) :=
    Finset.sum_le_sum (fun _ _ => le_max_right _ _)
  have hsub : (∑ j ∈ Finset.range 2, max 0 (d-(j:ℝ)/(ℓ-1:ℕ)))≤
      ∑ j ∈ Finset.range (ℓ-1), max 0 (d-(j:ℝ)/(ℓ-1:ℕ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => le_max_left _ _)
  have he : (ℓ:ℝ)*stair ℓ d=
      ∑ j ∈ Finset.range (ℓ-1), max 0 (d-(j:ℝ)/(ℓ-1:ℕ)) := by
    unfold stair
    field_simp
  rw [he]
  have h := hsmall.trans hsub
  simpa [Finset.sum_range_succ,two_mul] using h

/-- Every original staircase through the exact next-to-top reciprocal
window satisfies the full half-hole condition, including all seams. -/
theorem stair_half_hole {ℓ : ℕ} (hℓ : 3≤ℓ) {d : ℝ} (hd : 0≤d)
    (hwindow : d≤1/(ℓ-2:ℕ)) (n : ℕ) :
    finiteHoleSum d (stair ℓ d) n≤1/2 := by
  let m := ℓ-1
  have hm : 2≤m := by dsimp [m]; omega
  have hmcast : (m:ℝ)+1=ℓ := by
    dsimp [m]
    norm_cast
    omega
  have hmsub : (m:ℝ)-1=(ℓ-2:ℕ) := by
    have he : m-1=ℓ-2 := by dsimp [m]; omega
    rw [← he,Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  obtain ⟨r,_,he,_⟩ := TriangleBounds.exists_positive_cut (stair_nonneg ℓ d) n
  rw [he]
  by_cases hsmall : (m:ℝ)*d≤1
  · apply quadratic_half_first hd hsmall
    rw [hmcast]
    exact stair_first_price (by omega) hd
  · apply quadratic_half_second hm (le_of_not_ge hsmall)
    · have hden : (0:ℝ)<(ℓ-2:ℕ) := by exact_mod_cast (show 0<ℓ-2 by omega)
      have h := (le_div_iff₀ hden).mp hwindow
      rw [hmsub]
      nlinarith
    · have h := mul_le_mul_of_nonneg_left (stair_second_price hℓ d) hm0.le
      change (m:ℝ)*(2*d-1/(m:ℝ))≤(m:ℝ)*((ℓ:ℝ)*stair ℓ d) at h
      rw [← hmcast] at h
      have he' : (m:ℝ)*(1/(m:ℝ))=1 := by field_simp
      nlinarith

theorem half_hole_of_stair_le {ℓ : ℕ} (hℓ : 3≤ℓ) {d w : ℝ}
    (hd : 0≤d) (hwindow : d≤1/(ℓ-2:ℕ)) (hprice : stair ℓ d≤w) (n : ℕ) :
    finiteHoleSum d w n≤1/2 :=
  (hole_step_antitone hprice d n).trans (stair_half_hole hℓ hd hwindow n)

end Shortcut.W8EX.CoreJia.StairHalfHole

