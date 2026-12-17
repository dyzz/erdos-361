module
public import A5Payment.StairQuadratic

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.Final

theorem stair_mono (p : ℕ) {d s : ℝ} (hds : d≤s) : stair p d≤stair p s := by
  unfold stair
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  apply Finset.sum_le_sum
  intro j _
  exact max_le_max_left _ (by linarith)

theorem stair_at_zero (p : ℕ) : stair p 0=0 := by
  unfold stair
  have hh : ∑ j ∈ Finset.range (p-1),max 0 ((0:ℝ)-(j:ℝ)/(p-1:ℕ))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply max_eq_left
    have hn : (0:ℝ)≤(j:ℝ)/(p-1:ℕ) := by positivity
    linarith
  rw [hh,zero_div]

theorem stair_convex (p : ℕ) {u v a b : ℝ} (hu : 0≤u) (hv : 0≤v) (huv : u+v=1) :
    stair p (u*a+v*b)≤u*stair p a+v*stair p b := by
  have hterm (j : ℕ) : max 0 (u*a+v*b-(j:ℝ)/(p-1:ℕ))≤
      u*max 0 (a-(j:ℝ)/(p-1:ℕ))+v*max 0 (b-(j:ℝ)/(p-1:ℕ)) := by
    apply max_le
    · exact add_nonneg (mul_nonneg hu (le_max_left _ _)) (mul_nonneg hv (le_max_left _ _))
    · have ha := mul_le_mul_of_nonneg_left (le_max_right 0 (a-(j:ℝ)/(p-1:ℕ))) hu
      have hb := mul_le_mul_of_nonneg_left (le_max_right 0 (b-(j:ℝ)/(p-1:ℕ))) hv
      nlinarith [congrArg (fun x : ℝ => x*((j:ℝ)/(p-1:ℕ))) huv]
  have hh := Finset.sum_le_sum (fun j (_ : j∈Finset.range (p-1)) => hterm j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hh
  have hn := div_le_div_of_nonneg_right hh (Nat.cast_nonneg p)
  unfold stair
  convert hn using 1 <;> ring

theorem large_stair_left {p : ℕ} (hp : 11≤p) {d : ℝ} (hd : d≤3/8) :
    stair p d≤1/12 := (stair_mono p hd).trans (stair_large_left hp)

theorem large_stair_quarter {p : ℕ} (hp : 11≤p) {d : ℝ}
    (hd : 0≤d) (hdmax : d≤4/9) : stair p d≤d/4 := by
  have hu : 0≤1-9*d/4 := by linarith
  have hv : 0≤9*d/4 := by positivity
  have hh := stair_convex p hu hv (by ring : 1-9*d/4+9*d/4=1) (a := 0) (b := 4/9)
  have he : (1-9*d/4)*0+(9*d/4)*(4/9)=d := by ring
  rw [he,stair_at_zero,mul_zero,zero_add] at hh
  have hb := mul_le_mul_of_nonneg_left (stair_large_four_ninth hp) hv
  linarith

theorem large_stair_upper {p : ℕ} (hp : p.Prime) (hp11 : 11≤p) {d : ℝ}
    (hd : 4/9≤d) (hdmax : d≤1/2) : stair p d≤d-1/3 := by
  have hu : 0≤9-18*d := by linarith
  have hv : 0≤18*d-8 := by linarith
  have hh := stair_convex p hu hv (by ring : 9-18*d+(18*d-8)=1) (a := 4/9) (b := 1/2)
  have he : (9-18*d)*(4/9)+(18*d-8)*(1/2)=d := by ring
  rw [he] at hh
  have hhalf : stair p (1/2)≤1/6 := by
    convert stair_odd_third hp (by omega) (d := 1/2) (by norm_num) le_rfl using 1 <;> norm_num
  have ha := mul_le_mul_of_nonneg_left (stair_large_four_ninth hp11) hu
  have hb := mul_le_mul_of_nonneg_left hhalf hv
  linarith

#print axioms large_stair_quarter
#print axioms large_stair_upper
end Erdos361.A5Payment
