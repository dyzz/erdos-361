module
public import A5Payment.StairThird
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.Final

theorem stair_count {p : ℕ} (hp : 2≤p) {d : ℝ} (hd : 0≤d) (hdmax : d≤1) :
    let m := p-1
    let K := Nat.ceil ((m:ℝ)*d)
    stair p d=((K:ℝ)*d-(K:ℝ)*((K:ℝ)-1)/(2*(m:ℝ)))/(p:ℝ) := by
  dsimp only
  let m := p-1
  let K := Nat.ceil ((m:ℝ)*d)
  have hm : (0:ℝ)<m := by dsimp [m]; exact_mod_cast (show 0<p-1 by omega)
  have hKm : K≤m := Nat.ceil_le.mpr (by nlinarith)
  have hhead : (∑ j ∈ Finset.range K,max 0 (d-(j:ℝ)/(m:ℝ)))=
      (K:ℝ)*d-(K:ℝ)*((K:ℝ)-1)/(2*(m:ℝ)) := by
    have hh (j : ℕ) (hj : j∈Finset.range K) : max 0 (d-(j:ℝ)/(m:ℝ))=d-(j:ℝ)/(m:ℝ) := by
      apply max_eq_right
      have hlt : (j:ℝ)<(m:ℝ)*d := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
      rw [sub_nonneg,div_le_iff₀ hm]
      linarith
    rw [Finset.sum_congr rfl hh,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_div,real_range_sum]
    ring
  have hsum : (∑ j ∈ Finset.range m,max 0 (d-(j:ℝ)/(m:ℝ)))=
      ∑ j ∈ Finset.range K,max 0 (d-(j:ℝ)/(m:ℝ)) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hKm)
    intro j _ hj
    have hKj : K≤j := by simpa using hj
    have hmd : (m:ℝ)*d≤(j:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hKj)
    apply max_eq_left
    rw [sub_nonpos,le_div_iff₀ hm]
    linarith
  change (∑ j ∈ Finset.range m,max 0 (d-(j:ℝ)/(m:ℝ)))/(p:ℝ)=_
  rw [hsum,hhead]

theorem stair_parabola {p : ℕ} (hp : 2≤p) {d : ℝ} (hd : 0≤d) (hdmax : d≤1) :
    stair p d≤(((p-1:ℕ):ℝ)*d+1/2)^2/(2*((p-1:ℕ):ℝ)*(p:ℝ)) := by
  let m := p-1
  let K := Nat.ceil ((m:ℝ)*d)
  have hm : (0:ℝ)<m := by dsimp [m]; exact_mod_cast (show 0<p-1 by omega)
  have hpR : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hsmall : (K:ℝ)*d-(K:ℝ)*((K:ℝ)-1)/(2*(m:ℝ))≤((m:ℝ)*d+1/2)^2/(2*(m:ℝ)) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*(m:ℝ))).mpr
    have he : ((K:ℝ)*d-(K:ℝ)*((K:ℝ)-1)/(2*(m:ℝ)))*(2*(m:ℝ))=
        2*(m:ℝ)*(K:ℝ)*d-(K:ℝ)*((K:ℝ)-1) := by field_simp <;> ring
    rw [he]
    nlinarith [sq_nonneg ((K:ℝ)-(m:ℝ)*d-1/2)]
  have hh := div_le_div_of_nonneg_right hsmall hpR.le
  rw [stair_count hp hd hdmax]
  convert hh using 1 <;> dsimp [m,K] <;> ring

theorem stair_large_left {p : ℕ} (hp : 11≤p) : stair p (3/8)≤1/12 := by
  have hh := stair_parabola (by omega : 2≤p) (d := (3:ℝ)/8) (by norm_num) (by norm_num)
  apply hh.trans
  have hm : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by exact_mod_cast (Nat.cast_sub (by omega : 1≤p))
  rw [hm]
  have hpR : (11:ℝ)≤p := by exact_mod_cast hp
  rw [div_le_iff₀ (by exact mul_pos (by linarith) (by linarith) : (0:ℝ)<2*((p:ℝ)-1)*(p:ℝ))]
  nlinarith [sq_nonneg ((p:ℝ)-11)]

theorem stair_large_four_ninth {p : ℕ} (hp : 11≤p) : stair p (4/9)≤1/9 := by
  by_cases he : p=11
  · subst p
    norm_num [stair,Finset.sum_range_succ]
  · have hp12 : 12≤p := by omega
    have hh := stair_parabola (by omega : 2≤p) (d := (4:ℝ)/9) (by norm_num) (by norm_num)
    apply hh.trans
    have hm : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by exact_mod_cast (Nat.cast_sub (by omega : 1≤p))
    rw [hm]
    have hpR : (12:ℝ)≤p := by exact_mod_cast hp12
    rw [div_le_iff₀ (by exact mul_pos (by linarith) (by linarith) : (0:ℝ)<2*((p:ℝ)-1)*(p:ℝ))]
    nlinarith [sq_nonneg ((p:ℝ)-12)]

#print axioms stair_parabola
#print axioms stair_large_left
#print axioms stair_large_four_ninth
end Erdos361.A5Payment
