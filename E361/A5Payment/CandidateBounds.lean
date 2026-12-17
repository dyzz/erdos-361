module
public import A5Payment.ScalarThird
public import A5Payment.StairThird

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract

theorem candidate_half (q r : ℕ) {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) :
    cyclicCandidate q r d≤d/2 := by
  apply max_le (le_trans (envelope_third hd hdmax) (by linarith))
  apply csSup_le (s := cyclicValues q r d) ⟨0,Or.inl (Or.inl rfl)⟩
  rintro x ((rfl | ⟨k,hk,_hkq,hkr,rfl⟩) | ⟨p,hp,_hpq,_hpr,rfl⟩)
  · positivity
  · have hk1 : k≠1 := by intro he; subst k; exact hkr (one_dvd r)
    apply div_le_div_of_nonneg_left hd (by norm_num)
    exact_mod_cast (show 2≤k by omega)
  · by_cases he : p=2
    · subst p
      simp only [stair,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
        Nat.reduceSub,Nat.cast_ofNat,Nat.cast_zero,zero_div,sub_zero]
      rw [max_eq_right hd]
    · have hh := stair_odd_third hp he hd hdmax
      linarith

theorem candidate_odd_third (q r : ℕ) (hodd : ¬2∣q)
    {d : ℝ} (hd : 0≤d) (hdmax : d≤1/2) : cyclicCandidate q r d≤d/3 := by
  apply max_le (envelope_third hd hdmax)
  apply csSup_le (s := cyclicValues q r d) ⟨0,Or.inl (Or.inl rfl)⟩
  rintro x ((rfl | ⟨k,hk,hkq,hkr,rfl⟩) | ⟨p,hp,hpq,_hpr,rfl⟩)
  · positivity
  · have hk1 : k≠1 := by intro he; subst k; exact hkr (one_dvd r)
    have hk2 : k≠2 := by intro he; exact hodd (he ▸ hkq)
    apply div_le_div_of_nonneg_left hd (by norm_num)
    exact_mod_cast (show 3≤k by omega)
  · exact stair_odd_third hp (fun he => hodd (he ▸ hpq)) hd hdmax

#print axioms candidate_half
#print axioms candidate_odd_third
end Erdos361.A5Payment
