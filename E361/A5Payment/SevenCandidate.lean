module
public import A5Payment.SharpEnvelope
public import A5Payment.LargeStair
public import A5Payment.CRTCandidate

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract

theorem stair_seven_window {d : ℝ} (hd : 1/3≤d) (hdmax : d≤1/2) :
    stair 7 d=(3*d-1/2)/7 := by
  unfold stair
  norm_num [Finset.sum_range_succ]
  rw [max_eq_right (by linarith : 0≤d),max_eq_right (by linarith : 0≤d-1/6),
    max_eq_right (by linarith : 0≤d-1/3),max_eq_left (by linarith : d-1/2≤0),
    max_eq_left (by linarith : d-2/3≤0),max_eq_left (by linarith : d-5/6≤0)]
  ring

theorem stair_first_term {p : ℕ} (hp : 2≤p) {d : ℝ} (hd : 0≤d) : d/(p:ℝ)≤stair p d := by
  have hh := Finset.single_le_sum (s := Finset.range (p-1))
    (f := fun j : ℕ => max 0 (d-(j:ℝ)/(p-1:ℕ)))
    (fun _ _ => le_max_left _ _) (show 0∈Finset.range (p-1) by simp; omega)
  simp only [Nat.cast_zero,zero_div,sub_zero,max_eq_right hd] at hh
  exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg p)

private theorem candidate_with_seven {n r : ℕ} (h2 : ¬2∣n) (h5 : ¬5∣n)
    (h3 : 3∣n → 3∣r) {d E : ℝ} (hd : 0≤d) (hS : envelope d≤E)
    (hdiv : d/9≤E) (hlarge : ∀ p : ℕ, p.Prime → 11≤p → stair p d≤E) :
    cyclicCandidate n r d≤max E (stair 7 d) := by
  apply max_le (hS.trans (le_max_left _ _))
  apply csSup_le (s := cyclicValues n r d) ⟨0,Or.inl (Or.inl rfl)⟩
  rintro x ((rfl | ⟨k,hk,hkn,hkr,rfl⟩) | ⟨p,hp,hpn,hpr,rfl⟩)
  · exact (by positivity : (0:ℝ)≤d/9).trans (hdiv.trans (le_max_left _ _))
  · by_cases hk7 : k=7
    · subst k; exact (stair_first_term (by omega : 2≤7) hd).trans (le_max_right _ _)
    · have hk9 : 9≤k := by
        by_contra hn
        have hle : k≤8 := by omega
        interval_cases k
        · exact hkr (one_dvd r)
        · exact h2 hkn
        · exact hkr (h3 hkn)
        · exact h2 ((by decide : 2∣4).trans hkn)
        · exact h5 hkn
        · exact h2 ((by decide : 2∣6).trans hkn)
        · omega
        · exact h2 ((by decide : 2∣8).trans hkn)
      exact (div_le_div_of_nonneg_left hd (by norm_num : (0:ℝ)<9)
        (by exact_mod_cast hk9)).trans (hdiv.trans (le_max_left _ _))
  · by_cases hp7 : p=7
    · subst p; exact le_max_right _ _
    · have hp11 : 11≤p := by
        by_contra hn
        have hle : p≤10 := by omega
        interval_cases p
        · norm_num at hp
        · norm_num at hp
        · exact h2 hpn
        · exact hpr (h3 hpn)
        · norm_num at hp
        · exact h5 hpn
        · norm_num at hp
        · omega
        · norm_num at hp
        · norm_num at hp
        · norm_num at hp
      exact (hlarge p hp hp11).trans (le_max_left _ _)

theorem candidate_seven_left {n r : ℕ} (h2 : ¬2∣n) (h5 : ¬5∣n)
    (h3 : 3∣n → 3∣r) {d : ℝ} (hd : 0≤d) (hdmax : d≤3/8) :
    cyclicCandidate n r d≤max (1/12) (stair 7 d) := by
  exact candidate_with_seven h2 h5 h3 hd (envelope_left_plateau_upper hdmax)
    (by linarith) (fun _ _ hp11 => large_stair_left hp11 hdmax)

theorem candidate_seven_quarter {n r : ℕ} (h2 : ¬2∣n) (h5 : ¬5∣n)
    (h3 : 3∣n → 3∣r) {d : ℝ} (hd : 0≤d) (hdmax : d≤4/9) :
    cyclicCandidate n r d≤max (d/4) (stair 7 d) := by
  exact candidate_with_seven h2 h5 h3 hd (envelope_sharp_quarter (by simpa using hd) hdmax)
    (by linarith) (fun _ _ hp11 => large_stair_quarter hp11 hd hdmax)

theorem candidate_seven_upper {n r : ℕ} (h2 : ¬2∣n) (h5 : ¬5∣n)
    (h3 : 3∣n → 3∣r) {d : ℝ} (hd : 4/9≤d) (hdmax : d≤1/2) :
    cyclicCandidate n r d≤max (d-1/3) (stair 7 d) := by
  exact candidate_with_seven h2 h5 h3 (by linarith) (envelope_sharp_upper hd hdmax)
    (by linarith) (fun _ hp hp11 => large_stair_upper hp hp11 hd hdmax)

#print axioms candidate_seven_upper
end Erdos361.A5Payment
