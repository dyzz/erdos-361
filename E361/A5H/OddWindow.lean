module
public import A5H.HugoTwo
public import A5H.FiveOriginal
public import A5Payment.OddWindowSeven

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5H
open Erdos361.Final Erdos361.W0Contract Erdos361.A5Payment

/-- Active 3 pays its literal original price, through the same full-axis
five-layer object and the independently proved old H2 outlet. -/
theorem active_three_window {n : ℕ} [NeZero n] (hodd : ¬2∣n) (h5 : ¬5∣n)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (hn3 : 3∣n) (hη3 : ¬3∣η.val) {d : ℝ} (hd : 0≤d) (hdhalf : d<1/2) :
    layerMass 4 D d≤max (stair 5 d) (cyclicCandidate n η.val d) := by
  have hcop : Nat.Coprime n 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr h5).symm
  have hoddq : ¬2∣n*5 := by
    intro hh
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).mp hh with hh | hh
    · exact hodd hh
    · norm_num at hh
  have hH := original_H_two hoddq (fiveCyclic_admissible hcop hD) hd hdhalf
  rw [fiveCyclic_mass] at hH
  exact hH.trans (active_three_price hd hn3 hη3)

/-- The entire odd companion window. Only the ORIGINAL smaller-modulus
induction input survives; no H, U, Lev, Kneser, Core7 or ST7 premise. -/
theorem odd_window {n : ℕ} [NeZero n] (hodd : ¬2∣n) (h5 : ¬5∣n)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 1/3≤d) (hdmax : d≤13/28) :
    layerMass 4 D d≤max (stair 5 d) (cyclicCandidate n η.val d) := by
  by_cases h3 : 3∣n → 3∣η.val
  · exact (odd_window_three_inactive hodd h5 h3 hD ih hd hdmax).trans (le_max_left _ _)
  · have hn3 : 3∣n := by tauto
    have hη3 : ¬3∣η.val := by tauto
    exact active_three_window hodd h5 hD hn3 hη3 (by linarith) (by linarith)

#print axioms active_three_window
#print axioms odd_window
end Erdos361.A5H
