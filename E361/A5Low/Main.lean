module
public import A5Low.SmallH
public import A5H.FiveOriginal
public import A5Payment.Arithmetic

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace Erdos361.A5Low
open Erdos361.Final Erdos361.W0Contract Erdos361.A5H Erdos361.A5Payment

theorem five_target_price {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 5)
    (η : ZMod n) {k : ℕ} (hk : 2≤k) (hk4 : k≤4)
    (hkn : k∣n*5) (hkt : ¬k∣((ZMod.chineseRemainder hcop).symm (η,4)).val)
    {d : ℝ} (hd : 0≤d) : d/k≤cyclicCandidate n η.val d := by
  have hkp : Nat.Coprime k 5 := by interval_cases k <;> decide
  have hdn : k∣n := hkp.dvd_of_dvd_mul_right hkn
  let ν := (ZMod.chineseRemainder hcop).symm (η,4)
  have he := congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply (η,4))
  have hn : (ν.val : ZMod n)=η := by simpa [ZMod.chineseRemainder,ν] using he
  have hres : ν.val%n=η.val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hn
  have hnη : ¬k∣η.val := by
    intro h
    apply hkt
    have hh : k∣ν.val := (Nat.dvd_mod_iff hdn).mp (by rw [hres];exact h)
    exact hh
  exact divisor_price_le_candidate hd (by omega) hdn hnη

/-- ALL original five-layer cyclic objects in the closed low window.
No inductive Upper/Core/PPU premise; no gcd, oddness, floor or period guard. -/
theorem low_window {n : ℕ} [NeZero n] (h5 : ¬5∣n)
    {η : ZMod n} {D : ℕ→ZMod n→Set ℝ} (hD : Layered 4 η D)
    {d : ℝ} (hd : 0≤d) (hthird : d≤1/3) :
    layerMass 4 D d≤max (stair 5 d) (cyclicCandidate n η.val d) := by
  have hcop : Nat.Coprime n 5 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr h5).symm
  letI : NeZero (n*5) := ⟨Nat.mul_ne_zero (NeZero.ne n) (by norm_num)⟩
  let ρ := (ZMod.chineseRemainder hcop).symm (η,4)
  let Ω := fiveCyclic hcop D
  have hΩ : TargetAdmissible Ω ρ := fiveCyclic_admissible hcop hD
  have hm : prefixMass Ω d=layerMass 4 D d := fiveCyclic_mass hcop D d
  rw [←hm]
  by_cases h2 : 2∣n*5 ∧ ¬2∣ρ.val
  · have hp := original_H_one hΩ hd (by linarith)
    have hc := five_target_price hcop η (by norm_num : 2≤2) (by norm_num) h2.1 h2.2 hd
    exact hp.trans (hc.trans (le_max_right _ _))
  have hc2 : 2∣n*5→2∣ρ.val := by tauto
  by_cases h3 : 3∣n*5 ∧ ¬3∣ρ.val
  · have hp := original_H_two_compatible (compat_two hc2) hΩ hd (by linarith)
    have hc := five_target_price hcop η (by norm_num : 2≤3) (by norm_num) h3.1 h3.2 hd
    exact hp.trans (hc.trans (le_max_right _ _))
  have hc3 : 3∣n*5→3∣ρ.val := by tauto
  by_cases h4 : 4∣n*5 ∧ ¬4∣ρ.val
  · have hp := original_H_three (compat_six hc2 hc3) hΩ hd (by linarith)
    have hc := five_target_price hcop η (by norm_num : 2≤4) (by norm_num) h4.1 h4.2 hd
    exact hp.trans (hc.trans (le_max_right _ _))
  have hc4 : 4∣n*5→4∣ρ.val := by tauto
  have h12 := compat_twelve hc2 hc3 hc4
  apply le_trans _ (le_max_left _ _)
  by_cases hquarter : d≤1/4
  · rw [stair_five_small hd hquarter]
    exact original_H_four h12 hΩ hd (by linarith)
  · have hdq : 1/4≤d := by linarith
    rw [stair_five_large hdq (by linarith)]
    have hp := original_low_closed h12 hΩ hdq hthird
    linarith

#print axioms low_window
#check low_window
end Erdos361.A5Low
