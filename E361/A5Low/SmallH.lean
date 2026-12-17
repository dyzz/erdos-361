module
public import A5Low.ModelLow

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Erdos361.A5Low
open Erdos361.Final Erdos361.W0Contract Erdos361.A5H

theorem original_H_closed {q M h : ℕ} [NeZero q] (hM : 0<M) (hh : 0<h)
    (hU : ∀ (K : AddSubmonoid ℕ) {N u : ℕ}, N∉K→M∣N→h*u≤N→
      (h+1)*((Finset.Icc 1 u).filter (fun k=>k∈K)).card≤u+(h-1))
    {ρ : ZMod q} (hc : Nat.gcd q M∣ρ.val)
    {Ω : ZMod q→Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {d : ℝ} (hd : 0≤d) (hle : (h:ℝ)*d≤1) :
    prefixMass Ω d≤d/(h+1) := by
  have hhr : (0:ℝ)<h := by exact_mod_cast hh
  by_cases ht : (h:ℝ)*d<1
  · exact original_H_strict hM hh hU hc hΩ hd ht
  · have he : d=1/(h:ℝ) := by apply (eq_div_iff hhr.ne').mpr;nlinarith
    rw [he]
    have ht := prefix_closed_endpoint (fun g=>(hΩ.closed g).measurableSet)
      (a:=0) (b:=1/(h:ℝ)) (s:=1/((h:ℝ)+1)) (c:=0)
      (by norm_num) (by positivity) (by positivity)
      (fun t ha hb=>by
        have hb' : (h:ℝ)*t<1 := by have := (lt_div_iff₀ hhr).mp hb;nlinarith
        have hp := original_H_strict hM hh hU hc hΩ ha hb'
        simpa [div_eq_mul_inv,mul_comm] using hp)
    simpa [div_eq_mul_inv,mul_comm] using ht

theorem compat_two {q r : ℕ} [NeZero q] (h2 : 2∣q→2∣r) : Nat.gcd q 2∣r := by
  have hpos := Nat.gcd_pos_of_pos_left 2 (NeZero.pos q)
  have hd := Nat.gcd_dvd_right q 2
  have hq := Nat.gcd_dvd_left q 2
  have hb : Nat.gcd q 2≤2 := Nat.le_of_dvd (by norm_num) hd
  generalize Nat.gcd q 2=g at *
  interval_cases g <;> norm_num at * <;> tauto

theorem compat_six {q r : ℕ} [NeZero q] (h2 : 2∣q→2∣r)
    (h3 : 3∣q→3∣r) : Nat.gcd q 6∣r := by
  have hpos := Nat.gcd_pos_of_pos_left 6 (NeZero.pos q)
  have hd := Nat.gcd_dvd_right q 6
  have hq := Nat.gcd_dvd_left q 6
  have hb : Nat.gcd q 6≤6 := Nat.le_of_dvd (by norm_num) hd
  generalize Nat.gcd q 6=g at *
  interval_cases g <;> norm_num at *
  · exact h2 hq
  · exact h3 hq
  · have ha := h2 ((by norm_num : 2∣6).trans hq)
    have hb := h3 ((by norm_num : 3∣6).trans hq)
    norm_num [Nat.lcm] at *
    have ht := Nat.lcm_dvd ha hb
    norm_num [Nat.lcm] at ht
    exact ht

theorem compat_twelve {q r : ℕ} [NeZero q] (h2 : 2∣q→2∣r)
    (h3 : 3∣q→3∣r) (h4 : 4∣q→4∣r) : Nat.gcd q 12∣r := by
  have hpos := Nat.gcd_pos_of_pos_left 12 (NeZero.pos q)
  have hd := Nat.gcd_dvd_right q 12
  have hq := Nat.gcd_dvd_left q 12
  have hb : Nat.gcd q 12≤12 := Nat.le_of_dvd (by norm_num) hd
  generalize Nat.gcd q 12=g at *
  interval_cases g <;> norm_num at *
  · exact h2 hq
  · exact h3 hq
  · exact h4 hq
  · have ha := h2 ((by norm_num : 2∣6).trans hq)
    have hb := h3 ((by norm_num : 3∣6).trans hq)
    norm_num [Nat.lcm] at *
    have ht := Nat.lcm_dvd ha hb
    norm_num [Nat.lcm] at ht
    exact ht
  · have ha := h4 ((by norm_num : 4∣12).trans hq)
    have hb := h3 ((by norm_num : 3∣12).trans hq)
    norm_num [Nat.lcm] at *
    have ht := Nat.lcm_dvd ha hb
    norm_num [Nat.lcm] at ht
    exact ht

theorem original_H_one {q : ℕ} [NeZero q] {ρ : ZMod q}
    {Ω : ZMod q→Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {d : ℝ} (hd : 0≤d) (hle : d≤1) : prefixMass Ω d≤d/2 := by
  have ht := original_H_closed (M:=1) (h:=1) (by norm_num) (by norm_num)
    (fun K N u hn _ hb=>by
      have ht:=missing_half_density K hn (show u≤N by simpa using hb)
      simpa using ht) (by simp) hΩ hd (by simpa using hle)
  norm_num at ht
  exact ht

theorem original_H_two_compatible {q : ℕ} [NeZero q] {ρ : ZMod q}
    (hc : Nat.gcd q 2∣ρ.val) {Ω : ZMod q→Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {d : ℝ} (hd : 0≤d) (hle : 2*d≤1) : prefixMass Ω d≤d/3 := by
  have ht := original_H_closed (M:=2) (h:=2) (by norm_num) (by norm_num)
    (fun K _ _ hn hM hb=>by simpa using integer_U_two K hn hM hb) hc hΩ hd hle
  norm_num at ht
  exact ht

theorem original_H_three {q : ℕ} [NeZero q] {ρ : ZMod q}
    (hc : Nat.gcd q 6∣ρ.val) {Ω : ZMod q→Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {d : ℝ} (hd : 0≤d) (hle : 3*d≤1) : prefixMass Ω d≤d/4 := by
  have ht := original_H_closed (M:=6) (h:=3) (by norm_num) (by norm_num)
    (fun K _ _ hn hM hb=>by simpa using integer_U_three K hn hM hb) hc hΩ hd hle
  norm_num at ht
  exact ht

theorem original_H_four {q : ℕ} [NeZero q] {ρ : ZMod q}
    (hc : Nat.gcd q 12∣ρ.val) {Ω : ZMod q→Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {d : ℝ} (hd : 0≤d) (hle : 4*d≤1) : prefixMass Ω d≤d/5 := by
  have ht := original_H_closed (M:=12) (h:=4) (by norm_num) (by norm_num)
    (fun K _ _ hn hM hb=>by simpa using integer_U_four K hn hM hb) hc hΩ hd hle
  norm_num at ht
  exact ht

#print axioms original_H_four
end Erdos361.A5Low
