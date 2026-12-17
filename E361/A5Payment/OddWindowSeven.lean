module
public import A5Payment.SharpEnvelope
public import A5Payment.LargeStair
public import A5Payment.CRTCandidate
public import A5Payment.TwoReceivers
public import A5Payment.MiddleOnset
public import A5Payment.HalfDensity
public import A5Payment.SevenCandidate

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract

private theorem high_seven_arithmetic {d x a₁ a₂ a₃ a₄ C E : ℝ}
    (hd : 4/9≤d) (hdmax : d≤13/28) (hx : x<d/2)
    (hn3 : a₃≤a₂) (hn4 : a₄≤a₂)
    (hC : C≤(3*d-1/2)/7) (hE : E≤(3*d-1/2)/7)
    (hrecv : a₁+a₂≤2*C) (hfour : x+2*a₂+a₄≤4*E)
    (htop : d/3<x → a₄≤max 0 (6*(d-x)-d-1)) :
    (x+a₁+a₂+a₃+a₄)/5≤stair 5 d := by
  rw [stair_five_large (by linarith only [hd]) (by linarith only [hdmax])]
  have hj := (joint_rows hn3 hn4 hrecv hfour).1
  by_cases hx3 : x≤d/3
  · linarith only [hC, hE, hdmax, hfour, hn3, hn4, hrecv, hx]
  · have hz := htop (lt_of_not_ge hx3)
    by_cases hZ : 6*(d-x)-d-1≤0
    · rw [max_eq_left hZ] at hz
      linarith only [hC, hE, hZ, hd, hfour, hn3, hrecv, hx, hz]
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hZ))] at hz
      have hdec : x+a₁+a₂+a₃+a₄≤d/3+2*C+8*E/3-(d-x)/3 := by linarith only [hfour, hn3, hn4, hrecv]
      have hinc : x+a₁+a₂+a₃+a₄≤2*C+2*E-1/2+5*(d-x)/2 := by linarith only [hfour, hn3, hrecv, hz]
      have hh := crossing_lines hdec hinc
      linarith only [hC, hE, hdmax, hfour, hn3, hn4, hrecv, hx, hx3]

/-- The whole continuous window with NO guard on the prime 7, at any exponent.
Keeping its literal price pays this branch directly, removing the inherited
Core7/ST7 dependencies. Only active 3 remains outside this theorem's scope. -/
theorem odd_window_three_inactive {n : ℕ} [NeZero n] (h2 : ¬2∣n) (h5 : ¬5∣n)
    {η : ZMod n} (h3 : 3∣n → 3∣η.val)
    {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 1/3≤d) (hdmax : d≤13/28) :
    layerMass 4 D d≤stair 5 d := by
  have hd0 : 0<d := by linarith only [hd]
  have hdhalf : d≤1/2 := by linarith only [hd0, hdmax]
  by_cases hhalf : d/2≤prefixMass (D 0) d
  · exact odd_half_density h2 hD ih hd0 hdhalf hhalf
  · have hx : prefixMass (D 0) d<d/2 := lt_of_not_ge hhalf
    have hcop2 : Nat.Coprime n 2 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 2)).mpr h2).symm
    have hcop : Nat.Coprime n 4 := by simpa using hcop2.pow_right 2
    have hrecv := two_receiver_budget hD ih hd0 hdhalf
    have hfour := four_original_budget hcop hD ih hd0 hdhalf
    have hn3 := prefixMass_layer_mono hD (by omega : 2≤3) (by omega) d
    have hn4 := prefixMass_layer_mono hD (by omega : 2≤4) (by omega) d
    have hj := (joint_rows hn3 hn4 hrecv hfour).1
    have hp7 := stair_seven_window hd hdhalf
    have hresult : (prefixMass (D 0) d+prefixMass (D 1) d+prefixMass (D 2) d+
        prefixMass (D 3) d+prefixMass (D 4) d)/5≤stair 5 d := by
      by_cases hleft : d≤3/8
      · have hC := candidate_seven_left h2 h5 h3 hd0.le hleft
        have hCb : cyclicCandidate n η.val d≤max (1/12) ((3*d-1/2)/7) := by simpa [hp7] using hC
        have hCd4 : cyclicCandidate n η.val d≤d/4 :=
          hCb.trans (max_le (by linarith only [hd]) (by linarith only [hdmax, hleft]))
        have hEd4 : max (cyclicCandidate n η.val d) (d/4)≤d/4 := max_le hCd4 le_rfl
        by_cases hdcut : d≤5/14
        · have hC12 : cyclicCandidate n η.val d≤1/12 :=
            hCb.trans (max_le le_rfl (by linarith only [hd0, hdcut]))
          have htail := first_income_tail hD d
          rw [max_eq_right (by linarith only [hd] : 0≤d-1/3)] at htail
          have hincome := receiver_income_le hD ih hd0 hdhalf true
          have h1 : prefixMass (D 1) d≤cyclicCandidate n η.val d+(d-1/3) := by linarith
          exact left_window_arithmetic hd hleft hn3 hfour h1 hC12 hEd4
        · have hCpay : cyclicCandidate n η.val d≤7*d/12-1/8 :=
            hCb.trans (max_le (by linarith only [hdcut]) (by linarith only [hdcut, hleft]))
          rw [stair_five_large (by linarith only [hdcut, hleft]) hdhalf]
          linarith
      · have hmidlo : 3/8≤d := le_of_lt (lt_of_not_ge hleft)
        by_cases hmiddle : d≤4/9
        · have hC := candidate_seven_quarter h2 h5 h3 hd0.le hmiddle
          rw [hp7] at hC
          by_cases hdcut : d≤2/5
          · have hCd4 : cyclicCandidate n η.val d≤d/4 := hC.trans (max_le le_rfl (by linarith only [hdcut]))
            have hEd4 : max (cyclicCandidate n η.val d) (d/4)≤d/4 := max_le hCd4 le_rfl
            exact middle_window_arithmetic hmidlo hmiddle hx hn3 hn4 hrecv hfour hCd4 hEd4
          · have hC7 : cyclicCandidate n η.val d≤(3*d-1/2)/7 := hC.trans (max_le (by linarith only [hdcut]) le_rfl)
            have hE7 : max (cyclicCandidate n η.val d) (d/4)≤(3*d-1/2)/7 := max_le hC7 (by linarith only [hdcut])
            rw [stair_five_large (by linarith only [hdcut, hmiddle]) hdhalf]
            linarith
        · have huplo : 4/9≤d := le_of_lt (lt_of_not_ge hmiddle)
          have hC := candidate_seven_upper h2 h5 h3 huplo hdhalf
          rw [hp7] at hC
          by_cases hprice : (3*d-1/2)/7≤d-1/3
          · have hCM := hC.trans (max_le le_rfl hprice)
            have hEM : max (cyclicCandidate n η.val d) (d/4)≤d-1/3 := max_le hCM (by linarith only [hmiddle])
            exact high_window_arithmetic huplo hdmax hx hn3 hn4 hCM hEM hrecv hfour
              (fun hxlo => odd_middle_top_capacity h2 hD ih hd0 hdhalf hxlo hx)
          · have hC7 := hC.trans (max_le (le_of_lt (lt_of_not_ge hprice)) le_rfl)
            have hE7 : max (cyclicCandidate n η.val d) (d/4)≤(3*d-1/2)/7 := max_le hC7 (by linarith only [hmiddle, hprice])
            exact high_seven_arithmetic huplo hdmax hx hn3 hn4 hC7 hE7 hrecv hfour
              (fun hxlo => odd_middle_top_capacity h2 hD ih hd0 hdhalf hxlo hx)
    simpa [layerMass,Finset.sum_range_succ,add_assoc] using hresult

#print axioms odd_window_three_inactive
end Erdos361.A5Payment
