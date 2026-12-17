module
public import LocalPayment.Budget

@[expose] public section


noncomputable section
namespace Erdos361.LocalStability
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}
set_option maxHeartbeats 0

/-- Γ8 joint payment: a shared right hole is never charged twice. -/
theorem gamma8_payment (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0)
    (hsmall : hole Ω (1/9) (1/8)≤1/5544) :
    prefixMass Ω (23/60)≤1/12-
      (hole Ω (1/9) (1/8)+hole Ω (2/9) (1/4)+hole Ω (1/3) (3/8))/2 := by
  let h : ℝ := hole Ω (1/9) (1/8)
  have hn : 0≤h := hole_nonneg (by norm_num : (1/9:ℝ)≤(1/8))
  have hh : h≤1/5544 := hsmall
  have hd : hole Ω (1/9) (1/8)<((1/8)-(1/9))/4 := by change h<_ ; linarith
  have hb : band Ω (1/9) (1/8)=(1/8)-(1/9)-h := by dsimp [h,hole]; ring
  have hearly : prefixMass Ω ((1/9)-8*h)=0 := prefix_zero hΩ (by norm_num <;> linarith only [hn,hh]) (by
    intro g t ht htu
    exact dense_early hΩ (l := (1/9)) (r := (1/8)) (by norm_num) (by norm_num) hd 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> linarith only [hn,hh]) ht htu g)
  have gap1 : band Ω (1/8+7*h) (2/9-7*h)=0 := slice_zero hΩ (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by
    intro g t ht ht'
    exact dense_gap hΩ (l := (1/9)) (r := (1/8)) (by norm_num) (by norm_num) hd 7
      (by norm_num) (by change 1-7*((1/8)-h)≤t; linarith)
      (by change t≤1-7*((1/9)+h); linarith) g)
  have gap2 : band Ω (1/4+6*h) (1/3-6*h)=0 := slice_zero hΩ (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by
    intro g t ht ht'
    exact dense_gap hΩ (l := (1/9)) (r := (1/8)) (by norm_num) (by norm_num) hd 6
      (by norm_num) (by change 1-6*((1/8)-h)≤t; linarith)
      (by change t≤1-6*((1/9)+h); linarith) g)
  have gap3 : band Ω (3/8+5*h) (23/60)=0 := slice_zero hΩ (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by
    intro g t ht ht'
    exact dense_gap hΩ (l := (1/9)) (r := (1/8)) (by norm_num) (by norm_num) hd 5
      (by norm_num) (by change 1-5*((1/8)-h)≤t; linarith)
      (by change t≤1-5*((1/9)+h); linarith) g)
  have w2L := word_hole hΩ hz (x := (2/9-7*h)) (y := (2/9)) (u := (1/9)) (v := (1/9+28*h))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 4 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have w1R := word_hole hΩ hz (x := (1/8)) (y := (1/8+7*h)) (u := (1/8-49*h)) (v := (1/8))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 7 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have w1L := word_hole hΩ hz (x := (1/9-8*h)) (y := (1/9)) (u := (2/9)) (v := (2/9+56*h))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 7 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have w2R := word_hole hΩ hz (x := (1/4)) (y := (1/4+6*h)) (u := (1/4-18*h)) (v := (1/4))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 3 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have w3R := word_hole hΩ hz (x := (3/8)) (y := (3/8+5*h)) (u := (1/4-18*h)) (v := (1/4))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 2 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have w3L := word_hole hΩ hz (x := (1/3-6*h)) (y := (1/3)) (u := (1/3)) (v := (1/3+12*h))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 2 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have e0 : 0≤band Ω (1/9-8*h) (1/9) := sub_nonneg.mpr (prefixMass_mono Ω (by norm_num <;> linarith only [hn,hh]))
  have e1 : 0≤band Ω (1/8) (1/8+7*h) := sub_nonneg.mpr (prefixMass_mono Ω (by norm_num <;> linarith only [hn,hh]))
  have e2 : 0≤band Ω (2/9-7*h) (2/9) := sub_nonneg.mpr (prefixMass_mono Ω (by norm_num <;> linarith only [hn,hh]))
  have e3 : 0≤band Ω (1/4) (1/4+6*h) := sub_nonneg.mpr (prefixMass_mono Ω (by norm_num <;> linarith only [hn,hh]))
  have e4 : 0≤band Ω (1/3-6*h) (1/3) := sub_nonneg.mpr (prefixMass_mono Ω (by norm_num <;> linarith only [hn,hh]))
  have e5 : 0≤band Ω (3/8) (3/8+5*h) := sub_nonneg.mpr (prefixMass_mono Ω (by norm_num <;> linarith only [hn,hh]))
  have hp1 := holes_pair (Ω := Ω) (l := 1/9) (r := 1/8) (a := 1/9+28*h) (b := 1/8-49*h) (by norm_num <;> linarith only [hn,hh])
  have hp2 := holes_pair (Ω := Ω) (l := 2/9) (r := 1/4) (a := 2/9+56*h) (b := 1/4-18*h) (by norm_num <;> linarith only [hn,hh])
  have hp3 := holes_pair (Ω := Ω) (l := 1/3) (r := 3/8) (a := 1/3+12*h) (b := 3/8-11*h) (by norm_num <;> linarith only [hn,hh])
  have hp3non := hole_nonneg (Ω := Ω) (l := 3/8-11*h) (r := 3/8) (by norm_num <;> linarith only [hn,hh])
  have hr2non := hole_nonneg (Ω := Ω) (l := 1/4-18*h) (r := 1/4) (by norm_num <;> linarith only [hn,hh])
  have hjoint : 2*(band Ω (1/4) (1/4+6*h)+band Ω (3/8) (3/8+5*h))≤
      hole Ω (1/4-18*h) (1/4)+hole Ω (3/8-11*h) (3/8) := by
    by_cases hA : 0<band Ω (1/4) (1/4+6*h)
    · by_cases hB : 0<band Ω (3/8) (3/8+5*h)
      · have hm := mixed_hole hΩ hz (x := 1/4) (y := 1/4+6*h)
          (a := 3/8) (b := 3/8+5*h) (u := 3/8-11*h) (v := 3/8)
          (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) hA hB (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
        linarith only [w2R,w3R,hm,hr2non]
      · have hB0 : band Ω (3/8) (3/8+5*h)≤0 := le_of_not_gt hB
        linarith only [w2R,hB0,e3,hp3non]
    · have hA0 : band Ω (1/4) (1/4+6*h)≤0 := le_of_not_gt hA
      linarith only [w3R,hA0,hp3non]
  have hpay : 2*(band Ω (1/9-8*h) (1/9)+band Ω (1/8) (1/8+7*h)+
      band Ω (2/9-7*h) (2/9)+band Ω (1/4) (1/4+6*h)+
      band Ω (1/3-6*h) (1/3)+band Ω (3/8) (3/8+5*h))≤
      hole Ω (1/9) (1/8)+hole Ω (2/9) (1/4)+hole Ω (1/3) (3/8) := by
    linarith only [w2L,w1R,w1L,w3L,hp1,hp2,hp3,hjoint,e0,e1,e2]
  unfold hole band at hb gap1 gap2 gap3 hpay ⊢
  linarith only [hb,hearly,gap1,gap2,gap3,hpay]

end Erdos361.LocalStability
