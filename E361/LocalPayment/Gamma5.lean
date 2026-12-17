module
public import LocalPayment.Budget

@[expose] public section


noncomputable section
namespace Erdos361.LocalStability
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}
set_option maxHeartbeats 0

/-- The Γ5 local payment; the second band need not be nearly full. -/
theorem gamma5_payment (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0)
    (hsmall : hole Ω (1/6) (1/5)≤1/1230) :
    prefixMass Ω (23/60)≤1/12-(hole Ω (1/6) (1/5)+hole Ω (1/3) (23/60))/2 := by
  let h : ℝ := hole Ω (1/6) (1/5)
  have hn : 0≤h := hole_nonneg (by norm_num : (1/6:ℝ)≤(1/5))
  have hh : h≤1/1230 := hsmall
  have hd : hole Ω (1/6) (1/5)<((1/5)-(1/6))/4 := by change h<_ ; linarith
  have hb : band Ω (1/6) (1/5)=(1/5)-(1/6)-h := by dsimp [h,hole]; ring
  have hearly : prefixMass Ω ((1/6)-5*h)=0 := prefix_zero hΩ (by norm_num <;> linarith only [hn,hh]) (by
    intro g t ht htu
    exact dense_early hΩ (l := (1/6)) (r := (1/5)) (by norm_num) (by norm_num) hd 5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> linarith only [hn,hh]) ht htu g)
  have hgap : band Ω (1/5+4*h) (1/3-4*h)=0 := slice_zero hΩ (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by
    intro g t ht ht'
    exact dense_gap hΩ (l := (1/6)) (r := (1/5)) (by norm_num) (by norm_num) hd 4
      (by norm_num) (by change 1-4*((1/5)-h)≤t; linarith)
      (by change t≤1-4*((1/6)+h); linarith) g)
  have w1 := word_hole hΩ hz (x := (1/6-5*h)) (y := (1/6)) (u := (1/6)) (v := (1/6+25*h))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 5 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have w2 := word_hole hΩ hz (x := (1/5)) (y := (1/5+4*h)) (u := (1/5-16*h)) (v := (1/5))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 4 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have w3 := word_hole hΩ hz (x := (1/3-4*h)) (y := (1/3)) (u := (1/3)) (v := (23/60))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 2 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have hp := holes_pair (Ω := Ω) (l := 1/6) (r := 1/5) (a := 1/6+25*h) (b := 1/5-16*h) (by norm_num <;> linarith only [hn,hh])
  have hpay : 5*band Ω (1/6-5*h) (1/6)+4*band Ω (1/5) (1/5+4*h)≤h := by
    change _≤h at hp
    linarith only [w1,w2,hp]
  have e1 : 0≤band Ω (1/6-5*h) (1/6) := sub_nonneg.mpr (prefixMass_mono Ω (by norm_num <;> linarith only [hn,hh]))
  have e2 : 0≤band Ω (1/5) (1/5+4*h) := sub_nonneg.mpr (prefixMass_mono Ω (by norm_num <;> linarith only [hn,hh]))
  change prefixMass Ω (23/60)≤1/12-(h+hole Ω (1/3) (23/60))/2
  unfold hole band at w3 hb hgap hpay e1 e2 ⊢
  linarith only [w3,hb,hearly,hgap,hpay,e1,e2]

end Erdos361.LocalStability
