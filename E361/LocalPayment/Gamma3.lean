module
public import LocalPayment.Budget

@[expose] public section


noncomputable section
namespace Erdos361.LocalStability
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}
set_option maxHeartbeats 0

/-- The Γ3 local payment, including all original early fibres. -/
theorem gamma3_payment (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0)
    (hsmall : hole Ω (1/4) (1/3)≤1/156) :
    prefixMass Ω (23/60)≤1/12-hole Ω (1/4) (1/3)/2 := by
  let h : ℝ := hole Ω (1/4) (1/3)
  have hn : 0≤h := hole_nonneg (by norm_num : (1/4:ℝ)≤(1/3))
  have hh : h≤1/156 := hsmall
  have hd : hole Ω (1/4) (1/3)<((1/3)-(1/4))/4 := by change h<_ ; linarith
  have hb : band Ω (1/4) (1/3)=(1/3)-(1/4)-h := by dsimp [h,hole]; ring
  have hearly : prefixMass Ω ((1/4)-3*h)=0 := prefix_zero hΩ (by norm_num <;> linarith only [hn,hh]) (by
    intro g t ht htu
    exact dense_early hΩ (l := (1/4)) (r := (1/3)) (by norm_num) (by norm_num) hd 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> linarith only [hn,hh]) ht htu g)
  have hgap : band Ω (1/3+2*h) (23/60)=0 := slice_zero hΩ (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by
    intro g t ht ht'
    exact dense_gap hΩ (l := (1/4)) (r := (1/3)) (by norm_num) (by norm_num) hd 2
      (by norm_num) (by change 1-2*((1/3)-h)≤t; linarith)
      (by change t≤1-2*((1/4)+h); linarith) g)
  have wL := word_hole hΩ hz (x := (1/4-3*h)) (y := (1/4)) (u := (1/4)) (v := (1/4+9*h))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 3 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have wR := word_hole hΩ hz (x := (1/3)) (y := (1/3+2*h)) (u := (1/3-4*h)) (v := (1/3))
    (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) 2 (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh]) (by norm_num <;> linarith only [hn,hh])
  have hp := holes_pair (Ω := Ω) (l := 1/4) (r := 1/3) (a := 1/4+9*h) (b := 1/3-4*h) (by norm_num <;> linarith only [hn,hh])
  have hpay : 3*band Ω (1/4-3*h) (1/4)+2*band Ω (1/3) (1/3+2*h)≤h := by
    change _≤h at hp
    linarith only [wL,wR,hp]
  have eL : 0≤band Ω (1/4-3*h) (1/4) := sub_nonneg.mpr (prefixMass_mono Ω (by norm_num <;> linarith only [hn,hh]))
  change prefixMass Ω (23/60)≤1/12-h/2
  unfold band at hb hgap hpay eL
  linarith only [hb,hearly,hgap,hpay,eL]

end Erdos361.LocalStability
