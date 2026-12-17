module
public import A5Payment.AnchorOnset
public import A5Payment.Support

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract

theorem odd_middle_top_onset {n : ℕ} [NeZero n] (hodd : ¬2∣n)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2)
    (hxlo : d/3<prefixMass (D 0) d) (hxhi : prefixMass (D 0) d<d/2) :
    ∀ g u, u∈D 4 g → 1+2*d-6*(d-prefixMass (D 0) d)≤u := by
  have hm := fun g => (hD.closed 0 (by omega) g).measurableSet
  have ha := fun g h s t hs ht => zero_additive hD (g := g) (h := h) (s := s) (t := t) hs ht
  have hprice : ∀ r s, 0≤s → s≤1/2 → cyclicCandidate n r s≤(1/3:ℝ)*s := by
    intro r s hs hsmax
    simpa [div_eq_mul_inv,mul_comm] using candidate_odd_third n r hodd hs hsmax
  intro g u hu
  by_cases hu1 : 1≤u
  · linarith
  · have hT : 0<1-u := by linarith
    have hmiss := top_anchor hD hu
    by_cases hfar : 2*d≤1-u
    · have hh := zero_early hD ih hprice hT hd.le (by linarith) hmiss
      linarith
    · by_cases hmid : d≤1-u
      · have hh := missing_prefix_middle hm ha hmid (by linarith) hmiss
        have he := zero_early hD ih hprice hT (by linarith : 0≤1-u-d)
          (by linarith : 1-u-d≤(1-u)/2) hmiss
        linarith
      · linarith

theorem odd_middle_top_capacity {n : ℕ} [NeZero n] (hodd : ¬2∣n)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2)
    (hxlo : d/3<prefixMass (D 0) d) (hxhi : prefixMass (D 0) d<d/2) :
    prefixMass (D 4) d≤max 0 (6*(d-prefixMass (D 0) d)-d-1) := by
  have hh := prefix_capacity_of_support (D 4) (odd_middle_top_onset hodd hD ih hd hdmax hxlo hxhi) (d := d)
  convert hh using 1 <;> congr 1 <;> ring

#print axioms odd_middle_top_capacity
end Erdos361.A5Payment
