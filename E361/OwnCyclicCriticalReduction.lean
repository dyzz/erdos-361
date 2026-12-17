module
public import OwnSafeQuotientV2

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set
namespace OwnSafeQuotient
open Erdos361.Final Erdos361.W0Contract Erdos361.A5Payment

theorem cyclic_safe_descent {N m : ℕ} [NeZero N] [NeZero m]
    {ν : ZMod N} {Ω : ZMod N → Set ℝ} (hΩ : TargetAdmissible Ω ν)
    (ih : SmallerUpper N) (hm : m∣N) (hmlt : m<N)
    (hsafe : ∀ g:ZMod N,
      (ZMod.castHom hm (ZMod m)) g=(ZMod.castHom hm (ZMod m)) ν →
      (1:ℝ)∉Ω g) {d : ℝ} (hd : 0<d) (hdhalf : d≤1/2) :
    prefixMass Ω d≤cyclicCandidate N ν.val d := by
  let f := (ZMod.castHom hm (ZMod m)).toAddMonoidHom
  have hf : Function.Surjective f := ZMod.castHom_surjective hm
  have hp := push_admissible f hΩ hsafe
  have hi := ih m hmlt (f ν) (push f Ω) hp d hd hdhalf
  have hres : (f ν).val=ν.val%m := by
    change ((ZMod.castHom hm (ZMod m)) ν).val=ν.val%m
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  rw [hres] at hi
  exact (push_mass_ge f hf Ω d).trans (hi.trans (candidate_divisor_le hm hd.le))

def QuotientCritical {N : ℕ} [NeZero N]
    (ν : ZMod N) (Ω : ZMod N → Set ℝ) : Prop :=
  ∀ (m:ℕ) [NeZero m] (hm:m∣N), m<N →
    ∃ g:ZMod N, (ZMod.castHom hm (ZMod m)) g=(ZMod.castHom hm (ZMod m)) ν ∧
      (1:ℝ)∈Ω g

theorem excess_forces_critical {N : ℕ} [NeZero N]
    {ν : ZMod N} {Ω : ZMod N → Set ℝ} (hΩ : TargetAdmissible Ω ν)
    (ih : SmallerUpper N) {d : ℝ} (hd : 0<d) (hdhalf : d≤1/2)
    (hex : cyclicCandidate N ν.val d<prefixMass Ω d) :
    QuotientCritical ν Ω := by
  intro m _ hm hmlt
  by_contra hn
  have hs : ∀ g:ZMod N,
      (ZMod.castHom hm (ZMod m)) g=(ZMod.castHom hm (ZMod m)) ν →
      (1:ℝ)∉Ω g := by
    intro g hg ht
    exact hn ⟨g,hg,ht⟩
  exact (not_lt_of_ge (cyclic_safe_descent hΩ ih hm hmlt hs hd hdhalf)) hex



#print axioms cyclic_safe_descent
#print axioms excess_forces_critical
end OwnSafeQuotient
