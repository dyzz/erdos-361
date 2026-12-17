module
public import A5Low.MultiKneser
public import A5Low.FibreWords

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5Low
open Erdos361.A5H

/-- The actual h-fold periodic lift, paying one genuine outer coset. -/
theorem higher_periodic_income {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (f : ℤ →+ G) (H : AddSubgroup G) {A : Finset ℤ} {L : ℤ}
    (h0 : 0∈A) (hL : L∈A) (hLpos : 0<L) (hfL : f L=0)
    {h : ℕ} (hh : 1≤h) {z : G} (hz : z∈sums (A.image f) h)
    (hout : z∉sums (A.image f) (h-1)+subgroupFinset H)
    (hk : h*(A.image f+subgroupFinset H).card+(subgroupFinset H).card≤
      (sums (A.image f) h).card+h*(subgroupFinset H).card) :
    (sums A (h-1)).card+h*(A.image f).card+1≤(sums A h).card+h := by
  let C := A.image f
  let P := sums C (h-1)
  let B := sums A (h-1)
  let U := endpointBase B L
  obtain ⟨w,hwlen,hw,hwz⟩ := mem_sums_word hz
  let Z := fibreWord f H A w
  let Y := U∪Z
  have hUim : U.image f=P := by
    rw [endpointBase_image f B hfL]
    exact sums_image f A (h-1)
  have hZsub : Z⊆sums A h := by
    have hs := fibreWord_subset f H A w
    rwa [hwlen] at hs
  have hUsub : U⊆sums A h := by
    have hs := higher_endpoint_subset h0 hL (h-1)
    rwa [Nat.sub_add_cancel hh] at hs
  have hZcos : Z.image f⊆periodCoset H z := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    apply (mem_periodCoset H z _).mpr
    rw [←hwz]
    exact fibreWord_coset f H A w hy
  have hdis : Disjoint U Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hz'
    have hxP : f x∈P := by rw [←hUim];exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have hxH := (mem_periodCoset H z _).mp (hZcos (Finset.mem_image.mpr ⟨x,hz',rfl⟩))
    apply hout
    have he : z-f x∈H := by simpa using H.neg_mem hxH
    simpa using Finset.add_mem_add hxP ((mem_subgroupFinset H _).mpr he)
  have hYsub : Y⊆sums A h := Finset.union_subset hUsub hZsub
  have hYcard : Y.card=U.card+Z.card := Finset.card_union_of_disjoint hdis
  have hYim : (Y.image f).card≤P.card+(subgroupFinset H).card := by
    have hs : Y.image f⊆P∪periodCoset H z := by
      rw [Finset.image_union,hUim]
      exact Finset.union_subset_union_right hZcos
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans_eq (by rw [periodCoset_card]))
  have hgain := card_image_gain f hYsub
  rw [sums_image,hYcard] at hgain
  have hUcard := endpoint_gain f B hLpos hfL
  have hF := fibreWord_income f H A w hw
  rw [hwlen] at hF
  have hCT : C⊆C+subgroupFinset H := by
    intro c hc
    simpa using Finset.add_mem_add hc (show (0 : G)∈subgroupFinset H by simp)
  have hc := Finset.card_le_card hCT
  have he : (C+subgroupFinset H).card=C.card+((C+subgroupFinset H).card-C.card) := by omega
  change h*(C+subgroupFinset H).card+(subgroupFinset H).card≤
    (sums C h).card+h*(subgroupFinset H).card at hk
  rw [he,Nat.mul_add] at hk
  change B.card+(B.image f).card≤U.card at hUcard
  rw [sums_image] at hUcard
  change B.card+P.card≤U.card at hUcard
  change h*(subgroupFinset H).card+1≤Z.card+
    h*((C+subgroupFinset H).card-C.card)+h at hF
  change (sums C h).card+(U.card+Z.card)≤(sums A h).card+(Y.image f).card at hgain
  change B.card+h*C.card+1≤(sums A h).card+h
  omega

/-- Lev's complete increment theorem, with arbitrary j, from the proved finite
Kneser theorem and actual integer lifts. No increment is a theorem premise. -/
theorem lev_increment {A : Finset ℤ} {L h : ℕ} (hLpos : 0<L)
    (h0 : 0∈A) (hL : (L : ℤ)∈A) (hb : ∀ a∈A,0≤a ∧ a≤L)
    (hg : A.gcd id=1) (hk : 3≤A.card) (hh : 2≤h) :
    (sums A (h-1)).card+min L (h*(A.card-2)+1)≤(sums A h).card := by
  letI : NeZero L := ⟨hLpos.ne'⟩
  let f : ℤ →+ ZMod L := Int.castAddHom (ZMod L)
  let C := A.image f
  let S := sums C h
  let B := sums A (h-1)
  let U := endpointBase B (L : ℤ)
  have hfL : f (L : ℤ)=0 := by simp [f]
  have hC : C.card+1=A.card := modular_image_card hLpos h0 hL hb
  have h0C : 0∈C := Finset.mem_image.mpr ⟨0,h0,map_zero f⟩
  have hsurj : Function.Surjective f := by
    intro z;exact ⟨z.val,by simpa [f] using ZMod.natCast_zmod_val z⟩
  have hUsub : U⊆sums A h := by
    have hs := higher_endpoint_subset h0 hL (h-1)
    rwa [Nat.sub_add_cancel (by omega : 1≤h)] at hs
  have hUim : U.image f=sums C (h-1) := by
    rw [endpointBase_image f B hfL]
    exact sums_image f A (h-1)
  have hbase := endpoint_gain f B (by exact_mod_cast hLpos) hfL
  rw [sums_image] at hbase
  have hgain := card_image_gain f hUsub
  rw [sums_image,hUim] at hgain
  change B.card+(sums C (h-1)).card≤U.card at hbase
  change S.card+U.card≤(sums A h).card+(sums C (h-1)).card at hgain
  have hSgain : S.card+B.card≤(sums A h).card := by omega
  by_contra hfail
  have hlt : (sums A h).card<B.card+min L (h*(A.card-2)+1) := Nat.lt_of_not_ge hfail
  have hsmall : S.card<L := by omega
  have hproper : sums C h≠Finset.univ := by
    intro he
    have hs : S.card=L := by change (sums C h).card=L;rw [he,Finset.card_univ,ZMod.card]
    omega
  obtain ⟨H,hH,z,hz,hout⟩ := higher_outer C h0C (by omega : 1≤h) hproper (by
    intro H hCH
    apply primitive_image_generates hg f hsurj H
    intro a ha
    exact (mem_subgroupFinset H _).mp (hCH (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))
  have hkn := multi_kneser C h0C h
  rw [←hH] at hkn
  have hpay := higher_periodic_income f H h0 hL (by exact_mod_cast hLpos) hfL
    (by omega : 1≤h) hz hout hkn
  have he : h*C.card=h*(A.card-2)+h := by
    have hhC : C.card=A.card-2+1 := by omega
    rw [hhC,Nat.mul_add,Nat.mul_one]
  change B.card+h*C.card+1≤(sums A h).card+h at hpay
  rw [he] at hpay
  omega

#print axioms lev_increment
end Erdos361.A5Low
