module
public import A5H.Diagonal
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Erdos361.A5H

theorem dense_sum_cover {G : Type*} [Fintype G] [AddCommGroup G]
    (S : Finset G) (h : Fintype.card G < 2*S.card) (g : G) :
    ∃ x∈S, ∃ y∈S, x+y=g := by
  classical
  let T := S.image (fun y => g-y)
  have hc : T.card=S.card := Finset.card_image_of_injective _ (by
    intro a b hab
    exact sub_right_injective hab)
  have hi := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ S) (Finset.subset_univ T) (by simpa [hc,two_mul] using h)
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
  refine ⟨x,(Finset.mem_inter.mp hx).1,y,hy,?_⟩
  rw [←hxy]
  abel

/-- An omitted integer cannot be exceeded in prefix half-density. This is
the independent integer lemma 1a in the old H proof, not the Lev/U bound. -/
theorem missing_half_density (K : AddSubmonoid ℕ) {N v : ℕ}
    (hN : N∉K) (hv : v≤N) :
    2*((Finset.Icc 1 v).filter (fun k => k∈K)).card ≤ v := by
  classical
  let A := (Finset.Icc 1 v).filter (fun k => k∈K)
  by_contra hbad
  have hbad' : v<2*A.card := by simpa [A] using Nat.lt_of_not_ge hbad
  have hne : A.Nonempty := by
    by_contra he
    have : A.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
    omega
  let a := A.max' hne
  have haA : a∈A := Finset.max'_mem A hne
  have ha : 1≤a ∧ a≤v ∧ a∈K := by
    have hh : (1≤a ∧ a≤v) ∧ a∈K := by simpa [A] using haA
    exact ⟨hh.1.1,hh.1.2,hh.2⟩
  have hmax : ∀ x∈A, x≤a := fun x hx => Finset.le_max' A x hx
  let S := (Finset.range a).filter (fun k => k∈K)
  have h0 : 0∈S := by simp [S,show 0<a by omega,K.zero_mem]
  have haS : a∉S := by simp [S]
  have hAeq : A=insert a (S.erase 0) := by
    ext x
    simp only [A,S,Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,
      Finset.mem_erase,Finset.mem_range]
    constructor
    · rintro ⟨hx,hK⟩
      have hm := hmax x (by simp [A,hx,hK])
      by_cases he : x=a
      · exact Or.inl he
      · exact Or.inr ⟨by omega,by omega,hK⟩
    · rintro (rfl | ⟨hx0,hxa,hK⟩)
      · exact ⟨⟨ha.1,ha.2.1⟩,ha.2.2⟩
      · exact ⟨⟨by omega,by omega⟩,hK⟩
  have hcard : A.card=S.card := by
    rw [hAeq,Finset.card_insert_of_notMem (by
      intro h;exact haS (Finset.mem_of_mem_erase h)),Finset.card_erase_of_mem h0]
    have : 0<S.card := Finset.card_pos.mpr ⟨0,h0⟩
    omega
  letI : NeZero a := ⟨by omega⟩
  let T := S.image (fun k : ℕ => (k : ZMod a))
  have htc : T.card=S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxlt : x<a := (Finset.mem_filter.mp hx).1 |> Finset.mem_range.mp
    have hylt : y<a := (Finset.mem_filter.mp hy).1 |> Finset.mem_range.mp
    have he := (ZMod.natCast_eq_natCast_iff' x y a).mp hxy
    simpa [Nat.mod_eq_of_lt hxlt,Nat.mod_eq_of_lt hylt] using he
  have hdense : Fintype.card (ZMod a)<2*T.card := by
    rw [ZMod.card,htc,←hcard]
    omega
  obtain ⟨xx,hxx,yy,hyy,hsum⟩ := dense_sum_cover T hdense (N : ZMod a)
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hxx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hyy
  have hxlt : x<a := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hylt : y<a := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
  have hxK : x∈K := (Finset.mem_filter.mp hx).2
  have hyK : y∈K := (Finset.mem_filter.mp hy).2
  have hm : x+y ≡ N [MOD a] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hsum)
  have hle : x+y≤N := by
    by_contra he
    have hdvd : a∣x+y-N := hm.symm.dvd'
    have hpos : 0<x+y-N := by omega
    have hsmall : x+y-N<a := by omega
    exact (Nat.le_of_dvd hpos hdvd).not_gt hsmall
  have hdvd : a∣N-(x+y) := hm.dvd'
  obtain ⟨k,hk⟩ := hdvd
  have hmul : a*k∈K := by
    simpa [nsmul_eq_mul,mul_comm] using K.nsmul_mem ha.2.2 k
  have hend := K.add_mem (K.add_mem hxK hyK) hmul
  apply hN
  convert hend using 1 <;> omega

#print axioms missing_half_density
end Erdos361.A5H
