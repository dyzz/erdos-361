module
public import A5Low.IterSum

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5Low
open Erdos361.A5H
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- Kneser for any actual higher sumset, using its own stabilizer. -/
theorem multi_kneser (C : Finset G) (h0 : 0∈C) (h : ℕ) :
    h*(C+(sums C h).addStab).card+(sums C h).addStab.card≤
      (sums C h).card+h*(sums C h).addStab.card := by
  let S := sums C h
  let H := S.addStab
  let T (j : ℕ) := sums C j+H
  let D := C+H
  have hH0 : (0 : G)∈H := (Finset.zero_mem_addStab).mpr ⟨0,zero_mem_sums h0 h⟩
  have hHH : H+H=H := Finset.addStab_add_addStab S
  have hTsum (j : ℕ) : T j+D=T (j+1) := by
    dsimp [T,D]
    calc
      (sums C j+H)+(C+H)=(sums C j+C)+(H+H) := by ac_rfl
      _ = sums C j+C+H := by rw [hHH]
  have hTstab (j : ℕ) (hj : j≤h) : (T j).addStab⊆H := by
    have he : T j+sums C (h-j)=S := by
      calc
        T j+sums C (h-j)=(sums C j+sums C (h-j))+H := by dsimp [T];ac_rfl
        _ = sums C (j+(h-j))+H := by rw [sums_add]
        _ = S+H := by rw [Nat.add_sub_of_le hj]
        _ = S := Finset.add_addStab S
    have hh := Finset.subset_addStab_add_left (s := T j)
      (t := sums C (h-j)) ⟨0,zero_mem_sums h0 (h-j)⟩
    rwa [he] at hh
  have hstep (j : ℕ) (hj : j+1≤h) :
      (T j).card+D.card≤(T (j+1)).card+H.card := by
    have hne : (T j+D).Nonempty := by
      have ht : (0 : G)∈T j := by simpa using Finset.add_mem_add (zero_mem_sums h0 j) hH0
      have hd : (0 : G)∈D := by simpa using Finset.add_mem_add h0 hH0
      exact ⟨0,by simpa using Finset.add_mem_add ht hd⟩
    have hz : (0 : G)∈(T j+D).addStab := (Finset.zero_mem_addStab).mpr hne
    have hp : T j⊆T j+(T j+D).addStab := by
      intro x hx;simpa using Finset.add_mem_add hx hz
    have hd : D⊆D+(T j+D).addStab := by
      intro x hx;simpa using Finset.add_mem_add hx hz
    have hk := Finset.add_kneser (T j) D
    have hs := Finset.card_le_card (hTstab (j+1) hj)
    have hcP := Finset.card_le_card hp
    have hcD := Finset.card_le_card hd
    rw [hTsum] at hk
    rw [hTsum] at hcP hcD
    omega
  have hm : ∀ j,j≤h → j*D.card+H.card≤(T j).card+j*H.card := by
    intro j
    induction j with
    | zero => intro _;simp only [Nat.zero_mul,zero_add,add_zero];change H.card≤({0}+H).card;change H.card≤((0 : Finset G)+H).card;rw [zero_add]
    | succ j ih =>
      intro hj
      have hi := ih (by omega)
      have hs := hstep j hj
      simp only [Nat.succ_mul]
      omega
  have hh := hm h (le_refl h)
  have ht : T h=S := Finset.add_addStab S
  rw [ht] at hh
  exact hh

/-- A proper higher sumset of a generating source has a genuine outer coset. -/
theorem higher_outer (C : Finset G) (h0 : 0∈C) {h : ℕ} (hh : 1≤h)
    (hproper : sums C h≠Finset.univ)
    (hgen : ∀ H : AddSubgroup G,C⊆subgroupFinset H → H=⊤) :
    ∃ H : AddSubgroup G,
      subgroupFinset H=(sums C h).addStab ∧
      ∃ z∈sums C h,z∉sums C (h-1)+subgroupFinset H := by
  let S := sums C h
  let P := sums C (h-1)
  let H := AddAction.stabilizer G (S : Set G)
  have hne : S.Nonempty := ⟨0,zero_mem_sums h0 h⟩
  have hH : subgroupFinset H=S.addStab := by
    ext x
    rw [mem_subgroupFinset]
    exact (Set.ext_iff.mp (Finset.coe_addStab hne) x).symm
  have hSP : P+C=S := by
    dsimp [P,S]
    rw [←sums_succ,Nat.sub_add_cancel hh]
  let T := P+subgroupFinset H
  have hPS : P⊆S := by
    intro x hx
    rw [←hSP]
    simpa using Finset.add_mem_add hx h0
  have hTS : T⊆S := by
    rw [show T=P+subgroupFinset H from rfl,hH]
    exact (Finset.add_subset_add_right hPS).trans_eq (Finset.add_addStab S)
  have hout : ∃ z∈S,z∉T := by
    by_contra hn
    push_neg at hn
    have he : T=S := Finset.Subset.antisymm hTS hn
    have hSC : S+C=S := by
      calc
        S+C=T+C := by rw [he]
        _ = (P+C)+subgroupFinset H := by dsimp [T];ac_rfl
        _ = S+subgroupFinset H := by rw [hSP]
        _ = S := by rw [hH,Finset.add_addStab]
    have hCH : C⊆subgroupFinset H := by
      rw [hH]
      exact (Finset.add_subset_left_iff hne).mp hSC.subset
    have htop := hgen H hCH
    apply hproper
    apply Finset.eq_univ_of_forall
    intro z
    have hz : z∈S.addStab := by rw [←hH,htop];simp
    have hzS := Finset.add_mem_add (show 0∈S from zero_mem_sums h0 h) hz
    simpa only [Finset.add_addStab,zero_add] using hzS
  exact ⟨H,hH,hout⟩
end Erdos361.A5Low
