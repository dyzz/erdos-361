module
public import A5Low.Lev
public import A5H.IntegerU

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5Low
open Erdos361.A5H

theorem lev_nat {B : Finset ℕ} {L h : ℕ} (hLpos : 0<L)
    (h0 : 0∈B) (hL : L∈B) (hb : ∀ a∈B,a≤L)
    (hg : B.gcd id=1) (hk : 3≤B.card) (hh : 2≤h) :
    (sums B (h-1)).card+min L (h*(B.card-2)+1)≤(sums B h).card := by
  let f : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
  have hi : Function.Injective f := by intro x y he;change (x : ℤ)=(y : ℤ) at he;exact_mod_cast he
  have hc : (B.image f).card=B.card := Finset.card_image_of_injective _ hi
  have hg' : (B.image f).gcd id=1 := by
    have hh := gcd_natCast B
    rw [hg] at hh
    exact hh
  have hl := lev_increment (A := B.image f) hLpos (Finset.mem_image.mpr ⟨0,h0,rfl⟩)
    (Finset.mem_image.mpr ⟨L,hL,rfl⟩) (by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨by change (0 : ℤ)≤x;omega,by change (x : ℤ)≤L;exact_mod_cast hb x hx⟩)
    hg' (by omega) hh
  rw [hc] at hl
  have hcs (j : ℕ) : (sums (B.image f) j).card=(sums B j).card := by
    rw [←sums_image]
    exact Finset.card_image_of_injective _ hi
  rwa [hcs,hcs] at hl

theorem sums_mem_bound (K : AddSubmonoid ℕ) {B : Finset ℕ} {L : ℕ}
    (hb : ∀ a∈B,a≤L ∧ a∈K) (h : ℕ) :
    ∀ a∈sums B h,a≤h*L ∧ a∈K := by
  induction h with
  | zero =>
    intro a ha
    have : a=0 := by simpa using ha
    subst a
    exact ⟨by simp,K.zero_mem⟩
  | succ h ih =>
    intro a ha
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp ha
    have hhx := ih x hx
    have hhy := hb y hy
    refine ⟨?_,K.add_mem hhx.2 hhy.2⟩
    rw [Nat.succ_mul]
    omega

theorem sums_half_card (K : AddSubmonoid ℕ) {B : Finset ℕ} {L N h : ℕ}
    (hN : N∉K) (h0 : 0∈B) (hb : ∀ a∈B,a≤L ∧ a∈K) (hbudget : h*L≤N) :
    2*(sums B h).card≤h*L+2 := by
  have hX0 := zero_mem_sums h0 h
  have hs : (sums B h).erase 0⊆(Finset.Icc 1 (h*L)).filter (fun a => a∈K) := by
    intro a ha
    have hn := Finset.ne_of_mem_erase ha
    have hh := sums_mem_bound K hb h a (Finset.mem_of_mem_erase ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hh.1⟩,hh.2⟩
  have hc := Finset.card_le_card hs
  have he := Finset.card_erase_add_one hX0
  have hh := missing_half_density K hN hbudget
  omega

theorem primitive_card_three (K : AddSubmonoid ℕ) {B : Finset ℕ} {L N : ℕ}
    (hN : N∉K) (hLpos : 0<L) (h0 : 0∈B) (hL : L∈B)
    (hb : ∀ a∈B,a≤L ∧ a∈K) (hg : B.gcd id=1) : 3≤B.card := by
  by_contra hk
  have h2 : 2≤B.card := by
    have hm : ({0,L} : Finset ℕ)⊆B := by simp [Finset.insert_subset_iff,h0,hL]
    have hc := Finset.card_le_card hm
    simpa [show (0 : ℕ)≠L by omega] using hc
  have hB : B={0,L} := Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff,h0,hL]) (by simp [show (0 : ℕ)≠L by omega];omega) |>.symm
  have hL1 : L=1 := by simpa [hB] using hg
  have h1 : 1∈K := by simpa [hL1] using (hb L hL).2
  apply hN
  simpa using K.nsmul_mem h1 N

/-- Primitive U3, proved from the actual j=2 and j=3 increments. -/
theorem primitive_U_three (K : AddSubmonoid ℕ) {B : Finset ℕ} {L N : ℕ}
    (hN : N∉K) (hbudget : 3*L≤N) (hLpos : 0<L)
    (h0 : 0∈B) (hL : L∈B) (hb : ∀ a∈B,a≤L ∧ a∈K) (hg : B.gcd id=1) :
    4*(B.card-1)≤L+2 := by
  have hk := primitive_card_three K hN hLpos h0 hL hb hg
  have h2 := lev_nat (h := 2) hLpos h0 hL (fun a ha => (hb a ha).1) hg hk (by omega)
  have h3 := lev_nat (h := 3) hLpos h0 hL (fun a ha => (hb a ha).1) hg hk (by omega)
  have hhalf := sums_half_card K hN h0 hb hbudget
  simp only [show 2-1=1 from rfl,show 3-1=2 from rfl,sums_one] at h2 h3
  omega

/-- Four actual sumsets have the full ten-r-minus-five income. -/
theorem primitive_four_growth (K : AddSubmonoid ℕ) {B : Finset ℕ} {L N : ℕ}
    (hN : N∉K) (hbudget : 3*L≤N) (hLpos : 0<L)
    (h0 : 0∈B) (hL : L∈B) (hb : ∀ a∈B,a≤L ∧ a∈K) (hg : B.gcd id=1) :
    10*(B.card-1)≤(sums B 4).card+5 := by
  have hk := primitive_card_three K hN hLpos h0 hL hb hg
  have hU := primitive_U_three K hN hbudget hLpos h0 hL hb hg
  have h2 := lev_nat (h := 2) hLpos h0 hL (fun a ha => (hb a ha).1) hg hk (by omega)
  have h3 := lev_nat (h := 3) hLpos h0 hL (fun a ha => (hb a ha).1) hg hk (by omega)
  have h4 := lev_nat (h := 4) hLpos h0 hL (fun a ha => (hb a ha).1) hg hk (by omega)
  simp only [show 2-1=1 from rfl,show 3-1=2 from rfl,show 4-1=3 from rfl,sums_one] at h2 h3 h4
  omega

#print axioms primitive_U_three
#print axioms primitive_four_growth
end Erdos361.A5Low
