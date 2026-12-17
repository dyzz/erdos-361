module
public import A5H.Freiman

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Pointwise Classical
namespace Erdos361.A5H

theorem gcd_natCast (B : Finset ℕ) :
    (B.image (fun n : ℕ => (n : ℤ))).gcd id=((B.gcd id : ℕ) : ℤ) := by
  rw [Finset.gcd_image]
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    simp only [Finset.gcd_insert,Function.comp_def,id_eq] at *
    rw [ih]
    change (Int.gcd (a : ℤ) ((B.gcd id : ℕ) : ℤ) : ℤ)=(Nat.gcd a (B.gcd id) : ℤ)
    rw [Int.gcd_natCast_natCast]

theorem freiman_nat {B : Finset ℕ} {L : ℕ} (hLpos : 0<L)
    (h0 : 0∈B) (hL : L∈B) (hb : ∀ a∈B,a≤L)
    (hg : B.gcd id=1) (hk : 3≤B.card) :
    min (L+B.card) (3*B.card-3)≤(B+B).card := by
  let f : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
  let A := B.image f
  have hcard : A.card=B.card := Finset.card_image_of_injective _ (by intro x y h; change (x : ℤ)=(y : ℤ) at h; exact_mod_cast h)
  have hsum : (A+A).card=(B+B).card := by
    rw [←Finset.image_add f]
    exact Finset.card_image_of_injective _ (by intro x y h; change (x : ℤ)=(y : ℤ) at h; exact_mod_cast h)
  have hprim : A.gcd id=1 := by
    have hh := gcd_natCast B
    rw [hg] at hh
    exact hh
  have hh := freiman_j2 (A := A) (L := L) hLpos (Finset.mem_image.mpr ⟨0,h0,rfl⟩)
    (Finset.mem_image.mpr ⟨L,hL,rfl⟩) (by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      change 0≤(x : ℤ) ∧ (x : ℤ)≤(L : ℤ)
      exact ⟨by omega,by exact_mod_cast hb x hx⟩) hprim (by omega)
  rwa [hcard,hsum] at hh

theorem primitive_U_two (K : AddSubmonoid ℕ) {B : Finset ℕ} {L N : ℕ}
    (hN : N∉K) (hNL : 2*L≤N) (hLpos : 0<L)
    (h0 : 0∈B) (hL : L∈B) (hb : ∀ a∈B,a≤L ∧ a∈K)
    (hg : B.gcd id=1) : 3*(B.card-1)≤L+1 := by
  have hX0 : 0∈B+B := by simpa using Finset.add_mem_add h0 h0
  have hs : (B+B).erase 0⊆(Finset.Icc 1 (2*L)).filter (fun k => k∈K) := by
    intro z hz
    have hz0 := Finset.ne_of_mem_erase hz
    obtain ⟨a,ha,b,hb',rfl⟩ := Finset.mem_add.mp (Finset.mem_of_mem_erase hz)
    have haB := hb a ha
    have hbB := hb b hb'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,K.add_mem haB.2 hbB.2⟩
  have hh := missing_half_density K hN hNL
  have hc := Finset.card_le_card hs
  have he := Finset.card_erase_add_one hX0
  have hsum : (B+B).card≤L+1 := by omega
  have hcardpos : 0<B.card := Finset.card_pos.mpr ⟨0,h0⟩
  by_cases hk : 3≤B.card
  · have hf := freiman_nat hLpos h0 hL (fun a ha => (hb a ha).1) hg hk
    omega
  · have h2 : 2≤B.card := by
      have hm : ({0,L} : Finset ℕ)⊆B := by simp [Finset.insert_subset_iff,h0,hL]
      have hc := Finset.card_le_card hm
      simpa [show (0 : ℕ)≠L by omega] using hc
    have hB : B={0,L} := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff,h0,hL]) (by simp [show (0 : ℕ)≠L by omega];omega) |>.symm
    have hL1 : L=1 := by simpa [hB] using hg
    have h1 : 1∈K := by simpa [hL1] using (hb L hL).2
    have hNK : N∈K := by simpa using K.nsmul_mem h1 N
    exact False.elim (hN hNK)

#print axioms freiman_nat
#print axioms primitive_U_two

/-- The full integer U bound needed by the active-3 outlet. No primitive
assumption survives: gcd 1/2 is normalized, and gcd >=3 is counted directly. -/
theorem integer_U_two (K : AddSubmonoid ℕ) {N u : ℕ}
    (hN : N∉K) (heven : 2∣N) (hu : 2*u≤N) :
    3*((Finset.Icc 1 u).filter (fun k => k∈K)).card≤u+1 := by
  let P := (Finset.Icc 1 u).filter (fun k => k∈K)
  by_cases hP : P.Nonempty
  · let a := P.max' hP
    have haP : a∈P := Finset.max'_mem P hP
    have ha : 1≤a ∧ a≤u ∧ a∈K := by
      have hh : (1≤a ∧ a≤u) ∧ a∈K := by simpa [P] using haP
      exact ⟨hh.1.1,hh.1.2,hh.2⟩
    let A := insert 0 P
    have h0A : 0∈A := Finset.mem_insert_self _ _
    have haA : a∈A := Finset.mem_insert_of_mem haP
    have hA : ∀ x∈A,x≤a ∧ x∈K := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨by omega,K.zero_mem⟩
      · exact ⟨Finset.le_max' P x hx,(Finset.mem_filter.mp hx).2⟩
    have hAc : A.card=P.card+1 := Finset.card_insert_of_notMem (by simp [P])
    let g := A.gcd id
    have hgdiv : ∀ x∈A,g∣x := fun x hx => Finset.gcd_dvd hx
    have hg0 : 0<g := by
      have hh := hgdiv a haA
      by_contra hz
      have : g=0 := by omega
      rw [this] at hh
      have : a=0 := by simpa using hh
      omega
    by_cases hg3 : 3≤g
    · have hh := integer_U_two_large_divisor K hg3 (fun k hk =>
        hgdiv k (Finset.mem_insert_of_mem hk))
      omega
    · have hgN : g∣N := by
        have hg12 : g=1 ∨ g=2 := by omega
        rcases hg12 with hg1 | hg2
        · rw [hg1]; exact one_dvd N
        · rw [hg2]; exact heven
      let B := A.image (fun x => x/g)
      let L := a/g
      have h0B : 0∈B := by
        exact Finset.mem_image.mpr ⟨0,h0A,by simp⟩
      have hLB : L∈B := Finset.mem_image.mpr ⟨a,haA,rfl⟩
      have hLpos : 0<L := by
        have hgA := Nat.le_of_dvd (by omega : 0<a) (hgdiv a haA)
        exact Nat.div_pos hgA hg0
      have hprim : B.gcd id=1 := by
        rw [Finset.gcd_image]
        exact Finset.gcd_div_id_eq_one haA (by omega : a≠0)
      have hBc : B.card=A.card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy he
        calc
          x=g*(x/g) := (Nat.mul_div_cancel' (hgdiv x hx)).symm
          _ = g*(y/g) := congrArg (fun z => g*z) he
          _ = y := Nat.mul_div_cancel' (hgdiv y hy)
      have hBN : ∀ x∈B,x≤L ∧ x∈scaledMonoid K g := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        refine ⟨Nat.div_le_div_right (hA y hy).1,?_⟩
        change g*(y/g)∈K
        rw [Nat.mul_div_cancel' (hgdiv y hy)]
        exact (hA y hy).2
      have h2L : 2*L≤N/g := by
        apply (Nat.le_div_iff_mul_le hg0).mpr
        have hh := Nat.mul_div_cancel' (hgdiv a haA)
        dsimp [L]
        nlinarith
      have hh := primitive_U_two (scaledMonoid K g) (scaledMonoid_avoids K hN hgN)
        h2L hLpos h0B hLB hBN hprim
      have hLu : L≤u := (Nat.div_le_self a g).trans ha.2.1
      rw [hBc,hAc] at hh
      change 3*P.card≤u+1
      omega
  · have hzero : P.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hP)
    change 3*P.card≤u+1
    omega

#print axioms integer_U_two
end Erdos361.A5H
