module
public import Shortcut.W8UP.Three

@[expose] public section


/-! # Setting (U): Propositions 8.201, 8.202 and 8.208

The two named inputs are taken as hypotheses in the form in which `CoreJiaLive` provides them
(`Shortcut.G44G45.upperStab_short : Leanify.Upper.UpperStab` and
`CoreJiaLive.input_ScalarRelM1S : Leanify.B5.ScalarRelM1S`); the statements are repeated here so
that this module does not import the live assembly. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (RelSource InMul relSup)
open CoreJiaR7Counted

namespace Shortcut.W8UP

open scoped Classical in
/-- Copy of `Leanify.Upper.UpperStab` (Theorem 8.59). -/
def UpperStab : Prop :=
  ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ (G H : Type) [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (π : G →+ H), IsAddCyclic G → Function.Surjective π →
    Nat.card π.ker = p → Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ),
    1 / 3 ≤ d → d ≤ 1 / 2 →
    relSup ν d ≤ max (relSup (π ν) d) (if InMul p ν then envelope d else stair p d)

/-- Copy of `Leanify.B5.ScalarRelM1S` (Theorem 8.50). -/
def ScalarRelM1S : Prop :=
  ∀ d : ℝ, 1 / 3 ≤ d → d ≤ 1 / 2 → relSup (0 : Unit) d ≤ envelope d

/-! ## Divisibility of the target -/

/-- If `p` does not divide `|G|`, then every target is a `p`-th multiple. -/
theorem inMul_of_not_dvd {G : Type*} [AddCommGroup G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (h : ¬ p ∣ Fintype.card G) (ν : G) : InMul p ν := by
  have hcop : Nat.Coprime p (Fintype.card G) := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
  have hz : IsCoprime (p : ℤ) (Fintype.card G : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa [Int.gcd_natCast_natCast] using hcop)
  obtain ⟨a, b, hab⟩ := hz
  refine ⟨a • ν, ?_⟩
  have hcard : (Fintype.card G : ℤ) • ν = 0 := by
    have : (Fintype.card G) • ν = 0 := by
      rw [← Nat.card_eq_fintype_card]
      exact card_nsmul_eq_zero'
    simpa using this
  have : ((a * p + b * Fintype.card G : ℤ)) • ν = ν := by
    rw [show (a * p + b * Fintype.card G : ℤ) = 1 by linarith [hab]]
    simp
  rw [add_smul, mul_smul, mul_smul, hcard, smul_zero, add_zero] at this
  calc ((p : ℕ) • (a • ν)) = (p : ℤ) • (a • ν) := (natCast_zsmul _ _).symm
    _ = a • ((p : ℤ) • ν) := smul_comm _ _ _
    _ = ν := this

theorem inMul_twelve {G : Type*} [AddCommGroup G] {ν : G} (h4 : InMul 4 ν) (h3 : InMul 3 ν) :
    InMul 12 ν := by
  obtain ⟨x, hx⟩ := h4
  obtain ⟨y, hy⟩ := h3
  refine ⟨y - x, ?_⟩
  have e : (12 : ℕ) • (y - x) = 4 • (3 • y) - 3 • (4 • x) := by
    rw [smul_sub, ← mul_nsmul, ← mul_nsmul]
  rw [e, hx, hy]
  abel

theorem inMul_six_two {G : Type*} [AddCommGroup G] {ν : G} (h : InMul 6 ν) : InMul 2 ν := by
  obtain ⟨g, hg⟩ := h
  exact ⟨3 • g, by rw [← mul_nsmul]; exact hg⟩

theorem inMul_six_three {G : Type*} [AddCommGroup G] {ν : G} (h : InMul 6 ν) : InMul 3 ν := by
  obtain ⟨g, hg⟩ := h
  exact ⟨2 • g, by rw [← mul_nsmul]; exact hg⟩

theorem inMul_of_twelve_six {G : Type*} [AddCommGroup G] {ν : G} (h : InMul 12 ν) :
    ∃ ξ : G, 2 • ξ = ν ∧ InMul 6 ξ := by
  obtain ⟨g, hg⟩ := h
  exact ⟨6 • g, by rw [← mul_nsmul]; exact hg, ⟨g, rfl⟩⟩

theorem inMul_of_twelve_three {G : Type*} [AddCommGroup G] {ν : G} (h : InMul 12 ν) :
    ∃ ξ : G, 3 • ξ = ν ∧ InMul 2 ξ := by
  obtain ⟨g, hg⟩ := h
  exact ⟨4 • g, by rw [← mul_nsmul]; exact hg, ⟨2 • g, by rw [← mul_nsmul]⟩⟩

/-! ## The kernel chain for orders prime to 6 -/

/-- Copy of `Leanify.B5.relSup_le_unit`. -/
theorem relSup_le_unit {G : Type} [AddCommGroup G] [Fintype G] (hG : Fintype.card G = 1) (ν : G)
    {d : ℝ} (hd0 : 0 ≤ d) : relSup ν d ≤ relSup (0 : Unit) d := by
  have hz : ∀ y : G, y = 0 := by
    rw [Fintype.card_eq_one_iff] at hG
    obtain ⟨x, hx⟩ := hG
    intro y; rw [hx y, hx 0]
  let π : Unit →+ G := 0
  have hπ : Function.Surjective π := fun y => ⟨0, by rw [hz y]; rfl⟩
  have := relSup_quotient_le hπ (0 : Unit) hd0
  have e : π 0 = ν := by rw [hz ν]; rfl
  rwa [e] at this

/-- Copy of `Leanify.Upper.relSup_le_of_upperStab`: the kernel chain down to the trivial group. -/
theorem relSup_le_of_upperStab (hU : UpperStab) (hS : ScalarRelM1S) :
    ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G → Fintype.card G = N →
      Nat.Coprime N 6 → ∀ (ν : G) (d : ℝ), 1 / 3 ≤ d → d ≤ 1 / 2 → ∀ B : ℝ, envelope d ≤ B →
      (∀ p, p.Prime → p ∣ N → ¬ InMul p ν → stair p d ≤ B) → relSup ν d ≤ B := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G _ _ hcyc hN h6 ν d hd1 hd2 B hE hst
    have hd0 : (0 : ℝ) ≤ d := by linarith
    by_cases hN1 : N = 1
    · exact ((relSup_le_unit (hN.trans hN1) ν hd0).trans (hS d hd1 hd2)).trans hE
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hN1
    have hp5 : 5 ≤ p := by
      have h2 : p ≠ 2 := fun h => by
        subst h
        have : 2 ∣ Nat.gcd N 6 := Nat.dvd_gcd hpd (by norm_num)
        rw [h6] at this; omega
      have h3 : p ≠ 3 := fun h => by
        subst h
        have : 3 ∣ Nat.gcd N 6 := Nat.dvd_gcd hpd (by norm_num)
        rw [h6] at this; omega
      by_contra hlt
      have hle : p ≤ 4 := by omega
      interval_cases p <;> first | omega | (exact absurd hp (by norm_num))
    obtain ⟨H, _, _, π, hs, hk, he⟩ := exists_kernel hp (hN ▸ hpd)
    have hposH : 0 < Fintype.card H := by
      have : Nonempty H := ⟨0⟩
      exact Fintype.card_pos
    have hNH : N = p * Fintype.card H := hN ▸ he
    have hlt : Fintype.card H < N := by
      rw [hNH]; exact lt_mul_of_one_lt_left hposH hp.one_lt
    have h6' : Nat.Coprime (Fintype.card H) 6 :=
      Nat.Coprime.coprime_dvd_left ⟨p, by rw [hNH, mul_comm]⟩ h6
    have hcH : IsAddCyclic H := isAddCyclic_of_surjective π hs
    have h1 := hU p hp hp5 G H π hcyc hs hk (hN ▸ h6) ν d hd1 hd2
    have h2 : relSup (π ν) d ≤ B :=
      ih _ hlt H hcH rfl h6' (π ν) d hd1 hd2 B hE (fun p' hp' hpd' hact =>
        hst p' hp' (by rw [hNH]; exact Dvd.dvd.mul_left hpd' p)
          (fun h => hact (CoreJiaR7.inMul_map π h)))
    refine h1.trans (max_le h2 ?_)
    by_cases ha : InMul p ν
    · rw [ite_eq_left ha]; exact hE
    · rw [ite_eq_right ha]; exact hst p hp hpd ha

theorem coprime_six_of {N : ℕ} (h2 : ¬ 2 ∣ N) (h3 : ¬ 3 ∣ N) : Nat.Coprime N 6 := by
  have c2 : Nat.Coprime N 2 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h2).symm
  have c3 : Nat.Coprime N 3 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3).symm
  simpa using Nat.Coprime.mul_right c2 c3

/-- Peeling every kernel of order 2 and 3 (Lemma 8.44): `R⁺ ≤ max(B, d/4)` for `ν ∈ 6G`. -/
theorem relSup_le_of_six (hU : UpperStab) (hS : ScalarRelM1S) :
    ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G → Fintype.card G = N →
      ∀ (ν : G), InMul 6 ν → ∀ (d : ℝ), 1 / 3 ≤ d → d ≤ 1 / 2 → ∀ B : ℝ, envelope d ≤ B →
      (∀ p, p.Prime → p ∣ N → ¬ InMul p ν → stair p d ≤ B) → relSup ν d ≤ max B (d / 4) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hcyc hN ν hν6 d hd1 hd2 B hE hst
  have hd0 : (0 : ℝ) < d := by linarith
  have hgen : ∀ (p : ℕ), p.Prime → p ∣ N → ∀ (H : Type) (_ : AddCommGroup H) (_ : Fintype H)
      (π : G →+ H), Function.Surjective π → Fintype.card G = p * Fintype.card H →
      relSup (π ν) d ≤ max B (d / 4) := by
    intro p hp hpd H _ _ π hs he
    have hposH : 0 < Fintype.card H := by
      have : Nonempty H := ⟨0⟩
      exact Fintype.card_pos
    have hNH : N = p * Fintype.card H := hN ▸ he
    have hlt : Fintype.card H < N := by
      rw [hNH]; exact lt_mul_of_one_lt_left hposH hp.one_lt
    have hcH : IsAddCyclic H := isAddCyclic_of_surjective π hs
    exact ih _ hlt H hcH rfl (π ν) (CoreJiaR7.inMul_map π hν6) d hd1 hd2 B hE
      (fun p' hp' hpd' hact => hst p' hp' (by rw [hNH]; exact Dvd.dvd.mul_left hpd' p)
        (fun h => hact (CoreJiaR7.inMul_map π h)))
  by_cases h2 : 2 ∣ N
  · obtain ⟨ξ, hξ⟩ := inMul_six_two hν6
    obtain ⟨H, _, _, π, hs, hk, he⟩ := exists_kernel (p := 2) (by norm_num) (hN ▸ h2)
    have h2' := hgen 2 (by norm_num) h2 H ‹_› ‹_› π hs he
    rw [← hξ] at h2' ⊢
    exact (two_step hs hk ξ hd0 hd2).trans (max_le h2' (le_max_right _ _))
  · by_cases h3 : 3 ∣ N
    · obtain ⟨ξ, hξ⟩ := inMul_six_three hν6
      obtain ⟨H, _, _, π, hs, hk, he⟩ := exists_kernel (p := 3) (by norm_num) (hN ▸ h3)
      have h2' := hgen 3 (by norm_num) h3 H ‹_› ‹_› π hs he
      rw [← hξ] at h2' ⊢
      exact (three_quarter hs hk ξ hd1 hd2).trans (max_le h2' (le_max_right _ _))
    · exact le_max_of_le_left (relSup_le_of_upperStab hU hS N G hcyc hN
        (coprime_six_of h2 h3) ν d hd1 hd2 B hE hst)

/-- **(200)**: on every cyclic quotient of order prime to 3, the relative capacity of a target in
`12G` is at most `B` (Proposition 8.204 peels the kernels of order 2). -/
theorem relSup_le_of_three_free (hU : UpperStab) (hS : ScalarRelM1S) :
    ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G → Fintype.card G = N →
      ¬ (3 ∣ N) → ∀ (ν : G), InMul 12 ν → ∀ (d B : ℝ), 1 / 3 ≤ d → d ≤ 4 / 9 →
      envelope d ≤ B → (∀ p, p.Prime → p ∣ N → ¬ InMul p ν → stair p d ≤ B) →
      relSup ν d ≤ B := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hcyc hN h3 ν hν12 d B hd1 hd2 hE hst
  have hd2' : d ≤ 1 / 2 := by linarith
  have hB6 : (6 * d - 1) / 16 ≤ B := le_trans (env_six hd1 hd2') hE
  by_cases h2 : 2 ∣ N
  · obtain ⟨H, _, _, π, hs, hk, he⟩ := exists_kernel (p := 2) (by norm_num) (hN ▸ h2)
    have hposH : 0 < Fintype.card H := by
      have : Nonempty H := ⟨0⟩
      exact Fintype.card_pos
    have hNH : N = 2 * Fintype.card H := hN ▸ he
    have hlt : Fintype.card H < N := by
      rw [hNH]; exact lt_mul_of_one_lt_left hposH (by norm_num)
    have hcH : IsAddCyclic H := isAddCyclic_of_surjective π hs
    have h3H : ¬ (3 ∣ Fintype.card H) := fun h => h3 (by rw [hNH]; exact Dvd.dvd.mul_left h 2)
    obtain ⟨ξ, hξ, hξ6⟩ := inMul_of_twelve_six hν12
    have hIH : relSup (π ν) d ≤ B :=
      ih _ hlt H hcH rfl h3H (π ν) (CoreJiaR7.inMul_map π hν12) d B hd1 hd2 hE
        (fun p' hp' hpd' hact => hst p' hp' (by rw [hNH]; exact Dvd.dvd.mul_left hpd' 2)
          (fun h => hact (CoreJiaR7.inMul_map π h)))
    rw [← hξ] at hIH ⊢
    exact two_transfer hs hk (CoreJiaR7.inMul_map π hξ6) hd1 hd2 hIH hB6
  · exact relSup_le_of_upperStab hU hS N G hcyc hN (coprime_six_of h2 h3) ν d hd1 hd2' B hE hst

/-- Peeling every kernel of order 3 (Proposition 8.205) and then (200). -/
theorem relSup_le_of_twelve (hU : UpperStab) (hS : ScalarRelM1S) :
    ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G → Fintype.card G = N →
      ∀ (ν : G), InMul 12 ν → ∀ (d B : ℝ), 1 / 3 ≤ d → d ≤ 4 / 9 → envelope d ≤ B →
      (∀ p, p.Prime → p ∣ N → ¬ InMul p ν → stair p d ≤ B) →
      relSup ν d ≤ max B (d / 2 - 1 / 9) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hcyc hN ν hν12 d B hd1 hd2 hE hst
  have hd2' : d ≤ 1 / 2 := by linarith
  by_cases h3 : 3 ∣ N
  · obtain ⟨H, _, _, π, hs, hk, he⟩ := exists_kernel (p := 3) (by norm_num) (hN ▸ h3)
    have hposH : 0 < Fintype.card H := by
      have : Nonempty H := ⟨0⟩
      exact Fintype.card_pos
    have hNH : N = 3 * Fintype.card H := hN ▸ he
    have hlt : Fintype.card H < N := by
      rw [hNH]; exact lt_mul_of_one_lt_left hposH (by norm_num)
    have hcH : IsAddCyclic H := isAddCyclic_of_surjective π hs
    have hIH : relSup (π ν) d ≤ max B (d / 2 - 1 / 9) :=
      ih _ hlt H hcH rfl (π ν) (CoreJiaR7.inMul_map π hν12) d B hd1 hd2 hE
        (fun p' hp' hpd' hact => hst p' hp' (by rw [hNH]; exact Dvd.dvd.mul_left hpd' 3)
          (fun h => hact (CoreJiaR7.inMul_map π h)))
    obtain ⟨ξ, hξ, -⟩ := inMul_of_twelve_three hν12
    rw [← hξ] at hIH ⊢
    exact (three_transfer hs hk ξ hd1 hd2' hIH).trans (max_le le_rfl (le_max_right _ _))
  · exact le_max_of_le_left
      (relSup_le_of_three_free hU hS N G hcyc hN h3 ν hν12 d B hd1 hd2 hE hst)

/-! ## The subgroup of `n`-th multiples -/

/-- `nG` as a subgroup. -/
def mulSub {G : Type*} [AddCommGroup G] (n : ℕ) : AddSubgroup G :=
  (AddMonoidHom.mk' (fun g : G => n • g) (fun a b => smul_add n a b)).range

theorem mem_mulSub {G : Type*} [AddCommGroup G] {n : ℕ} {ν : G} :
    ν ∈ mulSub n ↔ InMul n ν := Iff.rfl

/-- For a finite cyclic group, `[G : nG] ≤ n`. -/
theorem index_mulSub_le {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G] {n : ℕ}
    (hn : 0 < n) : (mulSub (G := G) n).index ≤ n := by
  classical
  set J : AddSubgroup G := mulSub n with hJ
  have hquot : IsAddCyclic (G ⧸ J) := isAddCyclic_of_surjective (QuotientAddGroup.mk' J)
    (QuotientAddGroup.mk'_surjective J)
  have hfin : Finite (G ⧸ J) := Quotient.finite _
  have hzero : ∀ x : G ⧸ J, n • x = 0 := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective J x
    have : n • g ∈ J := ⟨g, rfl⟩
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr this
  obtain ⟨y, hy⟩ := hquot.exists_generator
  have hcard : Nat.card (G ⧸ J) = addOrderOf y := by
    have htop : AddSubgroup.zmultiples y = (⊤ : AddSubgroup (G ⧸ J)) := by
      ext x
      exact ⟨fun _ => trivial, fun _ => hy x⟩
    have hz := Nat.card_zmultiples y
    rw [htop] at hz
    rw [← hz]
    simp
  have hdvd : addOrderOf y ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (hzero y)
  have := Nat.le_of_dvd hn hdvd
  rw [AddSubgroup.index_eq_card, hcard]
  exact this

/-- If every subgroup avoiding `ν` is cheap enough, then `ν ∈ nG`. -/
theorem inMul_of_budget {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G] {ν : G}
    {d B : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n)
    (hJ : ∀ J : AddSubgroup G, ν ∉ J → d / (J.index : ℝ) ≤ B) (hB : B < d / (n : ℝ)) :
    InMul n ν := by
  by_contra h
  have hνJ : ν ∉ mulSub (G := G) n := fun hx => h (mem_mulSub.mp hx)
  have hb := hJ _ hνJ
  have hidx : ((mulSub (G := G) n).index : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast index_mulSub_le (G := G) hn
  have hpos : (0 : ℝ) < (mulSub (G := G) n).index := by
    have := (mulSub (G := G) n).index_ne_zero_of_finite
    have : 0 < (mulSub (G := G) n).index := Nat.pos_of_ne_zero this
    exact_mod_cast this
  have : d / (n : ℝ) ≤ d / ((mulSub (G := G) n).index : ℝ) :=
    div_le_div_of_nonneg_left hd.le hpos hidx
  linarith

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.relSup_le_of_upperStab
#print axioms Shortcut.W8UP.inMul_of_not_dvd
#print axioms Shortcut.W8UP.relSup_le_of_six
#print axioms Shortcut.W8UP.relSup_le_of_three_free
#print axioms Shortcut.W8UP.relSup_le_of_twelve
#print axioms Shortcut.W8UP.inMul_of_budget
