module
public import Shortcut.W8UP.Upper

@[expose] public section


/-! # Theorem 8.221 (upper window)

For a finite cyclic group, a budget `B` dominating the scalar envelope, every index `d/[G:J]`
of a target-avoiding subgroup and every stair `P_p(d)` of a prime that does not divide the
target bounds the ordinary mass of any admissible family on `[0,d]`, for `1/3 ≤ d ≤ 1/2`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (RelSource InMul relSup safe)
open CoreJiaR7Counted

namespace Shortcut.W8UP

/-- **Theorem 8.221**, by strong induction on the order of the group. -/
theorem upper_core (hU : UpperStab) (hS : ScalarRelM1S) :
    ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], IsAddCyclic G → Fintype.card G = N →
      ∀ (ν : G) (Ω : G → Set ℝ), TargetAdmissible Ω ν → ∀ d B : ℝ, 1 / 3 ≤ d → d ≤ 1 / 2 →
        envelope d ≤ B → (∀ J : AddSubgroup G, ν ∉ J → d / (J.index : ℝ) ≤ B) →
        (∀ p : ℕ, p.Prime → p ∣ N → ¬ InMul p ν → stair p d ≤ B) → prefixMass Ω d ≤ B := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hcyc hN ν Ω hΩ d B hd1 hd2 henv hJ hstair
  have hd0 : (0 : ℝ) < d := by linarith
  have hB2 : d - 1 / 3 ≤ B := le_trans (env_third hd1 hd2) henv
  have hB12 : (1 : ℝ) / 12 ≤ B := le_trans (env_twelfth hd1) henv
  have hFle : prefixMass Ω d ≤ ordinarySup ν d :=
    le_csSup (ordinaryValues_bdd ν hd0.le) (Or.inr ⟨Ω, hΩ, rfl⟩)
  have hord : ordinarySup ν d ≤ relSup ν d := CoreJiaR7.ordinarySup_le_relSup ν hd0.le
  by_contra hcon
  push_neg at hcon
  -- the target is divisible by two
  have h2 : InMul 2 ν := by
    by_contra h
    have hdvd : 2 ∣ N := by
      by_contra hnd
      exact h (inMul_of_not_dvd Nat.prime_two (by rw [hN]; exact hnd) ν)
    have hb := hstair 2 Nat.prime_two hdvd h
    rw [stair_two hd0.le] at hb
    have := CoreJiaOrdinaryThird.half_bound hΩ hd0 hd2
    linarith
  -- and by three
  have h3 : InMul 3 ν := by
    by_contra h
    have hdvd : 3 ∣ N := by
      by_contra hnd
      exact h (inMul_of_not_dvd Nat.prime_three (by rw [hN]; exact hnd) ν)
    have hb := hstair 3 Nat.prime_three hdvd h
    rw [stair_three hd0.le hd2] at hb
    obtain ⟨g, hg⟩ := h2
    have := CoreJiaOrdinaryThird.doubled_target_bound hΩ ⟨g, hg.symm⟩ hd0 hd2
    linarith
  have h6 : InMul 6 ν := inMul_six h2 h3
  -- the six-divisible bound forces `B < d/4`
  have hrs6 := relSup_le_of_six hU hS N G hcyc hN ν h6 d hd1 hd2 B henv hstair
  have hB4 : B < d / 4 := by
    by_contra hge
    push_neg at hge
    rw [max_eq_left hge] at hrs6
    linarith [le_trans (le_trans hFle hord) hrs6]
  have hd49 : d ≤ 4 / 9 := by linarith
  -- the target is divisible by twelve
  have h4 : InMul 4 ν := by
    refine inMul_of_budget hd0 (n := 4) (by norm_num) hJ ?_
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
    exact hB4
  have h12 : InMul 12 ν := inMul_twelve h4 h3
  -- the twelve-divisible bound forces `B < d/2 - 1/9`
  have hrs12 := relSup_le_of_twelve hU hS N G hcyc hN ν h12 d B hd1 hd49 henv hstair
  have hBlt : B < d / 2 - 1 / 9 := by
    by_contra hge
    push_neg at hge
    rw [max_eq_left hge] at hrs12
    linarith [le_trans (le_trans hFle hord) hrs12]
  obtain ⟨hd55, hB1⟩ := d_range hd1 hd2 henv hBlt
  obtain ⟨ξ, hξ, hξ2⟩ := inMul_of_twelve_three h12
  by_cases h3N : 3 ∣ Fintype.card G
  · -- enter the tower at the identity
    have hidker : Nat.card (AddMonoidHom.id G).ker = 3 ^ 0 := by
      rw [show (AddMonoidHom.id G).ker = ⊥ by
        ext g
        simp [AddMonoidHom.mem_ker]]
      simp
    have hIH : ∀ (K : Type) [AddCommGroup K] [Fintype K] (τ : G →+ K), Function.Surjective ⇑τ →
        Fintype.card K < Fintype.card G → ordinarySup (τ ν) d ≤ B := by
      intro K _ _ τ hτ hlt
      refine ordinarySup_le (by linarith) fun Ω' hΩ' => ?_
      refine ih (Fintype.card K) (by rw [← hN]; exact hlt) K (isAddCyclic_of_surjective τ hτ) rfl
        (τ ν) Ω' hΩ' d B hd1 hd2 henv ?_ ?_
      · intro J hJν
        have h := hJ (J.comap τ) (by simpa [AddSubgroup.mem_comap] using hJν)
        rwa [AddSubgroup.index_comap_of_surjective J hτ] at h
      · intro p hp hpK hpν
        have hdvd : p ∣ N := by
          rw [← hN, card_eq_ker_mul τ hτ]
          exact Dvd.dvd.mul_left hpK _
        exact hstair p hp hdvd (fun hc => hpν (CoreJiaR7.inMul_map τ hc))
    have := tower hU hS hΩ hξ.symm hξ2 h12 hd55 hd49 hB1 hB2 henv (by rw [hN]; exact hstair) hJ
      hIH (Fintype.card G) G (AddMonoidHom.id G) 0 rfl Function.surjective_id hidker
      (Or.inr ⟨rfl, h3N⟩)
    linarith
  · -- three-free: the relative bound is already `B`
    have := relSup_le_of_three_free hU hS N G hcyc hN (by rw [hN] at h3N; exact h3N) ν h12 d B
      hd1 hd49 henv hstair
    linarith [le_trans (le_trans hFle hord) this]

/-- **Theorem 8.221** with explicit conditions. -/
theorem upper_window (hU : UpperStab) (hS : ScalarRelM1S) {G : Type} [AddCommGroup G]
    [Fintype G] [IsAddCyclic G] {ν : G} {Ω : G → Set ℝ} (hΩ : TargetAdmissible Ω ν) {d B : ℝ}
    (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) (henv : envelope d ≤ B)
    (hJ : ∀ J : AddSubgroup G, ν ∉ J → d / (J.index : ℝ) ≤ B)
    (hP : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ¬ InMul p ν → stair p d ≤ B) :
    prefixMass Ω d ≤ B :=
  upper_core hU hS (Fintype.card G) G ‹IsAddCyclic G› rfl ν Ω hΩ d B hd1 hd2 henv hJ hP

/-- The ordinary capacity in the upper window. -/
theorem upper_capacity (hU : UpperStab) (hS : ScalarRelM1S) {G : Type} [AddCommGroup G]
    [Fintype G] [IsAddCyclic G] {ν : G} {d B : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2)
    (henv : envelope d ≤ B) (hJ : ∀ J : AddSubgroup G, ν ∉ J → d / (J.index : ℝ) ≤ B)
    (hP : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ¬ InMul p ν → stair p d ≤ B) :
    ordinarySup ν d ≤ B :=
  ordinarySup_le (by linarith [env_twelfth hd1, henv])
    fun Ω hΩ => upper_window hU hS hΩ hd1 hd2 henv hJ hP

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.upper_window
#print axioms Shortcut.W8UP.upper_capacity
