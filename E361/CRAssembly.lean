module
public import CRPrefix
public import OwnCyclicCriticalReduction
public import A5Low.SmallH

@[expose] public section


set_option autoImplicit false

open Set

namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.A5Payment OwnSafeQuotient

theorem prefixMass_le_candidate_zero_target {q : ℕ} [NeZero q]
    {Ω : ZMod q → Set ℝ} (hΩ : TargetAdmissible Ω 0) {d : ℝ}
    (hd : 0 < d) (hdhalf : d ≤ 1 / 2) :
    prefixMass Ω d ≤ cyclicCandidate q (0 : ZMod q).val d := by
  simpa [cyclicCandidate_zero] using Erdos361.W0Closed.w0 Ω hΩ.toW0 d hd hdhalf


/-- An admissible model through a strictly smaller positive modulus bounds
the ordinary supremum there with the original candidate at the larger modulus. -/
theorem ordinarySup_le_candidate_of_divisor_upper {q n : ℕ} [NeZero n]
    (hupper : ∀ (ζ : ZMod n) (A : ZMod n → Set ℝ), TargetAdmissible A ζ →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → prefixMass A s ≤ cyclicCandidate n ζ.val s)
    (hnq : n ∣ q) (r : ℕ) {d : ℝ}
    (hd : 0 < d) (hdhalf : d ≤ 1 / 2) :
    ordinarySup (r : ZMod n) d ≤ cyclicCandidate q r d := by
  refine csSup_le (s := ordinaryValues (r : ZMod n) d) ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · exact (envelope_nonneg d).trans (le_max_left _ _)
  · exact (hupper (r : ZMod n) Ω hΩ d hd hdhalf).trans
      (by simpa only [ZMod.val_natCast] using candidate_divisor_le (r := r) hnq hd.le)


/-- Nontrivial actual zero-time labels force a safe strict quotient. -/
theorem zero_label_eq_zero_of_quotientCritical {q : ℕ} [NeZero q]
    {Ω : ZMod q → Set ℝ} {ν g : ZMod q} (hΩ : TargetAdmissible Ω ν)
    (hcrit : QuotientCritical ν Ω) (hg : (0 : ℝ) ∈ Ω g) : g = 0 := by
  by_contra hne
  let M : AddSubmonoid (ZMod q) :=
    { carrier := {x | (0 : ℝ) ∈ Ω x}
      zero_mem' := hΩ.origin
      add_mem' := fun hx hy => by simpa using hΩ.additive _ _ 0 0 hx hy }
  let H := AddSubgroup.closure (M : Set (ZMod q))
  have heH : H.toAddSubmonoid = M := by
    exact AddSubgroup.closure_toAddSubmonoid_of_finite.trans (AddSubmonoid.closure_eq M)
  have hmem (x : ZMod q) : x ∈ H ↔ (0 : ℝ) ∈ Ω x := by
    change x ∈ H.toAddSubmonoid ↔ x ∈ M
    rw [heH]
  have hgv : 0 < g.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero g).not.mpr hne)
  let m := g.val.gcd q
  have : NeZero m := ⟨(Nat.gcd_pos_of_pos_left q hgv).ne'⟩
  have hm : m ∣ q := Nat.gcd_dvd_right _ _
  have hmq : m < q := (Nat.gcd_le_left q hgv).trans_lt g.val_lt
  have hmH : (m : ZMod q) ∈ H := by
    have he := congrArg (fun a : ℤ => (a : ZMod q)) (Nat.gcd_eq_gcd_ab g.val q)
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero] at he
    rw [he, mul_comm, ← zsmul_eq_mul]
    exact H.zsmul_mem ((hmem g).mpr hg) _
  obtain ⟨y, hy, ht⟩ := hcrit m hm hmq
  have hcast : ZMod.castHom hm (ZMod m) (ν - y) = 0 := by
    rw [map_sub, hy, sub_self]
  have hdvd : m ∣ (ν - y).val := by
    apply (ZMod.natCast_eq_zero_iff _ m).mp
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hcast
  obtain ⟨k, hk⟩ := hdvd
  have hmul : ν - y = k • (m : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (ν - y), hk, Nat.cast_mul, nsmul_eq_mul, mul_comm]
  have h₀ : (0 : ℝ) ∈ Ω (ν - y) := by
    apply (hmem _).mp
    rw [hmul]
    exact H.nsmul_mem hmH k
  exact hΩ.avoids (by simpa using hΩ.additive (ν - y) y 0 1 h₀ ht)

/-- Eligible small divisors on the cutoffs paid by the original H bounds. -/
def HasSmallEligibleDivisor (q r : ℕ) (d : ℝ) : Prop :=
  (2 ∣ q ∧ ¬2 ∣ r) ∨ (3 ∣ q ∧ ¬3 ∣ r) ∨
    (4 ∣ q ∧ ¬4 ∣ r ∧ d ≤ 1 / 3) ∨ (5 ∣ q ∧ ¬5 ∣ r ∧ d ≤ 1 / 4)

open Erdos361.A5Low in
theorem prefixMass_le_candidate_of_small_divisor {q : ℕ} [NeZero q]
    {ν : ZMod q} {Ω : ZMod q → Set ℝ} (hΩ : TargetAdmissible Ω ν) {d : ℝ}
    (hd : 0 ≤ d) (hhalf : d ≤ 1 / 2) (h : HasSmallEligibleDivisor q ν.val d) :
    prefixMass Ω d ≤ cyclicCandidate q ν.val d := by
  by_cases h2 : 2 ∣ q ∧ ¬2 ∣ ν.val
  · exact (original_H_one hΩ hd (by linarith)).trans
      (divisor_price_le_candidate hd (by decide : 0 < 2) h2.1 h2.2)
  have c2 : 2 ∣ q → 2 ∣ ν.val := fun hq => by
    by_contra hn
    exact h2 ⟨hq, hn⟩
  by_cases h3 : 3 ∣ q ∧ ¬3 ∣ ν.val
  · exact (original_H_two_compatible (compat_two c2) hΩ hd (by linarith)).trans
      (divisor_price_le_candidate hd (by decide : 0 < 3) h3.1 h3.2)
  have c3 : 3 ∣ q → 3 ∣ ν.val := fun hq => by
    by_contra hn
    exact h3 ⟨hq, hn⟩
  have hfour (hq : 4 ∣ q) (hν : ¬4 ∣ ν.val) (hd' : d ≤ 1 / 3) :
      prefixMass Ω d ≤ cyclicCandidate q ν.val d :=
    (original_H_three (compat_six c2 c3) hΩ hd (by linarith)).trans
      (divisor_price_le_candidate hd (by decide : 0 < 4) hq hν)
  rcases h with h | h | ⟨hq, hν, hd'⟩ | ⟨hq, hν, hd'⟩
  · exact (h2 h).elim
  · exact (h3 h).elim
  · exact hfour hq hν hd'
  · by_cases h4 : 4 ∣ q → 4 ∣ ν.val
    · exact (original_H_four (compat_twelve c2 c3 h4) hΩ hd (by linarith)).trans
        (divisor_price_le_candidate hd (by decide : 0 < 5) hq hν)
    · obtain ⟨hq4, hν4⟩ := not_imp.mp h4
      exact hfour hq4 hν4 (by linarith)

/-- The unit-target part of the modulus induction still needs the unit prime
sources (including the repeated-prime branch), in their original scope. -/
def UnitPrimeStep : Prop :=
  ∀ (q : ℕ) [NeZero q], SmallerUpper q →
    ∀ (ν : ZMod q) (Ω : ZMod q → Set ℝ), TargetAdmissible Ω ν →
    (∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬p ∣ ν.val) →
    ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → prefixMass Ω d ≤ cyclicCandidate q ν.val d




#print axioms zero_label_eq_zero_of_quotientCritical
#print axioms prefixMass_le_candidate_of_small_divisor

end Erdos361.Final
