module
public import Mathlib.Tactic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Data.Nat.Factorization.Basic
public import A5Payment.FourComparison

@[expose] public section


set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.Final Erdos361.W0Contract

theorem divisor_price_le_candidate {n r k : ℕ} {d : ℝ} (hd : 0≤d)
    (hk : 0<k) (hkn : k∣n) (hkr : ¬k∣r) : d/(k:ℝ)≤cyclicCandidate n r d := by
  apply le_trans _ (le_max_right _ _)
  apply le_csSup (cyclicValues_bdd n r hd)
  exact Or.inl (Or.inr ⟨k,hk,hkn,hkr,rfl⟩)

theorem prime_price_le_candidate {n r p : ℕ} {d : ℝ} (hd : 0≤d)
    (hp : p.Prime) (hpn : p∣n) (hpr : ¬p∣r) : stair p d≤cyclicCandidate n r d := by
  apply le_trans _ (le_max_right _ _)
  apply le_csSup (cyclicValues_bdd n r hd)
  exact Or.inr ⟨p,hp,hpn,hpr,rfl⟩

/-- Literal candidate comparison: only divisors 2 and 3 need individual
attention below 4, so no decomposition into valuation cases is required. -/
theorem four_candidate_le (n r : ℕ) {d : ℝ} (hd : 0≤d) (hr4 : r%4=2) :
    cyclicCandidate (n*4) r d≤max (cyclicCandidate n (r%n) d) (d/4) := by
  have h2r : 2∣r := Nat.dvd_of_mod_eq_zero (by omega)
  apply max_le
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · apply csSup_le (s := cyclicValues (n*4) r d) ⟨0,Or.inl (Or.inl rfl)⟩
    rintro x ((rfl | ⟨k,hk,hkq,hkr,rfl⟩) | ⟨p,hp,hpq,hpr,rfl⟩)
    · exact (by positivity : (0:ℝ)≤d/4).trans (le_max_right _ _)
    · by_cases hk4 : 4≤k
      · apply (div_le_div_of_nonneg_left hd (by norm_num : (0:ℝ)<4) (by exact_mod_cast hk4)).trans
        exact le_max_right _ _
      · have hk1 : k≠1 := by intro he; subst k; exact hkr (one_dvd r)
        have hk2 : k≠2 := by intro he; subst k; exact hkr h2r
        have hk3 : k=3 := by omega
        subst k
        have hkn : 3∣n := (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp hkq |>.resolve_right (by decide)
        have hmod : ¬3∣r%n := fun hh => hkr ((Nat.dvd_mod_iff hkn).mp hh)
        exact (divisor_price_le_candidate hd (by norm_num) hkn hmod).trans (le_max_left _ _)
    · have hp2 : p≠2 := by intro he; subst p; exact hpr h2r
      have hp4 : ¬p∣4 := by
        intro hh
        have hle := Nat.le_of_dvd (by norm_num : 0<4) hh
        interval_cases p <;> norm_num at *
      have hpn : p∣n := hp.dvd_mul.mp hpq |>.resolve_right hp4
      have hmod : ¬p∣r%n := fun hh => hpr ((Nat.dvd_mod_iff hpn).mp hh)
      exact (prime_price_le_candidate hd hp hpn hmod).trans (le_max_left _ _)

/-- The actual CRT target retains both residue guards. -/
theorem crt_target_residues {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 4) (η : ZMod n) :
    let r := ((ZMod.chineseRemainder hcop).symm (η,2)).val
    r%n=η.val ∧ r%4=2 := by
  let ν := (ZMod.chineseRemainder hcop).symm (η,2)
  have he := (ZMod.chineseRemainder hcop).apply_symm_apply (η,2)
  have hn : (ν.val : ZMod n)=η := by
    have hh := congrArg Prod.fst he
    simpa [ZMod.chineseRemainder,ν] using hh
  have h4 : (ν.val : ZMod 4)=2 := by
    have hh := congrArg Prod.snd he
    simpa [ZMod.chineseRemainder,ν] using hh
  have hvn := congrArg ZMod.val hn
  have hv4 := congrArg ZMod.val h4
  simp only [ZMod.val_natCast] at hvn hv4
  have htwo : (2:ZMod 4).val=2 := by decide
  rw [htwo] at hv4
  exact ⟨hvn,hv4⟩

/-- Actual four-label mass payment in the original candidate, with all target
and modulus guards proved rather than supplied as a consumer hypothesis. -/
theorem four_original_budget {n : ℕ} [NeZero n] (hcop : Nat.Coprime n 4)
    {η : ZMod n} {D : ℕ → ZMod n → Set ℝ} (hD : Layered 4 η D)
    (ih : SmallerUpper (5*n)) {d : ℝ} (hd : 0<d) (hdmax : d≤1/2) :
    prefixMass (D 0) d+2*prefixMass (D 2) d+prefixMass (D 4) d ≤
      4*max (cyclicCandidate n η.val d) (d/4) := by
  have hres := crt_target_residues hcop η
  have hc := four_candidate_le n ((ZMod.chineseRemainder hcop).symm (η,2)).val hd.le hres.2
  rw [hres.1] at hc
  have hh := fourCyclic_induction hcop hD ih hd hdmax
  linarith

#print axioms four_original_budget
end Erdos361.A5Payment
