module
public import UnitST
public import PrefixGeometry
public import SubgroupUpper
public import OrdinaryPrice
public import A5Low.Main
public import A5H.OddWindow
public import OwnG1PositiveResidual
public import OwnA5CriticalResidual
public import A5LayerBudget
public import Mathlib.Data.Nat.Factorization.Basic
public import EarlyTargetAnchors

@[expose] public section


set_option autoImplicit false

open Set MeasureTheory

namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.A5Payment OwnSafeQuotient

/-- The remaining original A5 branch, after the checked window, density
and bottom-layer exits. The layers are those of the actual scored source. -/
def UnitPrimeRemainder : Prop :=
  ∀ (n : ℕ) [NeZero n] [NeZero (n * 5)] (hcop : n.Coprime 5), SmallerUpper (n * 5) →
    ∀ (ν : ZMod (n * 5)) (Ω : ZMod (n * 5) → Set ℝ), TargetAdmissible Ω ν →
    ¬5 ∣ ν.val →
    (∀ p : ℕ, p.Prime → p ∣ n * 5 → ¬p ∣ ν.val → p = 5) →
    ∀ d : ℝ, 1 / 3 < d → d ≤ 1 / 2 → (2 ∣ n ∨ 13 / 28 < d) →
      ¬HasSmallEligibleDivisor (n * 5) ν.val d →
      QuotientCritical ν (generatedPrefix Ω d) →
      (∀ g, (0 : ℝ) ∈ generatedPrefix Ω d g → g = 0) →
      ¬(HasLargeMinimum (generatedPrefix Ω d) d ∨ HasQualifiedSingleBand (generatedPrefix Ω d) ν d) →
      ¬HasScoredSubgroup (generatedPrefix Ω d) d →
      let D := primeFibreLayers hcop (generatedPrefix Ω d)
      let x := prefixMass (D 0) d
      (1 : ℝ) ∈ D 0 (ν.val : ZMod n) → 0 < x → x ≤ d / 2 →
      (x = d / 2 → 2 ∣ n ∧ ∀ τ ∈ D 4 (ν.val : ZMod n), 1 ≤ τ) →
      2 * cyclicCandidate n (ν.val : ZMod n).val d < x + prefixMass (D 4) d →
      prefixMass (generatedPrefix Ω d) d ≤ cyclicCandidate (n * 5) ν.val d



theorem primePower_split {q p : ℕ} [NeZero q] (hp : p.Prime) :
    ∃ n, 0 < n ∧ n.Coprime p ∧ q = n * p ^ (q.factorization p) :=
  ⟨ordCompl[p] q, Nat.ordCompl_pos p (NeZero.ne q),
    (Nat.coprime_ordCompl hp (NeZero.ne q)).symm, by
      rw [Nat.mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self q p).symm⟩

theorem unit_prime_repeated {q p : ℕ} [NeZero q]
    (ih : ∀ (n : ℕ) [NeZero n], n < q → n ∣ q →
      ∀ (ζ : ZMod n) (A : ZMod n → Set ℝ), TargetAdmissible A ζ →
        ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → prefixMass A s ≤ cyclicCandidate n ζ.val s)
    (hp : p.Prime) (hpq : p ^ 2 ∣ q)
    {ν : ZMod q} {Ω : ZMod q → Set ℝ} (hΩ : TargetAdmissible Ω ν)
    (hzero : ∀ x, (0 : ℝ) ∈ Ω x → x = 0) (hunit : ¬p ∣ ν.val)
    {d : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2) :
    prefixMass Ω d ≤ cyclicCandidate q ν.val d := by
  have he := (hp.pow_dvd_iff_le_factorization (NeZero.ne q)).mp hpq
  obtain ⟨n, hn, hcop, hq⟩ := primePower_split (q := q) hp
  obtain ⟨e, hepos, hfac⟩ : ∃ e, 0 < e ∧ q.factorization p = e + 1 :=
    ⟨q.factorization p - 1, by omega, by omega⟩
  rw [hfac] at hq
  subst q
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n * p ^ e) := ⟨(Nat.mul_pos hn (Nat.pow_pos hp.pos)).ne'⟩
  have hlt : n * p ^ e < n * p ^ (e + 1) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos hn (Nat.pow_pos hp.pos))
  have hdvd : n * p ^ e ∣ n * p ^ (e + 1) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact dvd_mul_right _ _
  exact (UnitST.repeated_unit_prime_prefix_le hp hepos hcop hΩ hzero hunit hd.le).trans
    (ordinarySup_le_candidate_of_divisor_upper (ih _ hlt hdvd) hdvd ν.val hd hdhalf)

/-- The previously checked G1 whole windows, on the original ordinary
object via the prime-fibre score equality and the literal candidate. -/
theorem unit_five_once_window {n : ℕ} [NeZero n] [NeZero (n * 5)]
    (ih : SmallerUpper (n * 5)) (hcop : n.Coprime 5)
    {ν : ZMod (n * 5)} {Ω : ZMod (n * 5) → Set ℝ} (hΩ : TargetAdmissible Ω ν)
    (hν : ¬5 ∣ ν.val) {d : ℝ} (hd : 0 ≤ d)
    (hwindow : d ≤ 1 / 3 ∨ (¬2 ∣ n ∧ d ≤ 13 / 28)) :
    prefixMass Ω d ≤ cyclicCandidate (n * 5) ν.val d := by
  have hp : Nat.Prime 5 := by decide
  have h5 := (hp.coprime_iff_not_dvd.mp hcop.symm)
  obtain ⟨D, hD, hm⟩ := prime_fibre_layers hp hcop hΩ d
  have hpay : layerMass 4 D d ≤ max (stair 5 d) (cyclicCandidate n (ν.val : ZMod n).val d) := by
    by_cases hlow : d ≤ 1 / 3
    · exact Erdos361.A5Low.low_window h5 hD hd hlow
    · obtain ⟨hodd, hhigh⟩ := hwindow.resolve_left hlow
      have ih' : SmallerUpper (5 * n) := by rwa [Nat.mul_comm 5 n]
      exact Erdos361.A5H.odd_window hodd h5 hD ih' (le_of_lt (lt_of_not_ge hlow)) hhigh
  rw [← hm]
  exact hpay.trans (max_le (prime_price_le_candidate hd hp (dvd_mul_left 5 n) hν)
    (by simpa only [ZMod.val_natCast] using candidate_divisor_le (r := ν.val) (dvd_mul_right n 5) hd))

private theorem unit_five_excess_layers {n : ℕ} [NeZero n] [NeZero (n * 5)]
    (ih : SmallerUpper (n * 5)) (hcop : n.Coprime 5)
    {ν : ZMod (n * 5)} {Ω : ZMod (n * 5) → Set ℝ} (hΩ : TargetAdmissible Ω ν)
    (hν : ¬5 ∣ ν.val) {d : ℝ} (hd : 1 / 3 < d) (hh : d ≤ 1 / 2)
    (hbad : cyclicCandidate (n * 5) ν.val d < prefixMass Ω d) :
    let D := primeFibreLayers hcop Ω
    let η : ZMod n := ν.val
    let x := prefixMass (D 0) d
    (1 : ℝ) ∈ D 0 η ∧ 0 < x ∧ x ≤ d / 2 ∧
      (x = d / 2 → 2 ∣ n ∧ ∀ τ ∈ D 4 η, 1 ≤ τ) ∧
      5 * cyclicCandidate (n * 5) ν.val d - 3 * cyclicCandidate n η.val d <
        x + prefixMass (D 4) d ∧
      (3 * d - 1) / 10 < prefixMass (D 4) d ∧
      prefixMass (D 4) d ≤ cyclicCandidate n η.val d := by
  let D := primeFibreLayers hcop Ω
  let η : ZMod n := ν.val
  have hd0 : 0 < d := by linarith
  have hp : Nat.Prime 5 := by decide
  have hspec : Layered 4 η D ∧ layerMass 4 D d = prefixMass Ω d :=
    primeFibreLayers_spec hp hcop hΩ d
  have ih' : SmallerUpper (5 * n) := by rwa [Nat.mul_comm 5 n]
  have hstair := prime_price_le_candidate hd0.le hp (dvd_mul_left 5 n) hν
  have hsmaller : cyclicCandidate n η.val d ≤ cyclicCandidate (n * 5) ν.val d := by
    simpa only [η, ZMod.val_natCast] using candidate_divisor_le (r := ν.val) (dvd_mul_right n 5) hd0.le
  have hex : max (stair 5 d) (cyclicCandidate n η.val d) < layerMass 4 D d :=
    hspec.2 ▸ (max_le hstair hsmaller).trans_lt hbad
  have hpos : 0 < prefixMass (D 0) d :=
    (((stair_nonneg 5 d).trans (le_max_left _ _)).trans_lt hex).trans_le
      (OwnG1.layerMass_le_bottom hspec.1 d)
  have hx : prefixMass (D 0) d ≤ d / 2 := by
    by_contra! h
    exact (not_lt_of_ge ((half_density hspec.1 ih' hd0 hh h).trans (le_max_left _ _))) hex
  have hboundary (heq : prefixMass (D 0) d = d / 2) : 2 ∣ n ∧ ∀ τ ∈ D 4 η, 1 ≤ τ := by
    constructor
    · by_contra hodd
      exact (not_lt_of_ge ((odd_half_density hodd hspec.1 ih' hd0 hh heq.ge).trans
        (le_max_left _ _))) hex
    · intro τ hτ
      by_contra! ht
      exact (not_lt_of_ge ((Erdos361.A5Equality.ii_half_density_equality hspec.1 hd0 hh heq
        ⟨τ, hτ, ht⟩).trans (le_max_left _ _))) hex
  have hends : 5 * cyclicCandidate (n * 5) ν.val d - 3 * cyclicCandidate n η.val d <
      prefixMass (D 0) d + prefixMass (D 4) d := by
    have hbudget := a5_layerMass_le_two_receivers hspec.1 ih' hd0 hh
    rw [hspec.2] at hbudget
    linarith
  have htop : (3 * d - 1) / 10 < prefixMass (D 4) d := by
    exact lt_of_not_ge fun h =>
      (not_lt_of_ge (a5_layerMass_le_of_small_top hspec.1 ih' hd.le hh h)) hex
  exact ⟨excess_forces_bottom_return hspec.1 ih' hd0 hh hex, hpos, hx, hboundary, hends, htop,
    a5_topMass_le_candidate hspec.1 ih' hd0 hh⟩

theorem unitPrimeStep_of_remainder (hcore : CoreJia)
    (hrest : UnitPrimeRemainder) : UnitPrimeStep := by
  intro q _ ih ν Ω hΩ hunit d hd hdhalf
  by_cases hsmall : HasSmallEligibleDivisor q ν.val d
  · exact prefixMass_le_candidate_of_small_divisor hΩ hd.le hdhalf hsmall
  have hgen := generatedPrefix_admissible hΩ hd
  rw [← generatedPrefix_mass hΩ d]
  by_cases hm : HasLargeMinimum (generatedPrefix Ω d) d ∨ HasQualifiedSingleBand (generatedPrefix Ω d) ν d
  · exact (prefixMass_le_envelope_of_minimum_exit hgen hd hdhalf hm).trans (le_max_left _ _)
  by_cases hsub : HasScoredSubgroup (generatedPrefix Ω d) d
  · exact prefixMass_le_candidate_of_scoredSubgroup hgen hd hdhalf hsub
      (fun m _ hlt _ ζ B hB => ih m hlt ζ B hB d hd hdhalf)
  by_contra hbad
  have hcrit := excess_forces_critical hgen ih hd hdhalf (lt_of_not_ge hbad)
  have hzero : ∀ g, (0 : ℝ) ∈ generatedPrefix Ω d g → g = 0 :=
    fun _ => zero_label_eq_zero_of_quotientCritical hgen hcrit
  by_cases hrepeated : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ q ∧ ¬p ∣ ν.val
  · obtain ⟨p, hp, hpq, hpν⟩ := hrepeated
    exact hbad (unit_prime_repeated (fun n _ hn _ => ih n hn) hp hpq hgen hzero hpν hd hdhalf)
  by_cases hlarge : ∃ n p : ℕ, p.Prime ∧ 7 ≤ p ∧ n.Coprime p ∧ q = n * p ∧ ¬p ∣ ν.val
  · obtain ⟨n, p, hp, hp7, hcop, rfl, hpν⟩ := hlarge
    let : NeZero n := ⟨fun hn => NeZero.ne (n * p) (by simp [hn])⟩
    exact hbad (unit_prime_once_ge_seven hcore ih hp hp7 hcop hgen hpν hd hdhalf)
  have hfive (p : ℕ) (hp : p.Prime) (hpq : p ∣ q) (hpν : ¬p ∣ ν.val) : p = 5 := by
    have he : q.factorization p = 1 := by
      have hpos := hp.factorization_pos_of_dvd (NeZero.ne q) hpq
      have hnot : ¬2 ≤ q.factorization p :=
        fun h => hrepeated ⟨p, hp, (hp.pow_dvd_iff_le_factorization (NeZero.ne q)).mpr h, hpν⟩
      omega
    obtain ⟨n, _, hcop, hq⟩ := primePower_split (q := q) hp
    rw [he, pow_one] at hq
    have hlt : p < 7 := lt_of_not_ge (fun h => hlarge ⟨n, p, hp, h, hcop, hq, hpν⟩)
    interval_cases p
    · exact (by norm_num at hp)
    · exact (by norm_num at hp)
    · exact (hsmall (Or.inl ⟨hpq, hpν⟩)).elim
    · exact (hsmall (Or.inr (Or.inl ⟨hpq, hpν⟩))).elim
    · exact (by norm_num at hp)
    · rfl
    · exact (by norm_num at hp)
  obtain ⟨p, hp, hpq, hpν⟩ := hunit
  have h := hfive p hp hpq hpν
  subst p
  have he : q.factorization 5 = 1 := by
    have hpos := hp.factorization_pos_of_dvd (NeZero.ne q) hpq
    have hnot : ¬2 ≤ q.factorization 5 := fun h =>
      hrepeated ⟨5, hp, (hp.pow_dvd_iff_le_factorization (NeZero.ne q)).mpr h, hpν⟩
    omega
  obtain ⟨n, hn, hcop, hq⟩ := primePower_split (q := q) hp
  rw [he, pow_one] at hq
  subst q
  let : NeZero n := ⟨hn.ne'⟩
  by_cases hlow : d ≤ 1 / 3
  · exact hbad (unit_five_once_window ih hcop hgen hpν hd.le (Or.inl hlow))
  have hwindow : 2 ∣ n ∨ 13 / 28 < d := by
    by_cases h : 2 ∣ n
    · exact Or.inl h
    exact Or.inr (lt_of_not_ge fun hh =>
      hbad (unit_five_once_window ih hcop hgen hpν hd.le (Or.inr ⟨h, hh⟩)))
  obtain ⟨hreturn, hpos, hh, hboundary, hends, _, _⟩ :=
    unit_five_excess_layers ih hcop hgen hpν (lt_of_not_ge hlow) hdhalf (lt_of_not_ge hbad)
  let D := primeFibreLayers hcop (generatedPrefix Ω d)
  let η : ZMod n := ν.val
  have hfirstTop : 2 * cyclicCandidate n η.val d < prefixMass (D 0) d + prefixMass (D 4) d := by
    have hc : cyclicCandidate n η.val d ≤ cyclicCandidate (n * 5) ν.val d := by
      simpa only [η, ZMod.val_natCast] using candidate_divisor_le (r := ν.val) (dvd_mul_right n 5) hd.le
    linarith
  exact hbad (hrest n hcop ih ν Ω hΩ hpν hfive d (lt_of_not_ge hlow)
    hdhalf hwindow hsmall hcrit hzero hm hsub hreturn
    hpos hh hboundary hfirstTop)




end Erdos361.Final

#print axioms Erdos361.Final.unit_prime_repeated
#print axioms Erdos361.Final.unit_five_once_window
#print axioms Erdos361.Final.unitPrimeStep_of_remainder
