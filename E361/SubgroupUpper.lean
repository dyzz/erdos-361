module
public import CRAssembly
public import W0Lean.SmallCutoff

@[expose] public section


set_option autoImplicit false

open Set BigOperators

namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.A5Payment OwnSafeQuotient

private theorem stair_eq_div_of_below_second {p : ℕ} (hp : 2 ≤ p) {d : ℝ}
    (hd : 0 ≤ d) (hl : d ≤ 1 / ((p - 1 : ℕ) : ℝ)) : stair p d = d / p := by
  have hN : 0 ≤ ((p - 1 : ℕ) : ℝ) := by positivity
  unfold stair
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [hd]
  · intro j _ hj
    have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast (Nat.pos_of_ne_zero hj)
    exact max_eq_left (sub_nonpos.mpr (hl.trans (div_le_div_of_nonneg_right h₁ hN)))
  · simp [show 0 < p - 1 by omega]

private theorem scaled_stair_le_envelope {p : ℕ} (hp : 5 ≤ p) {d : ℝ}
    (hl : 1 / ((p - 1 : ℕ) : ℝ) ≤ d) (hd : 0 < d) (hh : d ≤ 1 / 2) :
    stair p d / p ≤ envelope d := by
  let N : ℝ := ((p - 1 : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < p - 1 by omega)
  have hNp : N + 1 = (p : ℝ) := by dsimp [N]; exact_mod_cast (show p - 1 + 1 = p by omega)
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  let T (j : ℕ) := N / 2 * (max 0 (d - ((j : ℝ) - 1) / N)) ^ 2
  have hstep (j : ℕ) : max 0 (d - (j : ℝ) / N) ≤ T j - T (j + 1) := by
    have e₁ : d - ((j : ℝ) - 1) / N = (d - (j : ℝ) / N) + 1 / N := by ring
    have e₂ : d - (((j + 1 : ℕ) : ℝ) - 1) / N = d - (j : ℝ) / N := by push_cast; ring
    simp only [T, e₁, e₂]
    by_cases hj : 0 ≤ d - (j : ℝ) / N
    · rw [max_eq_right hj, max_eq_right (by positivity)]
      have e : N / 2 * (d - (j : ℝ) / N + 1 / N) ^ 2 - N / 2 * (d - (j : ℝ) / N) ^ 2 =
          d - (j : ℝ) / N + 1 / (2 * N) := by field_simp; ring
      rw [e]
      exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_left (le_of_not_ge hj)]
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
      positivity
  have hsum : (∑ j ∈ Finset.range (p - 1), max 0 (d - (j : ℝ) / N)) ≤ 2 * N * d ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (p - 1), (T j - T (j + 1)) := Finset.sum_le_sum fun j _ => hstep j
      _ = T 0 - T (p - 1) := Finset.sum_range_sub' T (p - 1)
      _ ≤ T 0 := sub_le_self _ (by dsimp [T]; positivity)
      _ ≤ _ := by
        unfold T
        have ht : 0 ≤ d + 1 / N := by positivity
        simp only [Nat.cast_zero, zero_sub, neg_div, sub_neg_eq_add, max_eq_right ht]
        have hs : (d + 1 / N) ^ 2 ≤ (2 * d) ^ 2 := by
          apply pow_le_pow_left₀ ht
          change 1 / N ≤ d at hl
          linarith
        nlinarith only [mul_le_mul_of_nonneg_left hs hN.le]
  have hwide : d ^ 2 / 3 ≤ envelope d := by
    apply le_trans _ (Erdos361.W0SmallCutoff.rational_envelope_lower hd)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - d by linarith) (show 0 ≤ 2 * d + 4 by positivity)]
  refine le_trans ?_ hwide
  unfold stair
  change (∑ j ∈ Finset.range (p - 1), max 0 (d - (j : ℝ) / N)) / (p : ℝ) / (p : ℝ) ≤ _
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < p), div_le_iff₀ (by positivity : (0 : ℝ) < p)]
  have hs : 2 * N ≤ (p : ℝ) ^ 2 / 3 := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 5 by linarith) (show 0 ≤ (p : ℝ) - 1 by linarith)]
  nlinarith only [hsum, mul_le_mul_of_nonneg_right hs (sq_nonneg d)]

/-- Candidate comparison for genuine subgroup restriction, including unit
prime stairs that become eligible only in the subgroup. -/
theorem subgroup_candidate_le {m k r : ℕ} (hk : 0 < k) {d : ℝ}
    (hd : 0 < d) (hh : d ≤ 1 / 2) :
    cyclicCandidate m r d / k ≤ cyclicCandidate (k * m) (k * r) d := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnon : 0 ≤ cyclicCandidate (k * m) (k * r) d :=
    (envelope_nonneg _).trans (le_max_left _ _)
  have hdiv (j : ℕ) (hj : 0 < j) (hjm : j ∣ m) (hjr : ¬j ∣ r) :
      d / (j : ℝ) / (k : ℝ) ≤ cyclicCandidate (k * m) (k * r) d := by
    have he := divisor_price_le_candidate hd.le (Nat.mul_pos hk hj)
      (Nat.mul_dvd_mul_left k hjm) (fun h => hjr (Nat.dvd_of_mul_dvd_mul_left hk h))
    rwa [Nat.cast_mul, mul_comm (k : ℝ), ← div_div] at he
  unfold cyclicCandidate at ⊢
  rw [← max_div_div_right hkR.le]
  apply max_le
  · exact (div_le_self (envelope_nonneg _) hk₁).trans (le_max_left _ _)
  rw [div_le_iff₀ hkR]
  apply csSup_le (s := cyclicValues m r d) ⟨0, Or.inl (Or.inl rfl)⟩
  rintro x ((rfl | ⟨j, hj, hjm, hjr, rfl⟩) | ⟨p, hp, hpm, hpr, rfl⟩)
  · exact mul_nonneg hnon hkR.le
  · exact (div_le_iff₀ hkR).mp (hdiv j hj hjm hjr)
  by_cases hpk : p ∣ k
  · by_cases hl : d ≤ 1 / ((p - 1 : ℕ) : ℝ)
    · rw [stair_eq_div_of_below_second hp.two_le hd.le hl]
      exact (div_le_iff₀ hkR).mp (hdiv p hp.pos hpm hpr)
    have hp5 : 5 ≤ p := by
      by_contra! hsmall
      have hcases : p = 2 ∨ p = 3 ∨ p = 4 := by have := hp.two_le; omega
      rcases hcases with rfl | rfl | rfl
      · apply hl; norm_num; linarith
      · apply hl; norm_num; linarith
      · norm_num at hp
    have hkp : (p : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk hpk
    have hs := div_le_div_of_nonneg_left (by unfold stair; positivity : 0 ≤ stair p d)
      (by positivity : (0 : ℝ) < p) hkp
    exact (div_le_iff₀ hkR).mp (hs.trans ((scaled_stair_le_envelope hp5 (le_of_not_ge hl) hd hh).trans
      (le_max_left _ _)))
  · have hs : stair p d ≤ cyclicCandidate (k * m) (k * r) d :=
      (le_csSup (cyclicValues_bdd _ _ hd.le)
        (Or.inr ⟨p, hp, dvd_mul_of_dvd_right hpm k,
          fun h => (hp.dvd_mul.mp h).elim hpk hpr, rfl⟩)).trans (le_max_right _ _)
    exact (div_le_iff₀ hkR).mp ((div_le_self (by unfold stair; positivity : 0 ≤ stair p d) hk₁).trans hs)

/-- The scored measure is carried by the actual subgroup of multiples of
`k`. Outside labels may still have null atoms or future points. -/
def HasScoredSubgroup {q : ℕ} (Ω : ZMod q → Set ℝ) (d : ℝ) : Prop :=
  ∃ k m : ℕ, 2 ≤ k ∧ 0 < m ∧ q = k * m ∧
    ∀ g : ZMod q, ¬k ∣ g.val → intervalMass (Ω g) d = 0

def subgroupEmbed (k m : ℕ) [NeZero m] : ZMod m →+ ZMod (k * m) where
  toFun g := ((k * g.val : ℕ) : ZMod (k * m))
  map_zero' := by simp
  map_add' g h := by
    change ((k * (g + h).val : ℕ) : ZMod (k * m)) = ↑(k * g.val) + ↑(k * h.val)
    rw [ZMod.val_add, ← Nat.cast_add, ← Nat.mul_add, ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq (g.val + h.val) m).mul_left' k

theorem subgroupEmbed_val {k m : ℕ} [NeZero m] (hk : 0 < k) (g : ZMod m) :
    (subgroupEmbed k m g).val = k * g.val :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left g.val_lt hk)

theorem subgroupEmbed_preimage {k m : ℕ} [NeZero m] [NeZero (k * m)]
    (hk : 0 < k) (g : ZMod (k * m)) (hg : k ∣ g.val) :
    ∃ x : ZMod m, subgroupEmbed k m x = g := by
  obtain ⟨r, hr⟩ := hg
  have hrm : r < m := by
    have hlt := g.val_lt
    rw [hr] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  refine ⟨(r : ZMod m), ZMod.val_injective _ ?_⟩
  rw [subgroupEmbed_val hk, ZMod.val_natCast_of_lt hrm, hr]

/-- Restrict the original fibers to the subgroup. Preserve the target and
exactly account for the changed denominator before applying induction. -/
theorem prefixMass_le_candidate_of_scoredSubgroup
    {q : ℕ} [NeZero q] {Ω : ZMod q → Set ℝ} {ν : ZMod q}
    (hΩ : TargetAdmissible Ω ν) {d : ℝ} (hd : 0 < d) (hh : d ≤ 1 / 2)
    (hsub : HasScoredSubgroup Ω d)
    (hsmaller : ∀ (m : ℕ) [NeZero m], m < q → m ∣ q → ∀ (ζ : ZMod m) (B : ZMod m → Set ℝ),
      TargetAdmissible B ζ → prefixMass B d ≤ cyclicCandidate m ζ.val d) :
    prefixMass Ω d ≤ cyclicCandidate q ν.val d := by
  classical
  obtain ⟨k, m, hk, hm, rfl, hsupport⟩ := hsub
  have hk0 : 0 < k := by omega
  let : NeZero m := ⟨hm.ne'⟩
  let f := subgroupEmbed k m
  have hinj : Function.Injective f := by
    intro x y he
    have hv := congrArg ZMod.val he
    change (subgroupEmbed k m x).val = (subgroupEmbed k m y).val at hv
    simp only [subgroupEmbed_val hk0] at hv
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hk0 hv)
  let B : ZMod m → Set ℝ := fun g => Ω (f g)
  have hmass : prefixMass Ω d = prefixMass B d / k := by
    have hsum : (∑ g : ZMod (k * m), intervalMass (Ω g) d) = ∑ g : ZMod m, intervalMass (B g) d := by
      calc
        _ = ∑ g ∈ Finset.univ.image f, intervalMass (Ω g) d := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro g _ hnot
          apply hsupport g
          intro hg
          obtain ⟨x, hx⟩ := subgroupEmbed_preimage hk0 g hg
          exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
        _ = _ := Finset.sum_image (fun _ _ _ _ h => hinj h)
    rw [prefixMass, ZMod.card, hsum, prefixMass, ZMod.card, div_div, Nat.cast_mul, mul_comm (k : ℝ)]
  by_cases hν : k ∣ ν.val
  swap
  · rw [hmass]
    exact (div_le_div_of_nonneg_right (prefixMass_le B hd.le) (by positivity)).trans
      (divisor_price_le_candidate hd.le hk0 (dvd_mul_right k m) hν)
  obtain ⟨ζ, hζ⟩ := subgroupEmbed_preimage hk0 ν hν
  have hv : ν.val = k * ζ.val := by
    rw [← hζ, subgroupEmbed_val hk0]
  have hB : TargetAdmissible B ζ := by
    refine ⟨fun g => hΩ.nonnegative (f g), fun g => hΩ.closed (f g), ?_, ?_, ?_⟩
    · simpa [B] using hΩ.origin
    · intro g h s t hs ht
      simpa [B] using hΩ.additive (f g) (f h) s t hs ht
    · change (1 : ℝ) ∉ Ω (subgroupEmbed k m ζ)
      rw [hζ]
      exact hΩ.avoids
  have hlt : m < k * m := by nlinarith
  have h := hsmaller m hlt (dvd_mul_left m k) ζ B hB
  rw [hmass, hv]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (subgroup_candidate_le hk0 hd hh)

end Erdos361.Final

#print axioms Erdos361.Final.subgroup_candidate_le
#print axioms Erdos361.Final.prefixMass_le_candidate_of_scoredSubgroup
