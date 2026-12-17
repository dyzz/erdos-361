module
public import Erdos361.Paper.UpperThree
public import Erdos361.Paper.SafeDivisor
public import Erdos361.Paper.Budget
public import Erdos361.Paper.Statements

@[expose] public section


/-!
# §9: quotients of order prime to 3 (`lem:up-coprime3`)

For `3 ∤ |G|`, `ν ∈ 2G` and an admissible budget `B` on `1/3 ≤ d ≤ 1/2`, `R⁺_G(ν;d) ≤ B`.

* `low_claim`: the claim `μ(P[s]) + μ(J₀[s]) ≤ s/2` for a target in `6H` at time `1/2 ≥ 3s`;
* `two_kernel`: one step along a subgroup of order 2;
* `relSup_coprime_three`: the induction on the group order.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource InMul relSup safe)
open CoreJiaR7Counted
open Shortcut.W8UP

namespace Erdos361.Paper

/-! ## The claim on the short interval -/

/-- Let `A ⊆ P`, with no points of `A` and `P` summing to `(1/2, θ)`, `θ ∈ 6H`.  Then
`μ(P[s]) + μ(A[s]) ≤ s/2` for `0 < s ≤ 1/6`: after rescaling time by two, `A` lies in the safe set
of `P` for the target `(1, θ)`, and the safe divisor bound applies at the cutoff `2s ≤ 1/3`. -/
theorem low_claim {H : Type} [AddCommGroup H] [Fintype H] {P A : H → Set ℝ} (hP : RelSource P)
    (hAP : ∀ q, A q ⊆ P q) {θ : H} (hθ : InMul 6 θ)
    (hno : ∀ g s, s ∈ A g → 1 / 2 - s ∉ P (θ - g)) {s : ℝ} (hs : 0 < s) (hs6 : s ≤ 1 / 6)
    {t₀ : ℝ} {g₀ : H} (ht₀ : t₀ ∈ A g₀) (hts : t₀ ≤ 1 / 2 - s) :
    prefixMass P s + prefixMass A s ≤ s / 2 := by
  rcases (CoreJia.prefixMass_nonneg A s).eq_or_lt with hz | hz
  · have := half_of_hole hP (h := s) (t := 1 / 2 - t₀) hs.le (by linarith) (hno g₀ t₀ ht₀)
    linarith
  -- rescale time by two
  set N : H → Set ℝ := fun g => (fun y => (1 / 2 : ℝ) * y) ⁻¹' (P g) with hN
  have hNr : RelSource N := scaled_rel hP (by norm_num)
  have hsub : ∀ g, (fun y => (1 / 2 : ℝ) * y) ⁻¹' (A g) ⊆ safe N θ g := fun g t ht =>
    ⟨hAP g ht, fun hc => hno g _ ht (by
      rw [show (1 : ℝ) / 2 - 1 / 2 * t = 1 / 2 * (1 - t) by ring]; exact hc)⟩
  have scN := prefixMass_scaled P (τ := (1 / 2 : ℝ)) (by norm_num) s
  have scA := prefixMass_scaled A (τ := (1 / 2 : ℝ)) (by norm_num) s
  rw [show s / (1 / 2 : ℝ) = 2 * s by ring] at scN scA
  rw [← hN] at scN
  have hmono := prefixMass_mono_set hsub (2 * s)
  obtain ⟨hin, hout⟩ := safe_divisor hNr (η := θ) (by linarith : 0 < 2 * s) (by linarith) (n := 3)
    (by push_cast; linarith)
  set K := labels N (2 * s)
  suffices h : (prefixMass N (2 * s) + prefixMass (safe N θ) (2 * s)) / 2 ≤ 2 * s / 4 by linarith
  by_cases hθK : θ ∈ K
  · refine (hin hθK).trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) ?_)
    have := one_le_index K
    push_cast; linarith
  · -- a subgroup of index at most 3 contains `6H`
    refine (hout hθK).trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) ?_)
    have hi0 : 0 < K.index := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
    suffices h4 : 4 ≤ K.index by exact_mod_cast h4
    by_contra h4
    have h6 : K.index ∣ 6 := by
      have : K.index < 4 := by omega
      interval_cases K.index <;> norm_num
    obtain ⟨m, hm⟩ := h6
    obtain ⟨g, rfl⟩ := hθ
    rw [hm, mul_comm, mul_nsmul'] at hθK
    exact hθK (K.nsmul_mem (K.nsmul_index_mem g) m)

/-! ## Kernels of order 2 -/

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

theorem two_kernel {π : G →+ H} (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2)
    (h3 : ¬ 3 ∣ Fintype.card H) {ν : G} (hν : InMul 2 ν) {d B : ℝ} (hd1 : 1 / 3 ≤ d)
    (hd2 : d ≤ 1 / 2) (hPay : Pays ν d B) (hH : relSup (π ν) d ≤ B) : relSup ν d ≤ B := by
  have hL := upLow_of_env hd1 hd2 hPay.env
  have hd0 := hL.d_pos
  have hB0 := hL.B_pos
  refine relSup_le hB0.le fun M hM hJ => ?_
  by_contra hcon
  push Not at hcon
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hP : RelSource (layer π M 0) := layer_rel hM hp
  have hMm : ∀ g, MeasurableSet (M g) := fun g => (hM.closed g).measurableSet
  -- the four masses
  have hex := exact_S (d := d) (η := ν) hπ hM
  rw [hk] at hex
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat] at hex
  have hu := V0_pos hπ hM hJ
  have hb : 2 * B < L π M d 0 := by
    by_contra hn
    push Not at hn
    have := qt hπ hM (η := ν) hd0.le (by linarith)
    have := max_le (by linarith : 2 * relSup (π ν) d ≤ 2 * B) hn
    linarith
  have hw : V π M ν d 1 = 0 := by
    rcases (V_nonneg (π := π) (M := M) (η := ν) (d := d) 1).eq_or_lt with h | h
    · exact h.symm
    · have := pair_safe hM hd0.le (by linarith) (r := 1) (by omega) h
      rw [hk] at this
      norm_num at this
      linarith
  have hαm : ∀ r q, MeasurableSet (layer π (safe M ν) r q) :=
    layer_measurable π (safe_measurable hM)
  -- `x > 0` is impossible by full-fibre reflection
  have hx : L π M d 1 = 0 := by
    rcases (L_nonneg (π := π) (M := M) (d := d) 1).eq_or_lt with h | h
    · exact h.symm
    exfalso
    have hpair := pair_le hP hd1 hd2 (by unfold L at hb; linarith [hL.c1])
      (label_of_relSup hd0.le hH (by unfold L at hb; linarith)) (hαm 0)
      (layer_measurable π hMm 1)
      (fun q t ht _ => layer_mono_source π (CoreJiaR7.safe_subset M ν) 0 q ht)
      (fun q t ht _ => layer_anti π M (Nat.zero_le 1) q ht) hu h
      (fun g k s t hs ht _ _ => safe_top hp hM (by rw [hk]) hs ht)
    have c2 := hL.c2
    have c3 := hL.c3
    unfold Pi at hpair
    unfold L V at *
    rcases max_cases 0 (d - 2 * prefixMass (layer π M 0) d) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rw [e] at hpair <;> linarith
  have hbu : 4 * B < L π M d 0 + V π M ν d 0 := by linarith
  -- the half target
  have hhalf : ∀ ξ : G, 2 • ξ = ν → ∀ g s, s ∈ layer π (safe M ν) 0 g →
      1 / 2 - s ∉ layer π M 0 (π ξ - g) := fun ξ hξ g s hs hc =>
    short_point hM hp.pos (g₁ := ξ) (by rw [hk]; exact hξ) hs (by
      rw [hk, Nat.cast_ofNat]; exact hc)
  rcases le_or_gt (d / 4) B with hB4 | hB4
  · -- `b > d/2`: a ray
    obtain ⟨ξ, hξ⟩ := hν
    have hc := conductor hM hp hd0 (by linarith)
    have e1 := prefix_full (H := H) (a := d) (b := 1 / 2) hd0.le hc (by linarith) hd2
    have e2 := reflect_pair (hαm 0) (layer_measurable π hMm 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (π ξ) (fun h a b ha hb _ _ hab => hhalf ξ hξ h a ha (by
        rw [show (1 : ℝ) / 2 - a = b by linarith]; exact hb))
    have e3 := CoreJia.prefixMass_monotone (layer π (safe M ν) 0) hd2
    unfold L V at *
    linarith
  · -- the target is a fourth multiple, hence its half lies in `6H`
    have hlt : d < 1 / 2 := by
      by_contra hn
      linarith [hL.right]
    obtain ⟨g, hg⟩ := inMul_of_budget hd0 (n := 4) (by norm_num) hPay.index (by
      rw [Nat.cast_ofNat]; exact hB4)
    have hξ : 2 • (2 • g) = ν := by rw [← mul_nsmul]; exact hg
    have hθ : InMul 6 (π (2 • g)) := by
      obtain ⟨y, hy⟩ := inMul_of_not_dvd Nat.prime_three h3 (π g)
      exact ⟨y, by rw [show 6 = 3 * 2 by rfl, mul_nsmul, hy, map_nsmul]⟩
    obtain ⟨g₀, t₀, ht₀, htd⟩ := exists_point_of_pos hu
    have hA := low_claim hP (fun q => layer_mono_source π (CoreJiaR7.safe_subset M ν) 0 q) hθ
      (hhalf _ hξ) (s := 1 / 2 - d) (by linarith) (by linarith) ht₀
      (by linarith [htd.2])
    have hwin := reflect_window (hαm 0) (layer_measurable π hMm 0) (a := 1 / 2 - d) (c := d)
      (τ := 1 / 2) (by linarith) (by ring) (π (2 • g)) (fun g s t hs ht _ _ hst =>
        hhalf _ hξ g s hs (by rw [show (1 : ℝ) / 2 - s = t by linarith]; exact ht))
    have s1 := prefixMass_split (layer π M 0) (1 / 2 - d) d
    have s2 := prefixMass_split (layer π (safe M ν) 0) (1 / 2 - d) d
    have c4 := hL.c4
    unfold L V at *
    linarith

/-! ## The induction -/

/-- **Quotients of order prime to 3** (`lem:up-coprime3`). -/
theorem relSup_coprime_three (hS : ScalarRelative) (hU : UpperKernel) {d B : ℝ} (hd1 : 1 / 3 ≤ d)
    (hd2 : d ≤ 1 / 2) : ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = N →
      ¬ 3 ∣ N → ∀ ν : G, InMul 2 ν → Pays ν d B → relSup ν d ≤ B := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hN h3 ν hν hP
  have hd0 : 0 < d := by linarith
  by_cases hN1 : N = 1
  · exact ((relSup_le_unit (hN.trans hN1) ν hd0.le).trans (hS d hd0 hd2)).trans hP.env
  -- a kernel of prime order and the induction hypothesis on the quotient
  have key : ∀ p : ℕ, p.Prime → p ∣ N → ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H)
      (π : G →+ H), Function.Surjective π ∧ Nat.card π.ker = p ∧ ¬ 3 ∣ Fintype.card H ∧
      relSup (π ν) d ≤ B := by
    intro p hp hpN
    obtain ⟨H, _, _, π, hs, hk, he⟩ := exists_kernel (G := G) hp (hN ▸ hpN)
    have hposH : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
    have hNH : N = p * Fintype.card H := hN ▸ he
    have h3H : ¬ 3 ∣ Fintype.card H := fun h => h3 (hNH ▸ h.mul_left p)
    exact ⟨H, _, _, π, hs, hk, h3H, ih _ (hNH ▸ lt_mul_of_one_lt_left hposH hp.one_lt) H rfl h3H
      (π ν) (CoreJiaR7.inMul_map π hν) (hP.map π hs)⟩
  by_cases h2 : 2 ∣ N
  · obtain ⟨H, _, _, π, hs, hk, h3H, hH⟩ := key 2 Nat.prime_two h2
    exact two_kernel hs hk h3H hν hd1 hd2 hP hH
  · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hN1
    obtain ⟨H, _, _, π, hs, hk, -, hH⟩ := key p hp hpN
    have hp5 : 5 ≤ p := by
      have h2' : p ≠ 2 := fun h => h2 (h ▸ hpN)
      have h3' : p ≠ 3 := fun h => h3 (h ▸ hpN)
      have := hp.two_le
      by_contra hlt
      obtain rfl : p = 4 := by omega
      exact absurd hp (by norm_num)
    have h6 : Nat.Coprime N 6 :=
      Nat.Coprime.mul_right (n := 3) (m := 2)
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
    refine (hU p hp hp5 G H π hs hk (hN ▸ h6) ν d hd1 hd2).trans (max_le hH ?_)
    split_ifs with ha
    · exact hP.env
    · exact hP.prime p hp (hN ▸ hpN) ha

end Erdos361.Paper
end

#print axioms Erdos361.Paper.low_claim
#print axioms Erdos361.Paper.two_kernel
#print axioms Erdos361.Paper.relSup_coprime_three
