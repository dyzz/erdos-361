module
public import Shortcut.W8UP.Core3

@[expose] public section


/-! # Walking up the tower of three-power kernels

The triples of one kernel add up to the whole family (`mass_le_of_triples`); the tower
recursion either finds a kernel whose image mass exceeds `2B` — and then runs the one-kernel
or the three-layer argument — or reaches a three-free quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource InMul relSup safe)
open CoreJiaR7Counted

namespace Shortcut.W8UP

variable {G H Q : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [AddCommGroup Q] [Fintype Q]

/-! ## Splitting the layers into triples -/

theorem sum_triples (f : ℕ → ℝ) (l : ℕ) :
    ∑ i ∈ Finset.range l, (f i + f (2 * l - 1 - i) + f (3 * l - 1 - i))
      = ∑ j ∈ Finset.range (3 * l), f j := by
  have h1 : ∑ i ∈ Finset.range l, f (2 * l - 1 - i) = ∑ i ∈ Finset.range l, f (l + i) := by
    rw [← Finset.sum_range_reflect (fun i => f (l + i)) l]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    omega
  have h2 : ∑ i ∈ Finset.range l, f (3 * l - 1 - i) = ∑ i ∈ Finset.range l, f (2 * l + i) := by
    rw [← Finset.sum_range_reflect (fun i => f (2 * l + i)) l]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    omega
  have h3 : ∑ j ∈ Finset.range (3 * l), f j = ∑ i ∈ Finset.range l, f i
      + ∑ i ∈ Finset.range l, f (l + i) + ∑ i ∈ Finset.range l, f (2 * l + i) := by
    rw [show 3 * l = l + (l + l) by ring, Finset.sum_range_add, Finset.sum_range_add]
    have : ∑ i ∈ Finset.range l, f (l + (l + i)) = ∑ i ∈ Finset.range l, f (2 * l + i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      omega
    rw [this]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3]

theorem mass_le_of_triples {Ω : G → Set ℝ} (hΩm : ∀ g, MeasurableSet (Ω g)) {σ : G →+ H}
    (hσ : Function.Surjective σ) {l : ℕ} (hl : 0 < l) (hker : Nat.card σ.ker = 3 * l) {d B : ℝ}
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ l → prefixMass (layer σ Ω (i - 1)) d
      + prefixMass (layer σ Ω (2 * l - i)) d + prefixMass (layer σ Ω (3 * l - i)) d ≤ 3 * B) :
    prefixMass Ω d ≤ B := by
  have hex := exact σ hσ hΩm d
  rw [hker] at hex
  have hsum := sum_triples (fun j => prefixMass (layer σ Ω j) d) l
  have hle : ∑ i ∈ Finset.range l, (prefixMass (layer σ Ω i) d
      + prefixMass (layer σ Ω (2 * l - 1 - i)) d + prefixMass (layer σ Ω (3 * l - 1 - i)) d)
      ≤ (l : ℝ) * (3 * B) := by
    have hterm : ∀ i ∈ Finset.range l, prefixMass (layer σ Ω i) d
        + prefixMass (layer σ Ω (2 * l - 1 - i)) d
        + prefixMass (layer σ Ω (3 * l - 1 - i)) d ≤ 3 * B := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hh := h (i + 1) (by omega) (by omega)
      rw [show i + 1 - 1 = i from rfl, show 2 * l - (i + 1) = 2 * l - 1 - i from by omega,
        show 3 * l - (i + 1) = 3 * l - 1 - i from by omega] at hh
      exact hh
    calc ∑ i ∈ Finset.range l, (prefixMass (layer σ Ω i) d
            + prefixMass (layer σ Ω (2 * l - 1 - i)) d
            + prefixMass (layer σ Ω (3 * l - 1 - i)) d)
        ≤ ∑ _i ∈ Finset.range l, (3 * B) := Finset.sum_le_sum hterm
      _ = (l : ℝ) * (3 * B) := by rw [Finset.sum_const, Finset.card_range]; ring
  rw [hsum, hex] at hle
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  push_cast at hle
  nlinarith [hle]

/-! ## Composite kernels -/

theorem ker_comp_card {σ : G →+ H} {π : H →+ Q} (hσ : Function.Surjective σ)
    (hπ : Function.Surjective π) :
    Nat.card (π.comp σ).ker = Nat.card σ.ker * Nat.card π.ker := by
  have hc : Function.Surjective ⇑(π.comp σ) := by
    simpa [AddMonoidHom.coe_comp] using hπ.comp hσ
  have h1 := card_eq_ker_mul σ hσ
  have h2 := card_eq_ker_mul π hπ
  have h3 := card_eq_ker_mul (π.comp σ) hc
  have hQ : 0 < Fintype.card Q := Fintype.card_pos
  rw [h2, ← mul_assoc, h3] at h1
  exact Nat.eq_of_mul_eq_mul_right hQ h1

/-! ## Small stairs -/

theorem stair_two {d : ℝ} (hd : 0 ≤ d) : stair 2 d = d / 2 := by
  unfold stair
  norm_num [Finset.sum_range_succ, max_eq_right hd]

theorem stair_three {d : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ 1 / 2) : stair 3 d = d / 3 := by
  unfold stair
  rw [show (3 : ℕ) - 1 = 2 from rfl]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  rw [max_eq_right hd, max_eq_left (by norm_num; linarith)]
  ring

theorem inMul_six {ν : G} (h2 : InMul 2 ν) (h3 : InMul 3 ν) : InMul 6 ν := by
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  refine ⟨a - b, ?_⟩
  have h1 : (6 : ℕ) • (a - b) = 3 • ((2 : ℕ) • a) - 2 • ((3 : ℕ) • b) := by
    rw [smul_sub, ← smul_assoc, ← smul_assoc]
    norm_num
  rw [h1, ha, hb]
  rw [show (3 : ℕ) • ν - (2 : ℕ) • ν = ν by
    rw [show (3 : ℕ) • ν = ν + ν + ν by abel, show (2 : ℕ) • ν = ν + ν by abel]; abel]

/-! ## The tower -/

theorem tower (hU : UpperStab) (hS : ScalarRelM1S) {G : Type} [AddCommGroup G] [Fintype G]
    [IsAddCyclic G]
    {ν ξ : G} {Ω : G → Set ℝ} (hΩ : TargetAdmissible Ω ν) (hν : ν = 3 • ξ) (hξ2 : InMul 2 ξ)
    (h12 : InMul 12 ν) {d B : ℝ} (hd1 : 55 / 126 < d) (hd2 : d ≤ 4 / 9) (hB1 : 3 / 28 ≤ B)
    (hB2 : d - 1 / 3 ≤ B) (henv : envelope d ≤ B)
    (hstair : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ¬ InMul p ν → stair p d ≤ B)
    (hJ : ∀ J : AddSubgroup G, ν ∉ J → d / (J.index : ℝ) ≤ B)
    (hIH : ∀ (K : Type) [AddCommGroup K] [Fintype K] (τ : G →+ K), Function.Surjective ⇑τ →
      Fintype.card K < Fintype.card G → ordinarySup (τ ν) d ≤ B) :
    ∀ (n : ℕ) (H : Type) [AddCommGroup H] [Fintype H] (σ : G →+ H) (m : ℕ),
      Fintype.card H = n → Function.Surjective ⇑σ → Nat.card σ.ker = 3 ^ m →
      (prefixMass (layer σ Ω 0) d ≤ 2 * B ∨ (m = 0 ∧ 3 ∣ Fintype.card H)) →
      prefixMass Ω d ≤ B := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hd13 : (1 : ℝ) / 3 ≤ d := by linarith
  have hd12 : d ≤ 1 / 2 := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hB6 : (6 * d - 1) / 16 ≤ B := le_trans (env_six hd13 hd12) henv
  have hΩm : ∀ g, MeasurableSet (Ω g) := fun g => (hΩ.closed g).measurableSet
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ _ σ m hcard hσ hker hinv
  have hHcyc : IsAddCyclic H := isAddCyclic_of_surjective σ hσ
  have hcardG : Fintype.card G = Nat.card σ.ker * Fintype.card H := card_eq_ker_mul σ hσ
  have hstairH : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → ¬ InMul p (σ ν) → stair p d ≤ B := by
    intro p hp hpH hpν
    exact hstair p hp (by rw [hcardG]; exact Dvd.dvd.mul_left hpH _)
      (fun hc => hpν (CoreJiaR7.inMul_map σ hc))
  have hJH : ∀ J : AddSubgroup H, σ ν ∉ J → d / (J.index : ℝ) ≤ B := by
    intro J hJν
    have h := hJ (J.comap σ) (by simpa [AddSubgroup.mem_comap] using hJν)
    rwa [AddSubgroup.index_comap_of_surjective J hσ] at h
  by_cases h3H : 3 ∣ Fintype.card H
  · obtain ⟨Q, _, _, π, hπ, hkπ, hcardH⟩ := exists_kernel (G := H) (p := 3) Nat.prime_three h3H
    have hcomp : Function.Surjective ⇑(π.comp σ) := by
      simpa [AddMonoidHom.coe_comp] using hπ.comp hσ
    have hkτ : Nat.card (π.comp σ).ker = 3 ^ m * 3 := by
      rw [ker_comp_card hσ hπ, hker, hkπ]
    have hPeq : ∀ q : Q, layer (π.comp σ) Ω 0 q = layer π (layer σ Ω 0) 0 q :=
      fun q => layer_comp Ω q
    have hPmass : prefixMass (layer (π.comp σ) Ω 0) d = prefixMass (layer π (layer σ Ω 0) 0) d := by
      unfold prefixMass intervalMass
      congr 1
      exact Finset.sum_congr rfl fun q _ => by rw [hPeq q]
    by_cases hb : 2 * B < prefixMass (layer π (layer σ Ω 0) 0) d
    · -- a kernel whose image mass exceeds `2B`
      have hQcyc : IsAddCyclic Q := isAddCyclic_of_surjective (π.comp σ) hcomp
      have hJQ : ∀ J : AddSubgroup Q, π (σ ν) ∉ J → d / (J.index : ℝ) ≤ B := by
        intro J hJν
        have h := hJH (J.comap π) (by simpa [AddSubgroup.mem_comap] using hJν)
        rwa [AddSubgroup.index_comap_of_surjective J hπ] at h
      have hα : π (σ ν) ∈ labels (layer π (layer σ Ω 0) 0) d :=
        label_outside hd0.le hJQ (by linarith)
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · -- the kernel of order three: Proposition 8.206
        have hkτ3 : Nat.card (π.comp σ).ker = 3 := by rw [hkτ, hm0]; norm_num
        have hPrel : RelSource (layer (π.comp σ) Ω 0) :=
          layer_rel0 ⟨hΩ.nonnegative, hΩ.closed, hΩ.origin, hΩ.additive⟩
        have hbτ : 2 * B < prefixMass (layer (π.comp σ) Ω 0) d := by rw [hPmass]; exact hb
        have h3b : d < 3 * prefixMass (layer (π.comp σ) Ω 0) d := by linarith
        have hατ : (π.comp σ) (3 • ξ) ∈ labels (layer (π.comp σ) Ω 0) d := by
          have e : (π.comp σ) (3 • ξ) = π (σ ν) := by rw [hν]; rfl
          have e2 : labels (layer (π.comp σ) Ω 0) d = labels (layer π (layer σ Ω 0) 0) d := by
            unfold labels
            congr 1
            ext q
            constructor <;> (intro hq; obtain ⟨t, ht, htd⟩ := hq; exact ⟨t, by
              first
                | (rw [← hPeq q]; exact ht)
                | (rw [hPeq q]; exact ht), htd⟩)
          rw [e, e2]
          exact hα
        -- the top layer is null
        have hc2 : L (π.comp σ) Ω d 2 = 0 := by
          by_contra hne
          have hpos : 0 < L (π.comp σ) Ω d 2 :=
            lt_of_le_of_ne (CoreJia.prefixMass_nonneg _ _) (Ne.symm hne)
          have h0pos : 0 < L (π.comp σ) Ω d 0 := by
            unfold L at *
            linarith
          have hpair := pair_le (C := layer (π.comp σ) Ω 0) (U := layer (π.comp σ) Ω 2)
            (W := layer (π.comp σ) Ω 0) hPrel hd13 hd12 h3b hατ
            (layer_measurable _ hΩm 2) (layer_measurable _ hΩm 0)
            (fun q t ht _ => layer_anti _ Ω (Nat.zero_le 2) q ht) (fun _ _ ht _ => ht)
            hpos h0pos ?_
          · have hPi : Pi d (prefixMass (layer (π.comp σ) Ω 0) d) < 2 * B := by
              unfold Pi
              rcases le_total (d - 2 * prefixMass (layer (π.comp σ) Ω 0) d) 0 with h | h
              · rw [max_eq_left h]; linarith
              · rw [max_eq_right h]; linarith
            unfold L at hpos h0pos
            linarith
          · intro g h s t hs ht _ _
            have h1 := layer_add (π.comp σ) (by rw [hkτ3]; norm_num)
              (fun a a' s' t' hs' ht' => hΩ.additive _ _ _ _ hs' ht') hs ht
            rw [show min (2 + 0) (Nat.card (π.comp σ).ker - 1) = 2 from by omega] at h1
            have hsafe := CoreJiaR7.safe_eq_of_avoid (M := Ω) (η := ν) hΩ
            have h2 : s + t ∈ layer (π.comp σ) (safe Ω ν) 2 (g + h) := by
              rw [show safe Ω ν = Ω from funext hsafe]
              exact h1
            have h3 := inclusion (π.comp σ) Ω ν h2
            rw [show Nat.card (π.comp σ).ker - 1 - 2 = 0 from by omega] at h3
            rw [← hν]
            exact h3
        have hlines := env_lines hd13 hd2
        exact three_ordinary_core (π := π.comp σ) hcomp hkτ3 (by rw [← hν]; exact hΩ)
          (CoreJiaR7.inMul_map _ hξ2) hd13 hd2 (le_trans hlines.2.1 henv)
          (le_trans hlines.2.2.1 henv) hB6 hατ hc2 hbτ
      · -- the three-layer argument
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hE2B : prefixMass (layer σ Ω 0) d ≤ 2 * B := by
          rcases hinv with h | ⟨h, -⟩
          · exact h
          · exact absurd h (by omega)
        have hHlt : Fintype.card H < Fintype.card G := by
          have h1 : 0 < Fintype.card H := Fintype.card_pos
          have h2 : 3 ^ (m' + 1) * 1 ≤ Nat.card σ.ker * 1 := by rw [hker]
          have h3 : 3 ≤ 3 ^ (m' + 1) := by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (m' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [hcardG, hker]
          nlinarith
        have hIHσ : ordinarySup (σ ν) d ≤ B := hIH H σ hσ hHlt
        refine mass_le_of_triples hΩm hσ (l := 3 ^ m') (pow_pos (by norm_num) _)
          (by rw [hker, pow_succ]; ring) ?_
        intro i hi1 hil
        exact triple_bound hΩ hν hξ2 hσ hπ hker hkπ hd1 hd2 hB1 hB2 hB6 hb hα hE2B hIHσ hi1 hil
    · -- climb one step
      refine ih (Fintype.card Q) ?_ Q (π.comp σ) (m + 1) rfl hcomp (by rw [hkτ, pow_succ]) ?_
      · rw [← hcard, hcardH]
        have : 0 < Fintype.card Q := Fintype.card_pos
        omega
      · left
        rw [hPmass]
        linarith [not_lt.mp hb]
  · -- three-free quotient
    have hL0 : prefixMass (layer σ Ω 0) d ≤ 2 * B := by
      rcases hinv with h | ⟨-, h⟩
      · exact h
      · exact absurd h h3H
    have hrel : relSup (σ ν) d ≤ B :=
      relSup_le_of_three_free hU hS (Fintype.card H) H hHcyc rfl h3H (σ ν)
        (CoreJiaR7.inMul_map σ h12) d B hd13 hd2 henv hstairH
    have hqt := qt_ordinary (π := σ) (M := Ω) (η := ν) hσ hΩ hd0.le (by linarith)
    have hmax : max (relSup (σ ν) d) (L σ Ω d 0 / 2) ≤ B := by
      refine max_le hrel ?_
      unfold L
      linarith
    exact le_trans hqt hmax

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.tower
