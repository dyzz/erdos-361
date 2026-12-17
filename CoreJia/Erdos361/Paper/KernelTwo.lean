module
public import Erdos361.Paper.KernelTwoNum
public import Erdos361.Paper.LowBasic
public import Erdos361.Paper.SafeDivisor
public import Erdos361.Paper.Word

@[expose] public section


/-!
# §10, the kernel of order 2

`bottom_two`: `L_0 + V_0 ≤ 4B`, by halving the target and doubling the cutoff (for `d > 1/4`
together with a reflection at time one).  `lowKernelTwo_of_rows`: the kernel step, from the rows.
-/

set_option autoImplicit false
noncomputable section
open Set
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open CoreJiaR7 (InMul relSup RelSource safe)
open CoreJiaR7Counted
open Shortcut.W8UP

namespace Erdos361.Paper

/-- Two disjoint reflections at time one: from the cutoff `1 - v` back to `v`. -/
theorem reflect_one {H : Type} [AddCommGroup H] [Fintype H] {N : H → Set ℝ} (hN : RelSource N)
    (θ : H) {v : ℝ} (hv : v ≤ 1 / 2) :
    prefixMass N (1 - v) + prefixMass (safe N θ) (1 - v) ≤
      prefixMass N v + prefixMass (safe N θ) v + (1 - 2 * v) := by
  have hm : ∀ g, MeasurableSet (N g) := fun g => (hN.closed g).measurableSet
  have hw := reflect_window (X := safe N θ) (Y := N) (safe_measurable hN) hm
    (a := v) (c := 1 - v) (τ := 1) (by linarith) (by ring) θ
    (fun g s t hs ht _ _ hst => hs.2 (by rw [show (1 : ℝ) - s = t by linarith]; exact ht))
  have h1 := prefixMass_split N v (1 - v)
  have h2 := prefixMass_split (safe N θ) v (1 - v)
  linarith

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- §10: the bottom layers of a kernel of order 2. -/
theorem bottom_two {π : G →+ H} (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 2)
    (hU : ∀ (θ : H) (d B : ℝ), 1 / 3 ≤ d → d ≤ 1 / 2 → Pays θ d B → InMul 6 θ →
      relSup θ d ≤ max B (d / 2 - 1 / 9))
    (hIH : ∀ (θ : H) (d B : ℝ), 0 < d → d < 1 / 3 → Pays θ d B → relSup θ d ≤ B)
    {ν : G} {d B : ℝ} (hd : 0 < d) (hd3 : d < 1 / 3) (hP : Pays ν d B) {M : G → Set ℝ}
    (hM : RelSource M) (hV : 0 < V π M ν d 0) : L π M d 0 + V π M ν d 0 ≤ 4 * B := by
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hB0 : 0 < B := (div_pos hd (by positivity)).trans_le
    ((envelope_ge_floor hd (by linarith)).trans hP.env)
  rcases le_or_gt (d / 4) B with hB | hB
  · -- the budget `d/4`
    by_cases hν : InMul (Nat.card π.ker) ν
    · have h := row_short hp hM hd (by linarith) hν
      rw [max_eq_left, ← add_div, div_le_one hd] at h
      · linarith
      · rw [hk]
        have : 3 < 1 / d := by rw [lt_div_iff₀ hd]; linarith
        push_cast; linarith
    · have h2 := hP.prime 2 Nat.prime_two
        (by rw [card_eq_ker_mul π hπ, hk]; exact dvd_mul_right _ _) (by rwa [hk] at hν)
      have e : stair 2 d = d / 2 := by
        unfold stair; simp [max_eq_right hd.le]
      rw [e] at h2
      linarith [boxL (π := π) (M := M) hd.le 0, boxV (π := π) (M := M) (η := ν) hd.le 0]
  obtain ⟨ξ, hξ, h6, hidx, hpr⟩ := half_target π hπ hd hB0 hP hB
  set θ := π ξ with hθ
  have h6' : InMul 6 θ := CoreJiaR7.inMul_map π h6
  have henv := hP.env
  have hst : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → ¬ InMul p θ →
      stair p (2 * d) ≤ 4 * B ∧ stair p (1 - 2 * d) ≤ 4 * B - 2 * d + 1 / 2 := by
    intro p hpp hpH hpθ
    obtain ⟨h5, h⟩ := hpr p hpp hpH hpθ
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have a := stair_double (m := m) (by omega) (by linarith : 2 * d ≤ 1)
    have b := stair_reflect (m := m) (by omega) (by linarith : 0 ≤ 2 * d) (by linarith)
    exact ⟨by linarith, by linarith⟩
  -- rescale time by two
  set N : H → Set ℝ := fun g => (fun y => (1 / 2 : ℝ) * y) ⁻¹' (layer π M 0 g) with hN
  set A : H → Set ℝ := fun g => (fun y => (1 / 2 : ℝ) * y) ⁻¹' (layer π (safe M ν) 0 g) with hA
  have hNr : RelSource N := scaled_rel (layer_rel hM hp) (by norm_num)
  have hsub : ∀ g, A g ⊆ safe N θ g := by
    intro g t ht
    refine ⟨layer_mono_source π (CoreJiaR7.safe_subset M ν) 0 g ht, fun hc => ?_⟩
    refine short_point hM hp.pos (g₁ := ξ) (by rw [hk]; exact hξ) ht ?_
    rw [hk]
    have e : (1 : ℝ) / ((2 : ℕ) : ℝ) - 1 / 2 * t = 1 / 2 * (1 - t) := by push_cast; ring
    rw [e]; exact hc
  have scN : prefixMass N (2 * d) = 2 * L π M d 0 := by
    have := prefixMass_scaled (layer π M 0) (τ := (1 / 2 : ℝ)) (by norm_num) d
    rw [show d / (1 / 2 : ℝ) = 2 * d by ring] at this
    rw [hN, this]; unfold L; ring
  have scA : prefixMass A (2 * d) = 2 * V π M ν d 0 := by
    have := prefixMass_scaled (layer π (safe M ν) 0) (τ := (1 / 2 : ℝ)) (by norm_num) d
    rw [show d / (1 / 2 : ℝ) = 2 * d by ring] at this
    rw [hA, this]; unfold V; ring
  have hmono := prefixMass_mono_set hsub (2 * d)
  have hpos : 0 < prefixMass (safe N θ) (2 * d) := by linarith
  have hmain := le_relSup hNr (by linarith : 0 ≤ 2 * d) hpos
  have hpay : Pays θ (2 * d) (4 * B) :=
    { env := (envelope_double hd.le).trans (by linarith)
      index := fun J hJ => by
        have h := (hidx J hJ).1
        rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero J.index_ne_zero_of_finite)]
        linarith
      prime := fun p a b c => (hst p a b c).1 }
  rcases lt_or_ge d (1 / 6) with h | h
  · have := hIH θ (2 * d) (4 * B) (by linarith) (by linarith) hpay
    linarith
  rcases le_or_gt d (1 / 4) with h4 | h4
  · have := hU θ (2 * d) (4 * B) (by linarith) (by linarith) hpay h6'
    rw [max_eq_left (by linarith [envelope_mid h h4])] at this
    linarith
  -- `1/4 < d < 1/3`: reflect at time one, with `v = 1 - 2d`
  obtain ⟨m1, m2⟩ := envelope_mid' h4.le hd3.le
  have hrefl := reflect_one hNr θ (v := 1 - 2 * d) (by linarith)
  rw [show 1 - (1 - 2 * d) = 2 * d by ring] at hrefl
  suffices hs : prefixMass N (1 - 2 * d) + prefixMass (safe N θ) (1 - 2 * d) ≤
      8 * B - 4 * d + 1 by linarith
  rcases (CoreJia.prefixMass_nonneg (safe N θ) (1 - 2 * d)).eq_or_lt with hz | hz
  · obtain ⟨g, s, hs, hsd⟩ := exists_point_of_pos hpos
    have := half_of_hole hNr (h := 1 - 2 * d) (t := 1 - s) (g := θ - g) (by linarith)
      (by linarith [hsd.2]) hs.2
    linarith
  · have hpay' : Pays θ (1 - 2 * d) (4 * B - 2 * d + 1 / 2) :=
      { env := (envelope_upper_window (by linarith) (by linarith)).trans
          (max_le (by linarith) (by linarith))
        index := fun J hJ => by
          have h := (hidx J hJ).2
          have h' : (4 : ℝ) ≤ J.index := by exact_mod_cast h
          have := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 1 - 2 * d) (by norm_num) h'
          linarith
        prime := fun p a b c => (hst p a b c).2 }
    have a := hU θ (1 - 2 * d) _ (by linarith) (by linarith) hpay' h6'
    have b := le_relSup hNr (by linarith : 0 ≤ 1 - 2 * d) hz
    rcases le_max_iff.mp a with a | a <;> linarith

/-- §10: the kernel of order 2, from the rows of a counterexample. -/
theorem lowKernelTwo_of_rows (hR : LowRowsOfFailure) : LowKernelTwo := by
  intro G H _ _ _ _ π hπ hk hU hIH ν d B hd hd3 hP
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hq := hIH (π ν) d B hd hd3 (hP.map π hπ)
  refine relSup_le ((envelope_nonneg d).trans hP.env) fun M hM hJ => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨β, hrows⟩ := hR G H π hπ hp ν d B hd hd3 hP hq M hM hJ (by linarith)
  have hex := exact_S (d := d) (η := ν) hπ hM
  rw [hk] at hrows hex
  have hV := V0_pos hπ hM hJ
  have hbot := bottom_two hπ hk hU hIH hd hd3 hP hM hV
  rcases (hrows.l_nonneg 1).eq_or_lt with h1 | h1
  · have hv1 : V π M ν d 1 / d = 0 := hrows.v_top 1 le_rfl
    have hl : L π M d 1 = 0 := by
      rcases div_eq_zero_iff.mp h1.symm with h | h <;> linarith
    have hv : V π M ν d 1 = 0 := by
      rcases div_eq_zero_iff.mp hv1 with h | h <;> linarith
    rw [Finset.sum_range_succ, Finset.sum_range_one, hl, hv] at hex
    push_cast at hex
    linarith
  · have h := lowRows_two_word hrows h1
    simp only [← add_div, ← Finset.sum_div] at h
    rw [hex, div_le_iff₀ hd] at h
    have e : 2 * (2 * B / d) * d = 4 * B := by field_simp; ring
    rw [e] at h
    push_cast at h
    linarith

end Erdos361.Paper
end
