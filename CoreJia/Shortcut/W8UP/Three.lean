module
public import Shortcut.W8UP.Two

@[expose] public section


/-! # The order-3 kernel: Lemma 8.44 (p = 3) and Propositions 8.205, 8.206 -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource InMul relSup)
open CoreJiaR7Counted

namespace Shortcut.W8UP

/-- `(6d-1)/16 ≤ E(d)` on the whole upper window. -/
theorem env_six {d : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) : (6 * d - 1) / 16 ≤ envelope d := by
  rcases le_total d (4 / 9) with h | h
  · exact (env_lines hd1 h).1
  · have := env_third hd1 hd2
    linarith

section window
variable {H : Type*} [Fintype H] [AddCommGroup H]

theorem window_le (X : H → Set ℝ) {a c : ℝ} (hac : a ≤ c) :
    mass (fun h => X h ∩ Icc a c) ≤ c - a := by
  have hn : (0 : ℝ) < Fintype.card H := by
    have : Nonempty H := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  unfold mass
  rw [div_le_iff₀ hn]
  have hpt : ∀ h : H, (volume (X h ∩ Icc a c)).toReal ≤ c - a := by
    intro h
    have := ENNReal.toReal_mono (by simp [Real.volume_Icc] : volume (Icc a c) ≠ ⊤)
      (measure_mono (inter_subset_right (s := X h) (t := Icc a c)))
    rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this
  have := Finset.sum_le_sum fun h (_ : h ∈ (Finset.univ : Finset H)) => hpt h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith [this]
end window

section three
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- Reflection of a safe layer against a counted layer with complementary indices. -/
theorem safe_top {π : G →+ H} (hp : (Nat.card π.ker).Prime) {M : G → Set ℝ} {η : G}
    (hM : RelSource M) {r s : ℕ} (hrs : Nat.card π.ker - 1 ≤ r + s) {g k : H} {a t : ℝ}
    (ha : a ∈ layer π (CoreJiaR7.safe M η) r g) (ht : t ∈ layer π M s k) :
    1 - (a + t) ∉ layer π M 0 (π η - (g + k)) := by
  have h := layer_add π hp (fun g g' s u hs hu => CoreJiaR7.safe_add hM hs hu) ha ht
  rw [min_eq_right hrs] at h
  exact top_hole h

theorem safe_top3 {π : G →+ H} (hp : (Nat.card π.ker).Prime) {M : G → Set ℝ} {η : G}
    (hM : RelSource M) {r s s' : ℕ} (hrs : Nat.card π.ker - 1 ≤ r + (s + s'))
    {g k m : H} {a t t' : ℝ}
    (ha : a ∈ layer π (CoreJiaR7.safe M η) r g) (ht : t ∈ layer π M s k)
    (ht' : t' ∈ layer π M s' m) :
    1 - (a + (t + t')) ∉ layer π M 0 (π η - (g + (k + m))) := by
  have h2 := layer_add π hp (fun g g' s u hs hu => hM.additive _ _ _ _ hs hu) ht ht'
  refine safe_top hp hM ?_ ha h2
  rcases le_total (s + s') (Nat.card π.ker - 1) with hle | hle
  · rw [min_eq_left hle]; omega
  · rw [min_eq_right hle]; omega

variable {π : G →+ H} {M : G → Set ℝ} {ξ : G} {d : ℝ}

/-- Reflecting the safe layer `A_0` against `C_0` about `(1/3, πξ)`: `b + u ≤ 2d - 1/3`. -/
theorem row_third (hk : Nat.card π.ker = 3) (hM : RelSource M) (hd1 : 1 / 3 ≤ d) :
    L π M d 0 + V π M (3 • ξ) d 0 ≤ 2 * d - 1 / 3 := by
  set η : G := 3 • ξ with hη
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hthird : (1 : ℝ) / (Nat.card π.ker : ℝ) = 1 / 3 := by rw [hk]; norm_num
  have hsp : ∀ (g : H) (s : ℝ), s ∈ layer π (CoreJiaR7.safe M η) 0 g →
      1 / 3 - s ∉ layer π M 0 (π ξ - g) := by
    intro g s hs hc
    refine short_point hM hp.pos (g₁ := ξ) (by rw [hk]) hs ?_
    rw [hthird]
    exact hc
  have hrefl := reflect_window (X := layer π (CoreJiaR7.safe M η) 0) (Y := layer π M 0)
    (layer_measurable π (safe_measurable (η := η) hM) 0)
    (layer_measurable π (fun g => (hM.closed g).measurableSet) 0)
    (a := 0) (c := 1 / 3) (τ := 1 / 3) (by norm_num) (by ring) (π ξ)
    (fun g s t hs ht _ _ hst =>
      hsp g s hs (by rw [show (1 : ℝ) / 3 - s = t by linarith]; exact ht))
  have e1 : mass (fun h => layer π (CoreJiaR7.safe M η) 0 h ∩ Icc 0 (1 / 3)) =
      prefixMass (layer π (CoreJiaR7.safe M η) 0) (1 / 3) := rfl
  have e2 : mass (fun h => layer π M 0 h ∩ Icc 0 (1 / 3)) =
      prefixMass (layer π M 0) (1 / 3) := rfl
  rw [e1, e2] at hrefl
  have s1 := prefixMass_split (layer π M 0) (1 / 3) d
  have s2 := prefixMass_split (layer π (CoreJiaR7.safe M η) 0) (1 / 3) d
  have w1 := window_le (layer π M 0) (a := 1 / 3) (c := d) hd1
  have w2 := window_le (layer π (CoreJiaR7.safe M η) 0) (a := 1 / 3) (c := d) hd1
  unfold L V
  linarith

/-- The dense rows for a 3-kernel: `b + u + x + v + c ≤ 3d - 2/3`. -/
theorem three_dense (hπ : Function.Surjective π) (hk : Nat.card π.ker = 3) (hM : RelSource M)
    (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2)
    (hJ : 0 < prefixMass (CoreJiaR7.safe M (3 • ξ)) d)
    (hα : π (3 • ξ) ∈ labels (layer π M 0) d) (hV2 : V π M (3 • ξ) d 2 = 0)
    (hb2 : d / 2 < L π M d 0) (hb3 : 2 * (d - 1 / 3) ≤ L π M d 0) :
    L π M d 0 + V π M (3 • ξ) d 0 + L π M d 1 + V π M (3 • ξ) d 1 + L π M d 2
      ≤ 3 * d - 2 / 3 := by
  set η : G := 3 • ξ with hη
  have hd0 : 0 < d := by linarith
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hC0 : RelSource (layer π M 0) := layer_rel hM hp
  have hV : 0 < V π M η d 0 := V0_pos hπ hM hJ
  have h3b : d < 3 * prefixMass (layer π M 0) d := by unfold L at hb2; linarith
  have hthird : (1 : ℝ) / (Nat.card π.ker : ℝ) = 1 / 3 := by rw [hk]; norm_num
  have hmeasS := layer_measurable π (safe_measurable (η := η) hM)
  have hmeasM := layer_measurable π (fun g => (hM.closed g).measurableSet)
  -- the second reflection: `A_0` avoids `(1/3, πξ)`
  have hsp : ∀ (g : H) (s : ℝ), s ∈ layer π (CoreJiaR7.safe M η) 0 g →
      1 / 3 - s ∉ layer π M 0 (π ξ - g) := by
    intro g s hs hc
    refine short_point hM hp.pos (g₁ := ξ) (by rw [hk]) hs ?_
    rw [hthird]
    exact hc
  have hi := row_third hk hM hd1 (ξ := ξ)
  -- (ii) `b + u + 2x ≤ 4d - 1`
  have hii : L π M d 0 + V π M η d 0 + 2 * L π M d 1 ≤ 4 * d - 1 := by
    rcases (L_nonneg (π := π) (M := M) (d := d) 1).eq_or_lt with h1 | h1
    · rw [← h1]; linarith
    have htri := triple_le hC0 hd1 hd2 h3b hα (hmeasS 0)
      (fun q => C_closed hM 1 q) (fun q => C_closed hM 1 q)
      (fun q t ht _ => layer_mono_source π (CoreJiaR7.safe_subset M η) 0 q ht)
      (fun q t ht _ => layer_anti π M (Nat.zero_le 1) q ht)
      (fun q t ht _ => layer_anti π M (Nat.zero_le 1) q ht)
      (by unfold V at hV; exact hV) (by unfold L at h1; exact h1) (by unfold L at h1; exact h1)
      (fun g k m s t r hs ht hr _ _ _ _ => safe_top3 hp hM (by rw [hk]) hs ht hr)
    unfold Tr at htri
    have hmax : max 0 (d - 2 * prefixMass (layer π M 0) d) = 0 := by
      rw [max_eq_left]
      unfold L at hb2
      linarith
    rw [hmax] at htri
    unfold L V at *
    linarith
  -- (iii) and (iv): the complementary pairs
  have hpairgen : ∀ (r s : ℕ), Nat.card π.ker - 1 ≤ r + s → 0 < V π M η d r → 0 < L π M d s →
      V π M η d r + L π M d s ≤ 2 * d - 1 / 2 - L π M d 0 := by
    intro r s hrs hVr hLs
    have hpair := pair_le hC0 hd1 hd2 h3b hα (hmeasS r) (hmeasM s)
      (fun q t ht _ => layer_anti π M (Nat.zero_le r) q
        (layer_mono_source π (CoreJiaR7.safe_subset M η) r q ht))
      (fun q t ht _ => layer_anti π M (Nat.zero_le s) q ht)
      (by unfold V at hVr; exact hVr) (by unfold L at hLs; exact hLs)
      (fun g k a t ha ht _ _ => safe_top hp hM hrs ha ht)
    unfold Pi at hpair
    have hmax : max 0 (d - 2 * prefixMass (layer π M 0) d) = 0 := by
      rw [max_eq_left]
      unfold L at hb2
      linarith
    rw [hmax] at hpair
    unfold L V at *
    linarith
  have hcontain := contain (π := π) (M := M) (η := η) (d := d) 0
  have hLmon := Lmon (π := π) (M := M) (d := d) 1
  have hVmon := Vmon (π := π) (M := M) (η := η) (d := d) 0
  have hL2 := L_nonneg (π := π) (M := M) (d := d) 2
  have hV1 := V_nonneg (π := π) (M := M) (η := η) (d := d) 1
  rcases (hV1).eq_or_lt with hv | hv
  · -- `v = 0`
    rcases (hL2).eq_or_lt with hc | hc
    · rw [← hv, ← hc]; linarith
    · have h4 := hpairgen 0 2 (by rw [hk]) hV (lt_of_lt_of_le hc (L_anti (le_refl 2)))
      rw [← hv]; linarith
  · -- `v > 0`
    have hx : 0 < L π M d 1 := lt_of_lt_of_le hv (contain 1)
    have h3 := hpairgen 1 1 (by rw [hk]) hv hx
    rcases (hL2).eq_or_lt with hc | hc
    · rw [← hc]; linarith
    · have h4 := hpairgen 0 2 (by rw [hk]) hV hc
      linarith

/-- The sparse rows for a 3-kernel: the whole relative sum is at most `6B`. -/
theorem three_sparse (hπ : Function.Surjective π) (hk : Nat.card π.ker = 3) (hM : RelSource M)
    {B : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) (hBS : (6 * d - 1) / 16 ≤ B)
    (hJ : 0 < prefixMass (CoreJiaR7.safe M (3 • ξ)) d)
    (hα : π (3 • ξ) ∈ labels (layer π M 0) d) (hV2 : V π M (3 • ξ) d 2 = 0)
    (hbB : 2 * B < L π M d 0) (hb2 : L π M d 0 ≤ d / 2) :
    L π M d 0 + V π M (3 • ξ) d 0 + L π M d 1 + V π M (3 • ξ) d 1 + L π M d 2 ≤ 6 * B := by
  set η : G := 3 • ξ with hη
  have hd0 : 0 < d := by linarith
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hC0 : RelSource (layer π M 0) := layer_rel hM hp
  have hV : 0 < V π M η d 0 := V0_pos hπ hM hJ
  have hB0 : 0 ≤ B := by linarith
  have h3b : d < 3 * prefixMass (layer π M 0) d := by unfold L at hbB; linarith
  have hmeasS := layer_measurable π (safe_measurable (η := η) hM)
  have hmeasM := layer_measurable π (fun g => (hM.closed g).measurableSet)
  have hpairgen : ∀ (r s : ℕ), Nat.card π.ker - 1 ≤ r + s → 0 < V π M η d r → 0 < L π M d s →
      V π M η d r + L π M d s ≤ 3 * d - 1 / 2 - 3 * L π M d 0 := by
    intro r s hrs hVr hLs
    have hpair := pair_le hC0 hd1 hd2 h3b hα (hmeasS r) (hmeasM s)
      (fun q t ht _ => layer_anti π M (Nat.zero_le r) q
        (layer_mono_source π (CoreJiaR7.safe_subset M η) r q ht))
      (fun q t ht _ => layer_anti π M (Nat.zero_le s) q ht)
      (by unfold V at hVr; exact hVr) (by unfold L at hLs; exact hLs)
      (fun g k a t ha ht _ _ => safe_top hp hM hrs ha ht)
    have e : Pi d (prefixMass (layer π M 0) d) = 3 * d - 1 / 2 - 3 * prefixMass (layer π M 0) d :=
      Pi_sparse (by unfold L at hb2; linarith)
    rw [e] at hpair
    unfold L V at *
    linarith
  have hcontain := contain (π := π) (M := M) (η := η) (d := d) 0
  have hL2 := L_nonneg (π := π) (M := M) (d := d) 2
  have hV1 := V_nonneg (π := π) (M := M) (η := η) (d := d) 1
  have hL1 := L_nonneg (π := π) (M := M) (d := d) 1
  rcases (hL2).eq_or_lt with hc | hc
  · rcases (hV1).eq_or_lt with hv | hv
    · -- `c = v = 0`
      rcases (hL1).eq_or_lt with hx | hx
      · rw [← hc, ← hv, ← hx]; linarith
      · have htri := triple_le hC0 hd1 hd2 h3b hα (hmeasS 0)
          (fun q => C_closed hM 1 q) (fun q => C_closed hM 1 q)
          (fun q t ht _ => layer_mono_source π (CoreJiaR7.safe_subset M η) 0 q ht)
          (fun q t ht _ => layer_anti π M (Nat.zero_le 1) q ht)
          (fun q t ht _ => layer_anti π M (Nat.zero_le 1) q ht)
          (by unfold V at hV; exact hV) (by unfold L at hx; exact hx)
          (by unfold L at hx; exact hx)
          (fun g k m s t r hs ht hr _ _ _ _ => safe_top3 hp hM (by rw [hk]) hs ht hr)
        have e : Tr d (prefixMass (layer π M 0) d) =
            5 * d - 1 - 3 * prefixMass (layer π M 0) d :=
          Tr_sparse (by unfold L at hb2; linarith)
        rw [e] at htri
        rw [← hc, ← hv]
        unfold L V at *
        linarith
    · have hx : 0 < L π M d 1 := lt_of_lt_of_le hv (contain 1)
      have h3 := hpairgen 1 1 (by rw [hk]) hv hx
      rw [← hc]; linarith
  · have h4 := hpairgen 0 2 (by rw [hk]) hV hc
    rcases (hV1).eq_or_lt with hv | hv
    · rw [← hv]
      have := Lmon (π := π) (M := M) (d := d) 0
      linarith
    · have hx : 0 < L π M d 1 := lt_of_lt_of_le hv (contain 1)
      have h3 := hpairgen 1 1 (by rw [hk]) hv hx
      linarith

theorem env_le_relSup {Q : Type*} [AddCommGroup Q] [Fintype Q] (α : Q) {d : ℝ} (hd : 0 ≤ d) :
    envelope d ≤ relSup α d :=
  (CoreJia.Ordinary.envelope_le_ordinarySup α hd).trans (CoreJiaR7.ordinarySup_le_relSup α hd)

/-- The common tail of Lemma 8.44 (p = 3) and Proposition 8.205, in the case `b > 2B`. -/
theorem three_tail (hπ : Function.Surjective π) (hk : Nat.card π.ker = 3) (hM : RelSource M)
    {B : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2)
    (hJ : 0 < prefixMass (CoreJiaR7.safe M (3 • ξ)) d)
    (hB : relSup (π (3 • ξ)) d ≤ B) (hB6 : (6 * d - 1) / 16 ≤ B) (hBd : 3 * d - 2 / 3 ≤ 6 * B)
    (hBe : d - 1 / 3 ≤ B) (hbB : 2 * B < L π M d 0) :
    (prefixMass M d + prefixMass (CoreJiaR7.safe M (3 • ξ)) d) / 2 ≤ B := by
  set η : G := 3 • ξ with hη
  have hd0 : 0 < d := by linarith
  have hB0 : 0 < B := by linarith
  have hV2 : V π M η d 2 = 0 := by
    rcases (V_nonneg (π := π) (M := M) (η := η) (d := d) 2).eq_or_lt with h | h
    · exact h.symm
    · exfalso
      have hr : Nat.card π.ker - 1 - 2 ≤ 2 := by omega
      have hps := pair_safe hM hd0.le (by linarith) hr h
      rw [hk] at hps
      norm_num at hps
      have hV0 := V_nonneg (π := π) (M := M) (η := η) (d := d) 2
      linarith
  have hα : π η ∈ labels (layer π M 0) d :=
    label_of_relSup hd0.le hB (by unfold L at hbB; linarith)
  have hT : L π M d 0 + V π M η d 0 + L π M d 1 + V π M η d 1 + L π M d 2 ≤ 6 * B := by
    rcases le_or_gt (L π M d 0) (d / 2) with hsp | hdn
    · exact three_sparse hπ hk hM hd1 hd2 hB6 hJ hα hV2 hbB hsp
    · exact (three_dense hπ hk hM hd1 hd2 hJ hα hV2 hdn (by linarith)).trans hBd
  have hex := exact_S (d := d) (η := η) hπ hM
  rw [hk] at hex
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hex
  norm_num at hex
  rw [hV2] at hex
  unfold L V at *
  linarith

/-- **Lemma 8.44 for `p = 3`**: `R⁺_G(3ξ;d) ≤ max(R⁺_H, d/4)` on `[1/3,1/2]`. -/
theorem three_quarter (hπ : Function.Surjective π) (hk : Nat.card π.ker = 3) (ξ : G)
    (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) :
    relSup (3 • ξ) d ≤ max (relSup (π (3 • ξ)) d) (d / 4) := by
  have hd0 : 0 < d := by linarith
  set B := max (relSup (π (3 • ξ)) d) (d / 4) with hBdef
  have hB1 : relSup (π (3 • ξ)) d ≤ B := le_max_left _ _
  have hB2 : d / 4 ≤ B := le_max_right _ _
  have hRH := (env_le_relSup (π (3 • ξ)) hd0.le).trans hB1
  have hBe : d - 1 / 3 ≤ B := le_trans (env_third hd1 hd2) hRH
  have hB6 : (6 * d - 1) / 16 ≤ B := le_trans (env_six hd1 hd2) hRH
  refine relSup_le (by linarith) fun M hM hJ => ?_
  rcases le_or_gt (L π M d 0) (2 * B) with hcase | hcase
  · have := qt hπ hM (η := 3 • ξ) hd0.le (by linarith)
    have hm : max (2 * relSup (π (3 • ξ)) d) (L π M d 0) ≤ 2 * B := max_le (by linarith) hcase
    linarith
  · exact three_tail hπ hk hM hd1 hd2 hJ hB1 hB6 (by linarith) hBe hcase

/-- **Proposition 8.205**: `R⁺_Q(3ξ;d) ≤ max(B, d/2-1/9)` on `[1/3,1/2]`. -/
theorem three_transfer (hπ : Function.Surjective π) (hk : Nat.card π.ker = 3) (ξ : G)
    {B : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) (hB : relSup (π (3 • ξ)) d ≤ B) :
    relSup (3 • ξ) d ≤ max B (d / 2 - 1 / 9) := by
  have hd0 : 0 < d := by linarith
  set B' := max B (d / 2 - 1 / 9) with hB'def
  have hB1 : B ≤ B' := le_max_left _ _
  have hB2 : d / 2 - 1 / 9 ≤ B' := le_max_right _ _
  have hRH := (env_le_relSup (π (3 • ξ)) hd0.le).trans (hB.trans hB1)
  have hBe : d - 1 / 3 ≤ B' := le_trans (env_third hd1 hd2) hRH
  have hB6 : (6 * d - 1) / 16 ≤ B' := le_trans (env_six hd1 hd2) hRH
  refine relSup_le (by linarith) fun M hM hJ => ?_
  rcases le_or_gt (L π M d 0) (2 * B') with hcase | hcase
  · have := qt hπ hM (η := 3 • ξ) hd0.le (by linarith)
    have hm : max (2 * relSup (π (3 • ξ)) d) (L π M d 0) ≤ 2 * B' :=
      max_le (by linarith) hcase
    linarith
  · exact three_tail hπ hk hM hd1 hd2 hJ (hB.trans hB1) hB6 (by linarith) hBe hcase

/-! ## The ordinary family: Proposition 8.206 -/

/-- `C_0` avoids `(1/3, πξ)` for an ordinary family with target `3ξ` and a kernel of order 3. -/
theorem third_not_mem {Ω : G → Set ℝ} {ξ : G} (hk : Nat.card π.ker = 3)
    (hΩ : TargetAdmissible Ω (3 • ξ)) : (1 : ℝ) / 3 ∉ layer π Ω 0 (π ξ) := by
  intro hmem
  obtain ⟨g, hg, ht⟩ := (mem_layer_zero_iff π Ω (π ξ) (1 / 3)).mp hmem
  have h2 : (1 : ℝ) / 3 + 1 / 3 ∈ Ω (g + g) := hΩ.additive _ _ _ _ ht ht
  have h3 : (1 : ℝ) / 3 + 1 / 3 + 1 / 3 ∈ Ω (g + g + g) := hΩ.additive _ _ _ _ h2 ht
  have hker : g - ξ ∈ π.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hg, sub_self]
  have hz : (3 : ℕ) • (g - ξ) = 0 := by
    have h0 : (Nat.card π.ker) • (⟨g - ξ, hker⟩ : π.ker) = 0 := card_nsmul_eq_zero'
    rw [hk] at h0
    have := congrArg (Subtype.val) h0
    simpa using this
  have hgg : g + g + g = 3 • ξ := by
    have : (3 : ℕ) • g = (3 : ℕ) • ξ := by
      have := hz
      rw [smul_sub, sub_eq_zero] at this
      exact this
    calc g + g + g = (3 : ℕ) • g := by module
      _ = (3 : ℕ) • ξ := this
  rw [hgg] at h3
  exact hΩ.avoids (by rwa [show (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1 by ring] at h3)

/-- **Lemma 8.16 applied at the 3-kernel**: `μ(C_0;u) ≤ max(u/3, u-1/9)` for `0 < u ≤ 1/3`. -/
theorem conductor_third {Ω : G → Set ℝ} {ξ : G} (hk : Nat.card π.ker = 3)
    (hΩ : TargetAdmissible Ω (3 • ξ)) (hξ2 : InMul 2 (π ξ)) {u : ℝ} (hu0 : 0 < u)
    (hu : u ≤ 1 / 3) : prefixMass (layer π Ω 0) u ≤ max (u / 3) (u - 1 / 9) := by
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hC0 : RelSource (layer π Ω 0) := layer_rel (rel_of_adm hΩ) hp
  set Ch : H → Set ℝ := fun g => (fun y => (1 / 3 : ℝ) * y) ⁻¹' (layer π Ω 0 g) with hCh
  have hChr : RelSource Ch := scaled_rel hC0 (by norm_num)
  have hadm : TargetAdmissible Ch (π ξ) :=
    ⟨hChr.nonneg, hChr.closed, hChr.origin, hChr.additive, by
      intro h1
      exact third_not_mem hk hΩ (by simpa [hCh, show (1 / 3 : ℝ) * 1 = 1 / 3 by ring] using h1)⟩
  obtain ⟨g0, hg0⟩ := hξ2
  have hsc : ∀ w : ℝ, prefixMass Ch (3 * w) = 3 * prefixMass (layer π Ω 0) w := by
    intro w
    have := prefixMass_scaled (layer π Ω 0) (τ := (1 / 3 : ℝ)) (by norm_num) w
    rw [show w / (1 / 3 : ℝ) = 3 * w by ring] at this
    rw [hCh, this]
    ring
  have hkey : ∀ w : ℝ, 0 < w → 3 * w ≤ 1 / 2 → prefixMass (layer π Ω 0) w ≤ w / 3 := by
    intro w hw0 hw
    have hb := CoreJiaOrdinaryThird.doubled_target_bound hadm ⟨g0, hg0.symm⟩
      (d := 3 * w) (by linarith) hw
    rw [hsc w] at hb
    linarith
  rcases le_total u (1 / 6) with h | h
  · exact le_max_of_le_left (hkey u hu0 (by linarith))
  · have h1 := hkey (1 / 6) (by norm_num) (by norm_num)
    have h2 := CoreJia.prefixMass_increment (layer π Ω 0) (x := 1 / 6) (y := u) h
    exact le_max_of_le_right (by linarith)

/-- **Core of Proposition 8.206**: the ordinary 3-kernel bound after `b > 2B`.
It uses only the reflections, `L₂ = 0`, `ν = 3ξ` with `πξ ∈ 2H`, and the scalar lines. -/
theorem three_ordinary_core {Ω : G → Set ℝ} {ξ : G} (hπ : Function.Surjective π)
    (hk : Nat.card π.ker = 3) (hΩ : TargetAdmissible Ω (3 • ξ)) (hξ2 : InMul 2 (π ξ))
    {B : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 4 / 9)
    (hB1 : d / 3 - 5 / 108 ≤ B) (hB2 : 5 * d / 9 - 5 / 36 ≤ B) (hB6 : (6 * d - 1) / 16 ≤ B)
    (hα : π (3 • ξ) ∈ labels (layer π Ω 0) d)
    (hc : L π Ω d 2 = 0) (hbB : 2 * B < L π Ω d 0) :
    prefixMass Ω d ≤ B := by
  set ν : G := 3 • ξ with hν
  have hd0 : 0 < d := by linarith
  have hM : RelSource Ω := rel_of_adm hΩ
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hC0 : RelSource (layer π Ω 0) := layer_rel hM hp
  have hΩeq : CoreJiaR7.safe Ω ν = Ω := funext (CoreJiaR7.safe_eq_of_avoid hΩ)
  have hVL : ∀ i, V π Ω ν d i = L π Ω d i := by
    intro i
    unfold V L
    rw [hΩeq]
  have h3b : d < 3 * prefixMass (layer π Ω 0) d := by unfold L at hbB; linarith
  have hmeasM := layer_measurable π (fun g => (hM.closed g).measurableSet)
  have hmeasS := layer_measurable π (safe_measurable (η := ν) hM)
  have hx0 := L_nonneg (π := π) (M := Ω) (d := d) 1
  -- the goal reduces to `b + x ≤ 3B`
  have hex := exact π hπ (fun g => (hM.closed g).measurableSet) d
  rw [hk] at hex
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hex
  norm_num at hex
  have hLex : L π Ω d 0 + L π Ω d 1 + L π Ω d 2 = 3 * prefixMass Ω d := by
    unfold L
    linarith [hex]
  suffices hbx : L π Ω d 0 + L π Ω d 1 ≤ 3 * B by
    rw [hc] at hLex
    linarith
  rcases le_or_gt (L π Ω d 0) (d / 2) with hsp | hdn
  · -- sparse
    rcases hx0.eq_or_lt with h1 | h1
    · rw [← h1]; linarith
    · have hpair := pair_le hC0 hd1 (by linarith) h3b hα (hmeasS 1) (hmeasM 1)
        (fun q t ht _ => layer_anti π Ω (Nat.zero_le 1) q
          (layer_mono_source π (CoreJiaR7.safe_subset Ω ν) 1 q ht))
        (fun q t ht _ => layer_anti π Ω (Nat.zero_le 1) q ht)
        (by rw [show prefixMass (layer π (CoreJiaR7.safe Ω ν) 1) d = L π Ω d 1 from hVL 1]
            exact h1)
        (by unfold L at h1; exact h1)
        (fun g k a t ha ht _ _ => safe_top hp hM (by rw [hk]) ha ht)
      rw [show prefixMass (layer π (CoreJiaR7.safe Ω ν) 1) d = L π Ω d 1 from hVL 1,
        Pi_sparse (by unfold L at hsp; linarith)] at hpair
      unfold L at *
      linarith
  · -- dense
    have hb6 : L π Ω d 0 ≤ d - 1 / 6 := by
      have := row_third (ξ := ξ) hk hM hd1
      rw [hVL 0] at this
      linarith
    rcases hx0.eq_or_lt with h1 | h1
    · rw [← h1]; linarith
    have hcond := conductor hM hp hd0 (by unfold L at hdn; exact hdn)
    have hfull := prefix_full (X := layer π Ω 0) (T := 2 * (d - prefixMass (layer π Ω 0) d))
      (a := d) (b := 1) hd0.le hcond (by unfold L at hdn; linarith) (by linarith)
    have htwo := two_miss (C := layer π Ω 0) (U := layer π (CoreJiaR7.safe Ω ν) 1)
      (W := layer π Ω 1) (fun q => hmeasM 0 q) (fun q => hmeasS 1 q) (fun q => hmeasM 1 q)
      (α := π ν) (a := d) (b := d)
      (by rw [show prefixMass (layer π (CoreJiaR7.safe Ω ν) 1) d = L π Ω d 1 from hVL 1]
          exact h1)
      (by unfold L at h1; exact h1)
      (fun g k a t ha ht _ _ _ => safe_top hp hM (by rw [hk]) ha ht)
    have hml := miss_le (C := layer π Ω 0) (fun q => hmeasM 0 q) (π ν) (τ := d + d)
      (by linarith) (by linarith)
    have hsc := conductor_third hk hΩ hξ2 (u := 1 - (d + d)) (by linarith) (by linarith)
    rw [show prefixMass (layer π (CoreJiaR7.safe Ω ν) 1) d = L π Ω d 1 from hVL 1] at htwo
    unfold L at *
    rcases max_cases ((1 - (d + d)) / 3) ((1 - (d + d)) - 1 / 9) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rw [e] at hsc <;> linarith


end three
end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.three_dense
#print axioms Shortcut.W8UP.three_sparse
#print axioms Shortcut.W8UP.three_quarter
#print axioms Shortcut.W8UP.three_transfer
#print axioms Shortcut.W8UP.three_ordinary_core
