module
public import Shortcut.W8UP.Tools

@[expose] public section


/-! # The order-2 kernel: Lemma 8.44 (p = 2), the low-window bound 8.203, Proposition 8.204 -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJia.MultiSourceAlgebra (sumFamilies)
open CoreJiaR7 (RelSource InMul relSup)
open CoreJiaR7Counted

namespace Shortcut.W8UP

section quarter
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

open scoped Classical in
theorem sums_sub {C : Q → Set ℝ} (hC : RelSource C) {d ρ : ℝ}
    (hE : ∀ q, C q ∩ Icc 0 d ⊆ Icc 0 ρ) (k : ℕ) :
    ∀ q, sumFamilies (List.replicate k fun q => C q ∩ Icc 0 d) q ⊆
      C q ∩ Icc 0 ((k : ℝ) * ρ) := by
  induction k with
  | zero =>
    intro q x hx
    simp only [List.replicate_zero, sumFamilies] at hx
    split_ifs at hx with hq
    · subst hq
      rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨hC.origin, by simp⟩
    · exact absurd hx (notMem_empty x)
  | succ k ih =>
    intro q x hx
    rw [List.replicate_succ] at hx
    obtain ⟨g, y, hy, z, hz, hyz⟩ := mem_iUnion.mp hx
    have hyz' : y + z = x := hyz
    subst hyz'
    have hz' := ih _ hz
    have hy' := hE g hy
    refine ⟨?_, add_nonneg hy'.1 hz'.2.1, ?_⟩
    · have := hC.additive _ _ _ _ hy.1 hz'.1
      rwa [add_sub_cancel] at this
    · push_cast
      linarith [hy'.2, hz'.2.2]

theorem quarter_gen {C : Q → Set ℝ} (hC : RelSource C) {α : Q} (h1 : (1 : ℝ) ∉ C α) {v : ℝ}
    (hv : 0 < v) (hv3 : v ≤ 1 / 3) (hgen : labels C v = ⊤) : prefixMass C v ≤ v / 4 := by
  classical
  have _ : Nonempty Q := ⟨0⟩
  by_contra hlt
  push Not at hlt
  set s := prefixMass C v with hs
  have hTc : IsCompact (⋃ q, C q ∩ Icc 0 v) :=
    isCompact_iUnion fun q => isCompact_Icc.inter_left (hC.closed q)
  obtain ⟨ρ, hρm, hρ⟩ := hTc.exists_isGreatest
    ⟨0, mem_iUnion.mpr ⟨0, hC.origin, le_rfl, hv.le⟩⟩
  obtain ⟨σ, hσ, hρ0, hρv⟩ := mem_iUnion.mp hρm
  set E : Q → Set ℝ := fun q => C q ∩ Icc 0 v with hE
  have hEρ : ∀ q, E q ⊆ Icc 0 ρ := fun q x hx => ⟨hx.2.1, hρ (mem_iUnion.mpr ⟨q, hx⟩)⟩
  have hsE : mass E = s := rfl
  have hsρ : s ≤ ρ := by
    have h1 : prefixMass C v ≤ prefixMass E ρ := by
      unfold prefixMass intervalMass
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => ?_) (Nat.cast_nonneg _)
      exact ENNReal.toReal_mono (CoreJia.intervalMass_finite _ _)
        (measure_mono fun x hx => ⟨hx, hEρ g hx⟩)
    exact h1.trans (prefixMass_le_self E hρ0)
  have hρpos : 0 < ρ := by linarith
  have hinc := fun k => CoreJia.MultiSourceGrowth.repeated_increment hρpos E
    (fun q => isCompact_Icc.inter_left (hC.closed q)) hEρ ⟨hC.origin, le_rfl, hv.le⟩
    (σ := σ) ⟨hσ, hρ0, hρv⟩ hgen k
  have i0 := hinc 0
  have i1 := hinc 1
  have i2 := hinc 2
  have h0 : 0 ≤ mass (sumFamilies (List.replicate 0 E)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
  rw [hsE] at i0 i1 i2
  norm_num at i0 i1 i2
  have h3 : mass (sumFamilies (List.replicate 3 E)) ≤ prefixMass C (3 * ρ) := by
    unfold mass prefixMass intervalMass
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => ?_) (Nat.cast_nonneg _)
    refine ENNReal.toReal_mono (CoreJia.intervalMass_finite _ _) (measure_mono fun x hx => ?_)
    have := sums_sub hC hEρ 3 g hx
    norm_num at this
    exact ⟨this.1, this.2⟩
  have hbig : 3 * ρ / 2 < prefixMass C (3 * ρ) := by
    rw [min_eq_right hsρ] at i0
    have h0' : 0 ≤ mass (sumFamilies ([] : List (Q → Set ℝ))) := h0
    rcases min_cases ρ (2 * s) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases min_cases ρ (3 * s) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e] at i1 <;> rw [e'] at i2 <;>
    simp only [List.replicate] at i0 i1 i2 h3 <;> linarith
  exact h1 (CoreJia.DenseConductor.ray_of_strict_half_density C hC.origin hC.closed hC.additive
    (by linarith) hbig α (show 2 * (3 * ρ - prefixMass C (3 * ρ)) ≤ 1 by linarith))

theorem quarter {C : Q → Set ℝ} (hC : RelSource C) {α : Q} (h1 : (1 : ℝ) ∉ C α) {v : ℝ}
    (hv : 0 < v) (hv3 : v ≤ 1 / 3) (hα : α ∈ labels C v) : prefixMass C v ≤ v / 4 := by
  classical
  set K := labels C v with hK
  let _ : Fintype K := Fintype.ofFinite K
  have eC := restrict_mass' K (X := C) (d := v) fun g ⟨t, ht, htd⟩ => labels_mem ht htd
  have h := quarter_gen (restrict_rel hC K) (α := ⟨α, hα⟩) h1 hv hv3
    (AddSubgroup.closure_preimage_eq_top _)
  rw [eC] at h
  have hi := one_le_index K
  have h0 : 0 ≤ prefixMass C v := CoreJia.prefixMass_nonneg _ _
  nlinarith
end quarter

section two
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {d : ℝ}

/-- Lemma 8.44, order 2. -/
theorem two_step (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2) (ξ : G)
    (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    relSup (2 • ξ) d ≤ max (relSup (π (2 • ξ)) d) (d / 4) := by
  refine relSup_le (le_max_of_le_right (by linarith)) fun M hM hJ => ?_
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hq := qt hπ hM (η := 2 • ξ) hd.le (by linarith)
  rcases le_total (L π M d 0) (2 * relSup (π (2 • ξ)) d) with h | h
  · rw [max_eq_left h] at hq
    exact le_max_of_le_left (by linarith)
  rw [max_eq_right h] at hq
  apply le_max_of_le_right
  rcases le_or_gt (L π M d 0) (d / 2) with h' | h'
  · linarith
  have hV := V0_pos hπ hM hJ
  have hV1 := V_top_zero (η := 2 • ξ) hM hp hd hd2 h'
  have hex := exact_S (d := d) (η := 2 • ξ) hπ hM
  rw [hk] at hV1 hex
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hex
  norm_num at hV1 hex
  have key : V π M (2 • ξ) d 0 + L π M d 1 ≤ d - L π M d 0 := by
    rcases (L_nonneg (π := π) (M := M) (d := d) 1).eq_or_lt with h1 | h1
    · have hc := conductor hM hp hd h'
      have e1 := prefix_full (H := H) (a := d) (b := 1 / 2) hd.le hc (by linarith) hd2
      have e2 := reflect_pair (layer_measurable π (safe_measurable (η := 2 • ξ) hM) 0)
        (layer_measurable π (fun g => (hM.closed g).measurableSet) 0)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (π ξ) (fun h a b ha hb _ _ hab =>
          short_point hM hp.pos (g₁ := ξ) (by rw [hk]) ha
            (by rw [hk]; norm_num; rw [show (1 : ℝ) / 2 - a = b by linarith]; exact hb))
      have e3 := CoreJia.prefixMass_monotone (layer π (CoreJiaR7.safe M (2 • ξ)) 0) hd2
      unfold L V at *
      linarith
    · have := word_row (η := 2 • ξ) hM hp hd h' hV [1] (by simpa using h1) (by rw [hk]; simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at this
      norm_num at this
      rw [max_eq_left (by linarith)] at this
      linarith
  linarith

end two

theorem inMul_two {H : Type*} [AddCommGroup H] {θ : H} (h : InMul 6 θ) : ∃ ξ, 2 • ξ = θ := by
  obtain ⟨g, hg⟩ := h
  exact ⟨3 • g, by rw [← mul_nsmul]; exact hg⟩

/-- Low-window bound, 8.203. -/
theorem low_window {H : Type} [AddCommGroup H] [Fintype H] (θ : H) (hθ : InMul 6 θ) {v : ℝ}
    (hv : 0 < v) (hv3 : v ≤ 1 / 3) : relSup θ v ≤ v / 4 := by
  suffices key : ∀ (N : ℕ) (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H = N →
      ∀ θ : H, InMul 6 θ → relSup θ v ≤ v / 4 from key _ H rfl θ hθ
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro H _ _ hN θ hθ
  by_cases h2 : 2 ∣ Fintype.card H
  · obtain ⟨H', _, _, π, hπ, hk, he⟩ := exists_kernel (by norm_num : Nat.Prime 2) h2
    obtain ⟨ξ, rfl⟩ := inMul_two hθ
    have hpos : 0 < Fintype.card H' := Fintype.card_pos_iff.mpr ⟨0⟩
    exact (two_step hπ hk ξ hv (by linarith)).trans
      (max_le (ih _ (by omega) H' rfl _ (CoreJiaR7.inMul_map π hθ)) le_rfl)
  -- odd order
  refine relSup_le (by linarith) fun M hM hJ => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨Mt, hA, hm, g, t, ht, htv⟩ := double_cover hM hJ (ε₀ :=
    ((prefixMass M v + prefixMass (CoreJiaR7.safe M θ) v) / 2 - v / 4) / 2) (by linarith)
  have hm' : v / 4 < prefixMass Mt v := by linarith
  set K := labels Mt v with hK
  have hg : ((g, 1) : H × ZMod 2) ∈ K := labels_mem ht htv
  suffices hT : ((θ, 1) : H × ZMod 2) ∈ K by
    linarith [quarter (rel_of_adm hA) hA.avoids hv hv3 hT]
  have hcap := CoreJiaOrdinaryThird.support_capacity (Ω := Mt) K hv.le
    (fun g hg => AddSubgroup.subset_closure hg)
  have hi0 : K.index ≠ 0 := K.index_ne_zero_of_finite
  have hi4 : K.index < 4 := by
    by_contra h4
    have : (4 : ℝ) ≤ K.index := by exact_mod_cast not_lt.mp h4
    linarith [div_le_div_of_nonneg_left hv.le (by norm_num) this]
  obtain ⟨ζ, hζ⟩ := hθ
  have h123 : K.index = 1 ∨ K.index = 2 ∨ K.index = 3 := by omega
  rcases h123 with h | h | h
  · rw [AddSubgroup.index_eq_one.mp h]; trivial
  · -- index 2: the first factor lies in `K`, hence everything
    obtain ⟨m, hm2⟩ : ∃ m, Fintype.card H = 2 * m + 1 := ⟨Fintype.card H / 2, by omega⟩
    have hodd : ∀ x : H, ((x, 0) : H × ZMod 2) ∈ K := fun x => by
      have h1 := CoreJiaOrdinaryThird.double_mem_index_two K h (((m + 1) • x, 0) : H × ZMod 2)
      have e : 2 • (((m + 1) • x, 0) : H × ZMod 2) = (x, 0) := by
        ext
        · show 2 • ((m + 1) • x) = x
          rw [← mul_nsmul, show (m + 1) * 2 = Fintype.card H + 1 by omega, succ_nsmul,
            card_nsmul_eq_zero, zero_add]
        · simp
      rwa [e] at h1
    have := K.add_mem (hodd (θ - g)) hg
    simpa using this
  · have h1 : 3 • ((2 • ζ, 1) : H × ZMod 2) ∈ K := by
      have := K.nsmul_index_mem ((2 • ζ, 1) : H × ZMod 2)
      rwa [h] at this
    have e : 3 • ((2 • ζ, 1) : H × ZMod 2) = (θ, 1) := by
      ext
      · show 3 • (2 • ζ) = θ
        rw [← mul_nsmul]; exact hζ
      · show 3 • (1 : ZMod 2) = 1
        decide
    rwa [e] at h1


theorem scaled_rel {Q : Type*} [AddCommGroup Q] {C : Q → Set ℝ} (hC : RelSource C) {τ : ℝ}
    (hτ : 0 < τ) : RelSource (fun q => (fun y => τ * y) ⁻¹' C q) := by
  refine ⟨fun q t ht => (mul_nonneg_iff_of_pos_left hτ).mp (hC.nonneg q _ ht), fun q =>
    (hC.closed q).preimage (continuous_const.mul continuous_id), by simpa using hC.origin, ?_⟩
  intro g h s t hs ht
  show τ * (s + t) ∈ C (g + h)
  rw [mul_add]
  exact hC.additive _ _ _ _ hs ht

section transfer2
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- **Proposition 8.204**: the order-2 transfer with `ψξ ∈ 6H` on `[1/3,4/9]`. -/
theorem two_transfer {π : G →+ H} (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2)
    {ξ : G} (hξ : InMul 6 (π ξ)) {d B : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 4 / 9)
    (hB : relSup (π (2 • ξ)) d ≤ B) (hBS : (6 * d - 1) / 16 ≤ B) :
    relSup (2 • ξ) d ≤ B := by
  have hd0 : 0 < d := by linarith
  have hB0 : 0 ≤ B := by linarith
  refine relSup_le hB0 fun M hM hJ => ?_
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  set η : G := 2 • ξ with hη
  have hhalf : (1 : ℝ) / (Nat.card π.ker : ℝ) = 1 / 2 := by rw [hk]; norm_num
  have hC0 : RelSource (layer π M 0) := layer_rel hM hp
  rcases le_or_gt (L π M d 0) (2 * B) with hcase | hcase
  · have := qt hπ hM (η := η) hd0.le (by linarith)
    have hm : max (2 * relSup (π η) d) (L π M d 0) ≤ 2 * B := max_le (by linarith) hcase
    linarith
  -- the dense case `b > 2B`
  have hV : 0 < V π M η d 0 := V0_pos hπ hM hJ
  have h3b : d < 3 * L π M d 0 := by linarith
  have hV1 : V π M η d 1 = 0 := by
    rcases (V_nonneg (π := π) (M := M) (η := η) (d := d) 1).eq_or_lt with h | h
    · exact h.symm
    · exfalso
      have hr : Nat.card π.ker - 1 - 1 ≤ 1 := by omega
      have hps := pair_safe hM hd0.le (by linarith) hr h
      rw [hk] at hps
      norm_num at hps
      linarith
  -- the second reflection: `A_0` avoids `(1/2, πξ)`
  have hsp : ∀ (g : H) (s : ℝ), s ∈ layer π (CoreJiaR7.safe M η) 0 g →
      1 / 2 - s ∉ layer π M 0 (π ξ - g) := by
    intro g s hs hc
    refine short_point hM hp.pos (g₁ := ξ) (by rw [hk]) hs ?_
    rw [hhalf]
    exact hc
  have hh0 : (0 : ℝ) < 1 / 2 - d := by linarith
  have hh6 : (1 : ℝ) / 2 - d ≤ 1 / 6 := by linarith
  -- Step A: `μ(C_0;h) + μ(A_0;h) ≤ h/2`
  have hAh : prefixMass (layer π M 0) (1 / 2 - d) +
      prefixMass (layer π (CoreJiaR7.safe M η) 0) (1 / 2 - d) ≤ (1 / 2 - d) / 2 := by
    rcases (CoreJia.prefixMass_nonneg (layer π (CoreJiaR7.safe M η) 0)
      (1 / 2 - d)).eq_or_lt with hz | hz
    · obtain ⟨g, s, hs, hsd⟩ := exists_point_of_pos hV
      have := half_of_hole hC0 (h := 1 / 2 - d) (t := 1 / 2 - s) (g := π ξ - g) hh0.le
        (by linarith [hsd.2]) (hsp g s hs)
      linarith
    · set Ch : H → Set ℝ := fun g => (fun y => (1 / 2 : ℝ) * y) ⁻¹' (layer π M 0 g) with hCh
      set Ah : H → Set ℝ := fun g =>
        (fun y => (1 / 2 : ℝ) * y) ⁻¹' (layer π (CoreJiaR7.safe M η) 0 g) with hAhd
      have hChr : RelSource Ch := scaled_rel hC0 (by norm_num)
      have hsub : ∀ g, Ah g ⊆ CoreJiaR7.safe Ch (π ξ) g := by
        intro g t ht
        refine ⟨layer_mono_source π (CoreJiaR7.safe_subset M η) 0 g ht, fun hc => ?_⟩
        refine hsp g ((1 / 2 : ℝ) * t) ht ?_
        rw [show (1 : ℝ) / 2 - 1 / 2 * t = 1 / 2 * (1 - t) by ring]
        exact hc
      have hscC : prefixMass Ch (2 * (1 / 2 - d)) =
          2 * prefixMass (layer π M 0) (1 / 2 - d) := by
        have := prefixMass_scaled (layer π M 0) (τ := (1 / 2 : ℝ)) (by norm_num) (1 / 2 - d)
        rw [show (1 / 2 - d) / (1 / 2 : ℝ) = 2 * (1 / 2 - d) by ring] at this
        rw [hCh, this]
        ring
      have hscA : prefixMass Ah (2 * (1 / 2 - d)) =
          2 * prefixMass (layer π (CoreJiaR7.safe M η) 0) (1 / 2 - d) := by
        have := prefixMass_scaled (layer π (CoreJiaR7.safe M η) 0) (τ := (1 / 2 : ℝ))
          (by norm_num) (1 / 2 - d)
        rw [show (1 / 2 - d) / (1 / 2 : ℝ) = 2 * (1 / 2 - d) by ring] at this
        rw [hAhd, this]
        ring
      have hmono : prefixMass Ah (2 * (1 / 2 - d)) ≤
          prefixMass (CoreJiaR7.safe Ch (π ξ)) (2 * (1 / 2 - d)) := prefixMass_mono_set hsub _
      have hpos : 0 < prefixMass (CoreJiaR7.safe Ch (π ξ)) (2 * (1 / 2 - d)) := by
        rw [hscA] at hmono; linarith
      have hrel := le_relSup hChr (by linarith : (0 : ℝ) ≤ 2 * (1 / 2 - d)) hpos
      have hlow := low_window (π ξ) hξ (by linarith : (0 : ℝ) < 2 * (1 / 2 - d)) (by linarith)
      rw [hscC, hscA] at *
      linarith
  -- Step B: the window `[h,d]`
  have hwin := reflect_window (X := layer π (CoreJiaR7.safe M η) 0) (Y := layer π M 0)
    (layer_measurable π (safe_measurable (η := η) hM) 0)
    (layer_measurable π (fun g => (hM.closed g).measurableSet) 0)
    (a := 1 / 2 - d) (c := d) (τ := 1 / 2) (by linarith) (by ring) (π ξ)
    (fun g s t hs ht _ _ hst => hsp g s hs (by rw [show (1 : ℝ) / 2 - s = t by linarith]; exact ht))
  have hsplitC := prefixMass_split (layer π M 0) (1 / 2 - d) d
  have hsplitA := prefixMass_split (layer π (CoreJiaR7.safe M η) 0) (1 / 2 - d) d
  have hbu : L π M d 0 + V π M η d 0 ≤ 3 * d / 2 - 1 / 4 := by
    unfold L V
    linarith
  -- Step C: with `x > 0` the two-fold bound
  have hbux : L π M d 0 + V π M η d 0 + L π M d 1 ≤ 4 * B := by
    rcases (L_nonneg (π := π) (M := M) (d := d) 1).eq_or_lt with h1 | h1
    · rw [← h1]; linarith
    have hα : π η ∈ labels (layer π M 0) d :=
      label_of_relSup hd0.le (B := B) hB (by unfold L at hcase; linarith)
    have hav : ∀ (g k : H) (s t : ℝ), s ∈ layer π (CoreJiaR7.safe M η) 0 g →
        t ∈ layer π M 1 k → s ∈ Icc 0 d → t ∈ Icc 0 d →
        1 - (s + t) ∉ layer π M 0 (π η - (g + k)) := by
      intro g k s t hs ht _ _
      have hsum := layer_add π hp
        (fun g g' s u hs hu => CoreJiaR7.safe_add hM hs hu) hs ht
      have hsum' : s + t ∈ layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) (g + k) := by
        rw [hk]
        rw [hk] at hsum
        norm_num at hsum ⊢
        exact hsum
      exact top_hole hsum'
    have hpair := pair_le hC0 hd1 (by linarith : d ≤ 1 / 2) h3b hα
      (layer_measurable π (safe_measurable (η := η) hM) 0)
      (layer_measurable π (fun g => (hM.closed g).measurableSet) 1)
      (fun q t ht _ => layer_mono_source π (CoreJiaR7.safe_subset M η) 0 q ht)
      (fun q t ht _ => layer_anti π M (Nat.zero_le 1) q ht)
      (by unfold V at hV; exact hV) (by unfold L at h1; exact h1) hav
    unfold Pi at hpair
    unfold L V at *
    rcases max_cases 0 (d - 2 * prefixMass (layer π M 0) d) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rw [e] at hpair <;> linarith
  have hex := exact_S (d := d) (η := η) hπ hM
  rw [hk] at hex
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hex
  norm_num at hex
  rw [hV1] at hex
  linarith

end transfer2

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.two_step
#print axioms Shortcut.W8UP.low_window
#print axioms Shortcut.W8UP.two_transfer
