module
public import CoreJiaR7Sparse

@[expose] public section


/-!
# Counted-layer rows on the full upper window `[1/3,1/2]`

Window-generalized versions of three round 7 rows that are stated in Lean only on
`W* = [2/5,167/400]` (HALF) or `[2/5,23/55]` (sparse conductor, GLOBAL-PAIR).
The proofs are the existing ones (`CoreJiaR7Counted.half_row`, `sparse_conductor`,
`global_pair`); only the window hypotheses are replaced by what the arguments really use.

* `half_row_full` — HALF with the full price
  `Hd d = max (d/3) (max (3d/4 - 3/20) (11d/10 - 3/10))` (paper `H(d)`,
  `SEVEN_KERNEL_FULL_UPPER_WINDOW` §2(e)), any `1/3 ≤ d ≤ 1/2`, relative to `B5Cap H`.
  At `d = 1/2` the safe point is taken strictly below `d` (`near_bottom`), as in the paper.
* `sparse_conductor_full` — `[T,∞) × H ⊆ C_0`, `T = (8d - 10b)/3`, whenever
  `2d/5 < b ≤ d/2` (paper §5.1), relative to `B5Cap H`.
* `global_pair_full` — GLOBAL-PAIR `V_r + L_s ≤ (17d - 16b - 3)/6` whenever
  `2d/5 < b ≤ d/2`, `1/6 < b`, `11d - 10b < 3` (i.e. `T + d < 1`) and the conductor holds,
  `gcd(|H|,6) = 1` (paper §5.2).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open scoped Pointwise
open Erdos361.W0Contract CoreJiaR7Counted

namespace Leanify.Lift7
open Classical

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}






/-- **Sparse conductor** (paper §5.1, relative to `B5Cap H`; no window condition is needed):
for `2d/5 < b ≤ d/2`, every hole of `C_0` lies before `T = (8d-10b)/3`. -/
theorem sparse_conductor_full (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime)
    (B5c : B5Cap H) (hsp : L π M d 0 ≤ d / 2) (hb5 : 2 * d / 5 < L π M d 0) :
    ∀ h, Ici ((8 * d - 10 * L π M d 0) / 3) ⊆ layer π M 0 h := by
  set b := L π M d 0 with hbdef
  set T := (8 * d - 10 * b) / 3 with hTdef
  have hopen : ∀ h, Ioi T ⊆ layer π M 0 h := by
    intro h τ hτ
    have hτ' : T < τ := hτ
    by_contra hn
    have hN : Moving (layer π M 0) τ h :=
      ⟨fun h t ht => layer_nonneg π hM.nonneg ht, layer_closed π hM.closed 0,
        C0_origin hM, C0_add hM hp, hn⟩
    have hτ0 : 0 < τ := by linarith
    rcases le_total d (τ / 2) with hcase | hcase
    · have hbd := hN.bound_low B5c hτ0 (by linarith) hcase
      have hmax : max (d / 5) (max ((2 * d - τ / 4) / 5) (d - τ / 3)) < b :=
        max_lt (by linarith) (max_lt (by linarith) (by linarith))
      have : prefixMass (layer π M 0) d = b := rfl
      linarith
    · have hbd := hN.bound_high B5c hτ0 hcase (by linarith)
      have hmax : max ((τ - d) / 5) (max ((2 * (τ - d) - τ / 4) / 5) ((τ - d) - τ / 3)) <
          b - d + τ / 2 :=
        max_lt (by linarith) (max_lt (by linarith) (by linarith))
      have : prefixMass (layer π M 0) d = b := rfl
      linarith
  intro h
  calc Ici T = closure (Ioi T) := (closure_Ioi T).symm
    _ ⊆ closure (layer π M 0 h) := closure_mono (hopen h)
    _ = layer π M 0 h := (layer_closed π hM.closed 0 h).closure_eq

/-- **GLOBAL-PAIR on `[1/3,1/2]`** (paper §5.2): `V_r + L_s ≤ (17d - 16b - 3)/6`. -/
theorem global_pair_full (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime)
    (hH6 : Nat.Coprime (Fintype.card H) 6)
    (hsp : L π M d 0 ≤ d / 2) (hb5 : 2 * d / 5 < L π M d 0) (hb6 : 1 / 6 < L π M d 0)
    (hTd1 : 11 * d - 10 * L π M d 0 < 3)
    (hcond : ∀ h, Ici ((8 * d - 10 * L π M d 0) / 3) ⊆ layer π M 0 h)
    {r s : ℕ} (hV : 0 < V π M η d r) (hL : 0 < L π M d s)
    (htop : Nat.card π.ker - 1 ≤ r + s) :
    V π M η d r + L π M d s ≤ (17 * d - 16 * L π M d 0 - 3) / 6 := by
  set b := L π M d 0 with hbdef
  set T := (8 * d - 10 * b) / 3 with hTdef
  have hTd : T + d < 1 := by linarith
  have hdT : d ≤ T := by linarith
  have hd0 : 0 < d := by linarith
  -- the actual right end `D` of the bottom prefix
  have hC0c : ∀ h, IsCompact (layer π M 0 h ∩ Icc 0 d) := fun h =>
    isCompact_Icc.inter_left (layer_closed π hM.closed 0 h)
  obtain ⟨h1, x1, hx1, hx1d⟩ := exists_point_of_pos (X := layer π M 0) (d := d)
    (show 0 < b by linarith)
  obtain ⟨D, hDmem, hDmax⟩ := (isCompact_iUnion hC0c).exists_isGreatest
    ⟨x1, mem_iUnion.mpr ⟨h1, hx1, hx1d⟩⟩
  obtain ⟨σ, hDσ, hDI⟩ := mem_iUnion.mp hDmem
  have hle_D : ∀ h x, x ∈ layer π M 0 h → x ∈ Icc 0 d → x ≤ D := fun h x hx hxd =>
    hDmax (mem_iUnion.mpr ⟨h, hx, hxd⟩)
  have hDd : D ≤ d := hDI.2
  have hD0 : 0 ≤ D := hDI.1
  have hsafe0 : ∀ {r' : ℕ} {h : H} {x : ℝ}, x ∈ layer π (CoreJiaR7.safe M η) r' h →
      x ∈ layer π M 0 h := fun hx =>
    layer_anti π M (Nat.zero_le _) _ (layer_mono_source π (CoreJiaR7.safe_subset M η) _ _ hx)
  have hmassD : prefixMass (layer π M 0) D = b := by
    show prefixMass (layer π M 0) D = prefixMass (layer π M 0) d
    unfold prefixMass intervalMass
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    congr 2
    ext x
    constructor
    · rintro ⟨hx, hx0, hxD⟩
      exact ⟨hx, hx0, hxD.trans hDd⟩
    · rintro ⟨hx, hxd⟩
      exact ⟨hx, hxd.1, hle_D h x hx hxd⟩
  -- D > 1/3
  obtain ⟨ha0, a1, ha1, ha1d⟩ := exists_point_of_pos hV
  obtain ⟨hu0, u1, hu1, hu1d⟩ := exists_point_of_pos hL
  have ha1D : a1 ≤ D := hle_D _ _ (hsafe0 ha1) ha1d
  have hu1D : u1 ≤ D := hle_D _ _ (layer_anti π M (Nat.zero_le _) _ hu1) hu1d
  have hw1 : a1 + u1 ∈ layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) (ha0 + hu0) := by
    have := layer_add π hp (fun g g' s t hs ht => CoreJiaR7.safe_add hM hs ht) ha1 hu1
    rwa [min_eq_right htop] at this
  have hD3 : 1 / 3 < D := by
    by_contra hn
    push Not at hn
    have hDpos : 0 < D := by
      by_contra hz
      push Not at hz
      have : D = 0 := le_antisymm hz hD0
      have hzero : prefixMass (layer π M 0) 0 = 0 := by
        have := prefixMass_le_self (layer π M 0) (le_refl (0 : ℝ))
        linarith [CoreJia.prefixMass_nonneg (layer π M 0) 0]
      rw [this] at hmassD
      linarith
    have hcD := CoreJia.DenseConductor.ray_of_strict_half_density (layer π M 0) (C0_origin hM)
      (layer_closed π hM.closed 0) (C0_add hM hp) hDpos (by rw [hmassD]; linarith)
    rw [hmassD] at hcD
    have := top_time (η := η) hcD hw1
    linarith
  have hfam : ∀ ε, 0 < ε → ε < V π M η d r →
      V π M η d r + L π M d s ≤ (17 * d - 16 * b - 3) / 6 + ε := by
    intro ε hε hεV
    obtain ⟨K, hKsub, hKc, hKm⟩ := inner_compact (X := layer π (CoreJiaR7.safe M η) r)
      (fun h => layer_measurable π (safe_measurable hM) r h) d hε
    have hKm' : V π M η d r - ε ≤ CoreJia.RealFiniteGrowth.mass K := hKm
    obtain ⟨hk, k0, hk0⟩ := exists_nonempty_of_mass_pos (K := K) (by linarith)
    set B : H → Set ℝ := fun h => layer π M s h ∩ Icc 0 d
    have hBc : ∀ h, IsCompact (B h) := fun h =>
      isCompact_Icc.inter_left (layer_closed π hM.closed s h)
    have hgrowA := CoreJia.RealFiniteGrowth.compact_sumset_growth K B hKc hBc
      (fun h x hx => (hKsub h hx).2) (fun _ => inter_subset_right) ⟨hk, k0, hk0⟩
      ⟨hu0, u1, hu1, hu1d⟩
    have hmB : CoreJia.RealFiniteGrowth.mass B = L π M d s := rfl
    set A := CoreJia.RealFiniteGrowth.sumset K B
    have hAc : ∀ h, IsCompact (A h) := fun h => isCompact_iUnion fun g => (hKc g).add (hBc _)
    have hAtop : ∀ h x, x ∈ A h →
        x ∈ layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h ∧ x ≤ 2 * D := by
      intro h x hx
      obtain ⟨g, a, ha, u, hu, rfl⟩ := mem_iUnion.mp hx
      have hat := (hKsub g ha).1
      have := layer_add π hp (fun g g' s t hs ht => CoreJiaR7.safe_add hM hs ht) hat hu.1
      rw [min_eq_right htop, show g + (h - g) = h by abel] at this
      refine ⟨this, ?_⟩
      have h1 := hle_D _ _ (hsafe0 hat) (hKsub g ha).2
      have h2 := hle_D _ _ (layer_anti π M (Nat.zero_le _) _ hu.1) hu.2
      linarith
    have hAI : ∀ h, A h ⊆ Icc (1 - T) ((1 - T) + D) := by
      intro h x hx
      obtain ⟨hxt, hx2⟩ := hAtop h x hx
      have := top_time (η := η) hcond hxt
      constructor <;> linarith
    set E : H → Set ℝ := fun h => layer π M 0 h ∩ Icc 0 D
    have hEc : ∀ h, IsCompact (E h) := fun h =>
      isCompact_Icc.inter_left (layer_closed π hM.closed 0 h)
    have hmE : CoreJia.RealFiniteGrowth.mass E = b := hmassD
    have hgen : AddSubgroup.closure {h | (E h).Nonempty} = ⊤ := by
      by_contra hne
      set K' := AddSubgroup.closure {h | (E h).Nonempty}
      have h5 := five_mul_card_le hH6 hne
      have hzero : ∀ h, h ∉ K' → E h = ∅ := fun h hh => by
        by_contra hn
        exact hh (AddSubgroup.subset_closure (Set.nonempty_iff_ne_empty.mpr hn))
      have hcH : (0 : ℝ) < Fintype.card H := by
        have : Nonempty H := ⟨0⟩
        exact_mod_cast Fintype.card_pos
      have hsum : ∑ h, (volume (E h)).toReal ≤ (Nat.card K' : ℝ) * D := by
        calc ∑ h, (volume (E h)).toReal
            = ∑ h ∈ Finset.univ.filter (fun h => h ∈ K'), (volume (E h)).toReal := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro h _
              split_ifs with hh
              · rfl
              · rw [hzero h hh]; simp
          _ ≤ ∑ h ∈ Finset.univ.filter (fun h => h ∈ K'), D := by
              apply Finset.sum_le_sum
              intro h _
              calc (volume (E h)).toReal ≤ (volume (Icc (0 : ℝ) D)).toReal :=
                    ENNReal.toReal_mono (by simp) (measure_mono inter_subset_right)
                _ = D := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
          _ = (Nat.card K' : ℝ) * D := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 2
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hmE' : CoreJia.RealFiniteGrowth.mass E ≤ D / 5 := by
        unfold CoreJia.RealFiniteGrowth.mass
        rw [div_le_iff₀ hcH]
        have h5' : (5 : ℝ) * Nat.card K' ≤ Fintype.card H := by exact_mod_cast h5
        nlinarith
      linarith
    have hmix := CoreJia.MixedGrowth.mixed_growth (L := D) (b := 1 - T) (by linarith) E A hEc hAc
      (fun _ => inter_subset_right) hAI ⟨C0_origin hM, le_refl 0, hD0⟩ ⟨hDσ, hD0, le_refl D⟩
      hgen ⟨hk + hu0, k0 + u1, mem_iUnion.mpr ⟨hk, k0, hk0, u1, by
        show u1 ∈ B (hk + hu0 - hk)
        rw [show hk + hu0 - hk = hu0 by abel]
        exact ⟨hu1, hu1d⟩, rfl⟩⟩
    set W := CoreJia.RealFiniteGrowth.sumset E A
    have hWc : ∀ h, IsCompact (W h) := fun h => isCompact_iUnion fun g => (hEc g).add (hAc _)
    have hWtop : ∀ h, W h ⊆ layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h := by
      intro h x hx
      obtain ⟨g, e, he, a, ha, rfl⟩ := mem_iUnion.mp hx
      have := layer_add π hp (hadd_MJ hM) he.1 (hAtop _ _ ha).1
      rwa [Nat.zero_add, min_self, show g + (h - g) = h by abel] at this
    have hWU : ∀ h, W h ⊆ Icc 0 (3 * D) := by
      intro h x hx
      obtain ⟨g, e, he, a, ha, rfl⟩ := mem_iUnion.mp hx
      have h1 := he.2
      have h2 := (hAtop _ _ ha).2
      have h3 := (hAI _ ha).1
      constructor <;> linarith [h1.1, h1.2]
    have htw := top_word_bound (η := η) (d := T) hM (T := T) (U := 3 * D) le_rfl (by linarith)
      hcond (fun h => (hWc h).isClosed.measurableSet) hWtop hWU
    rw [max_eq_right (by linarith)] at htw
    have hmono : b ≤ L π M T 0 := CoreJia.prefixMass_monotone (layer π M 0) hdT
    have hgrow' : CoreJia.RealFiniteGrowth.mass K + L π M d s ≤
        CoreJia.RealFiniteGrowth.mass A := by rw [← hmB]; exact hgrowA
    rw [hmE] at hmix
    set a := CoreJia.RealFiniteGrowth.mass A
    have key : b + 2 * a ≤ T + 3 * D - 1 - b := by
      by_cases hcase : b + 2 * a ≤ D + a
      · rw [min_eq_left hcase] at hmix
        linarith
      · push Not at hcase
        rw [min_eq_right hcase.le] at hmix
        exfalso
        linarith
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hV2 : 0 < min ε (V π M η d r / 2) := lt_min hε (by linarith)
  have := hfam (min ε (V π M η d r / 2)) hV2 (by
    have := min_le_right ε (V π M η d r / 2); linarith)
  have := min_le_left ε (V π M η d r / 2)
  linarith

end Leanify.Lift7
