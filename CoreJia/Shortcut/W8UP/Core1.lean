module
public import Shortcut.W8UP.Rows

@[expose] public section


/-! # Infrastructure for the three-layer argument

Image families, the family of points with every lift, the ray of a dense family, and the
two applications of Lemma 8.19 (the middle layer and the time-tripled bottom layer). -/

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

/-! ## Ordinary capacity -/

theorem ordinarySup_le {ν : Q} {d B : ℝ} (hB : 0 ≤ B)
    (h : ∀ Ω : Q → Set ℝ, TargetAdmissible Ω ν → prefixMass Ω d ≤ B) : ordinarySup ν d ≤ B := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (hx | ⟨Ω, hΩ, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hx]; exact hB
  · exact h Ω hΩ

/-- Lemma 8.16: a doubled target has capacity at most `u/3`. -/
theorem ordinarySup_third {ζ : Q} (h2 : ∃ g : Q, ζ = 2 • g) {u : ℝ} (hu : 0 < u)
    (hu2 : u ≤ 1 / 2) : ordinarySup ζ u ≤ u / 3 :=
  ordinarySup_le (by linarith) fun Ω hΩ =>
    CoreJiaOrdinaryThird.doubled_target_bound hΩ h2 hu hu2

/-! ## Image families -/

theorem layer_comp {σ : G →+ H} {π : H →+ Q} (M : G → Set ℝ) (q : Q) :
    layer (π.comp σ) M 0 q = layer π (layer σ M 0) 0 q := by
  ext t
  rw [mem_layer_zero_iff, mem_layer_zero_iff]
  constructor
  · rintro ⟨g, hg, ht⟩
    exact ⟨σ g, hg, (mem_layer_zero_iff _ _ _ _).mpr ⟨g, rfl, ht⟩⟩
  · rintro ⟨h, hh, hth⟩
    obtain ⟨g, hg, ht⟩ := (mem_layer_zero_iff _ _ _ _).mp hth
    exact ⟨g, by simp [AddMonoidHom.comp_apply, hg, hh], ht⟩

theorem layer_rel0 {σ : G →+ H} {M : G → Set ℝ} (hM : RelSource M) : RelSource (layer σ M 0) where
  nonneg := by
    intro h t ht
    obtain ⟨g, -, hg⟩ := (mem_layer_zero_iff _ _ _ _).mp ht
    exact hM.nonneg g t hg
  closed := fun h => layer_closed σ hM.closed 0 h
  origin := (mem_layer_zero_iff _ _ _ _).mpr ⟨0, map_zero σ, hM.origin⟩
  additive := by
    intro g h s t hs ht
    obtain ⟨a, ha, hsa⟩ := (mem_layer_zero_iff _ _ _ _).mp hs
    obtain ⟨b, hb, htb⟩ := (mem_layer_zero_iff _ _ _ _).mp ht
    exact (mem_layer_zero_iff _ _ _ _).mpr ⟨a + b, by rw [map_add, ha, hb], hM.additive _ _ _ _ hsa htb⟩

/-- Adding a point with at least one lift does not lower the lift count. -/
theorem layer_add_zero {σ : G →+ H} {M : G → Set ℝ}
    (hadd : ∀ g g' (s t : ℝ), s ∈ M g → t ∈ M g' → s + t ∈ M (g + g'))
    {a : ℕ} {h h' : H} {s t : ℝ} (hs : s ∈ layer σ M a h) (ht : t ∈ layer σ M 0 h') :
    s + t ∈ layer σ M a (h + h') := by
  classical
  have hA : a + 1 ≤ (fiberPts σ M s h).card := hs
  obtain ⟨g₁, hg₁⟩ : (fiberPts σ M t h').Nonempty := Finset.card_pos.mp (by
    have : 0 + 1 ≤ (fiberPts σ M t h').card := ht
    omega)
  have hsub : (fiberPts σ M s h).image (fun g => g + g₁) ⊆ fiberPts σ M (s + t) (h + h') := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
    refine mem_fiberPts.mpr ⟨?_, hadd _ _ _ _ (mem_fiberPts.mp hg).2 (mem_fiberPts.mp hg₁).2⟩
    rw [map_add, (mem_fiberPts.mp hg).1, (mem_fiberPts.mp hg₁).1]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun u v huv => by simpa using huv)] at hcard
  show a + 1 ≤ _
  omega

/-! ## The family of points with every lift -/

/-- Points lying in every fibre of `Ω` above `h`. -/
def Full (Ω : G → Set ℝ) (σ : G →+ H) (h : H) : Set ℝ := {s | ∀ g : G, σ g = h → s ∈ Ω g}

theorem full_of_top {Ω : G → Set ℝ} {σ : G →+ H} {s : ℝ} {h : H}
    (hs : s ∈ layer σ Ω (Nat.card σ.ker - 1) h) : s ∈ Full Ω σ h := layer_top_all hs

theorem full_add {Ω : G → Set ℝ} {σ : G →+ H}
    (hadd : ∀ g g' (s t : ℝ), s ∈ Ω g → t ∈ Ω g' → s + t ∈ Ω (g + g'))
    {s t : ℝ} {h h' : H} (hs : s ∈ Full Ω σ h) (ht : t ∈ layer σ Ω 0 h') :
    s + t ∈ Full Ω σ (h + h') := by
  intro g hg
  obtain ⟨g₁, hg₁, ht₁⟩ := (mem_layer_zero_iff _ _ _ _).mp ht
  have h2 : σ (g - g₁) = h := by rw [map_sub, hg, hg₁]; abel
  have := hadd _ _ _ _ (hs _ h2) ht₁
  rwa [sub_add_cancel] at this

theorem full_avoid {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν) (σ : G →+ H) :
    (1 : ℝ) ∉ Full Ω σ (σ ν) := fun h => hΩ.avoids (h ν rfl)

/-! ## Lemma 8.19 for the middle layer -/

/-- The middle layer of the triple has mass at most the ordinary capacity of the image target. -/
theorem middle_le_capacity {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν) {σ : G →+ H}
    {m : ℕ} (hkσ : Nat.card σ.ker = 3 ^ (m + 1)) {i : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ 3 ^ m)
    {d : ℝ} (hd : 0 < d) (hd2 : 2 * d < 1) :
    prefixMass (layer σ Ω (2 * 3 ^ m - i)) d ≤ ordinarySup (σ ν) d := by
  classical
  refine sums_avoid_bound (X := layer σ Ω (2 * 3 ^ m - i)) (F := Full Ω σ) (ν := σ ν) hd hd2
    (fun h => layer_closed σ hΩ.closed _ h) ?_ ?_ ?_ (full_avoid hΩ σ)
  · intro h t ht
    obtain ⟨g, -, hg⟩ := (mem_layer_zero_iff _ _ _ _).mp (layer_anti σ Ω (Nat.zero_le _) h ht)
    exact hΩ.nonnegative g t hg
  · intro g h k s t r hs ht hr _ _ _
    exact full_of_top (sigma_triple hΩ.additive hkσ hi1 hil hs ht hr)
  · intro g h s t hs ht _
    exact full_add hΩ.additive hs (layer_anti σ Ω (Nat.zero_le _) h ht)

/-! ## The vacancy window -/

/-- With a full ray inside `C`, the missed part of `[0,τ]` is confined to the vacancy of `C`
on the window `[1-τ, d]`. -/
theorem miss_window {C : Q → Set ℝ} (hC : ∀ q, MeasurableSet (C q)) (α : Q) {τ T d : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hT : 0 ≤ T) (hTd : T ≤ d) (hd1 : d ≤ 1)
    (hray : ∀ q, Ici T ⊆ C q) :
    mass (miss C α τ) ≤ (d - (1 - τ)) - (prefixMass C d - prefixMass C (1 - τ)) := by
  have h2 := miss_le hC α h0 h1
  have h3 := prefix_full (X := C) (T := T) (a := d) (b := 1) (le_trans hT hTd) hray hTd hd1
  linarith

/-! ## Masses are unchanged by the origin -/

theorem prefixMass_union_zeroPiece {X : Q → Set ℝ} (hX : ∀ q, MeasurableSet (X q)) (d : ℝ) :
    prefixMass (fun q => X q ∪ zeroPiece q) d = prefixMass X d := by
  unfold prefixMass intervalMass
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  have hnull : volume (zeroPiece q ∩ Icc 0 d) = 0 := by
    refine measure_mono_null (inter_subset_left) ?_
    unfold zeroPiece
    split_ifs
    · exact Real.volume_singleton
    · exact measure_empty
  rw [union_inter_distrib_right]
  refine le_antisymm ?_ (measure_mono subset_union_left)
  calc volume (X q ∩ Icc 0 d ∪ zeroPiece q ∩ Icc 0 d)
      ≤ volume (X q ∩ Icc 0 d) + volume (zeroPiece q ∩ Icc 0 d) := measure_union_le _ _
    _ = volume (X q ∩ Icc 0 d) := by rw [hnull, add_zero]

theorem prefixMass_zero (X : Q → Set ℝ) : prefixMass X 0 = 0 := by
  unfold prefixMass intervalMass
  have hz : ∀ q : Q, volume (X q ∩ Icc (0 : ℝ) 0) = 0 := fun q =>
    measure_mono_null (inter_subset_right.trans (Set.Icc_self (0 : ℝ)).subset)
      Real.volume_singleton
  simp only [hz, ENNReal.toReal_zero, Finset.sum_const_zero, zero_div]

/-- Mass inside a window is monotone in the family. -/
theorem prefixMass_window_mono {X Y : Q → Set ℝ} (hXY : ∀ q, X q ⊆ Y q)
    (hXm : ∀ q, MeasurableSet (X q)) (hYm : ∀ q, MeasurableSet (Y q)) {a c : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) :
    prefixMass X c - prefixMass X a ≤ prefixMass Y c - prefixMass Y a := by
  have key : ∀ (S : Q → Set ℝ), (∀ q, MeasurableSet (S q)) → ∀ q : Q,
      intervalMass (S q) c - intervalMass (S q) a = (volume (S q ∩ Ioc a c)).toReal := by
    intro S hS q
    have hsplit : S q ∩ Icc 0 c = (S q ∩ Icc 0 a) ∪ (S q ∩ Ioc a c) := by
      ext t
      simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨ht, h0, hc⟩
        rcases le_or_gt t a with h | h
        · exact Or.inl ⟨ht, h0, h⟩
        · exact Or.inr ⟨ht, h, hc⟩
      · rintro (⟨ht, h0, hle⟩ | ⟨ht, hgt, hle⟩)
        · exact ⟨ht, h0, le_trans hle hac⟩
        · exact ⟨ht, le_trans ha hgt.le, hle⟩
    have hdisj : Disjoint (S q ∩ Icc 0 a) (S q ∩ Ioc a c) := by
      refine Set.disjoint_left.mpr fun t ht ht' => ?_
      exact absurd ht.2.2 (not_le.mpr ht'.2.1)
    have hmeas : MeasurableSet (S q ∩ Ioc a c) := (hS q).inter measurableSet_Ioc
    have := measure_union (μ := volume) hdisj hmeas
    unfold intervalMass
    rw [hsplit, this, ENNReal.toReal_add (CoreJia.intervalMass_finite _ _)
      (ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right))]
    ring
  have hfin : ∀ S : Set ℝ, volume (S ∩ Ioc a c) ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right)
  unfold prefixMass
  rw [div_sub_div_same, div_sub_div_same]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [key X hXm q, key Y hYm q]
  exact ENNReal.toReal_mono (hfin (Y q))
    (measure_mono (inter_subset_inter_left _ (hXY q)))

/-! ## The tripling trick -/

/-- A label of the image of `ξ` triples to the label of the target. -/
theorem triple_label {σ : G →+ H} {π : H →+ Q} (hkπ : Nat.card π.ker = 3) {ν ξ : G}
    (hν : ν = 3 • ξ) {h : H} (hπh : π h = π (σ ξ)) : h + (h + h) = σ ν := by
  have hmem : h - σ ξ ∈ π.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hπh, sub_self]
  have hz : (Nat.card (π.ker)) • (⟨h - σ ξ, hmem⟩ : ↥π.ker) = 0 := card_nsmul_eq_zero'
  have hz' : (3 : ℕ) • (h - σ ξ) = 0 := by
    have := congrArg (fun z : ↥π.ker => (z : H)) hz
    rw [hkπ] at this
    simpa using this
  have h3 : (3 : ℕ) • h = (3 : ℕ) • σ ξ :=
    sub_eq_zero.mp (by rw [← nsmul_sub]; exact hz')
  rw [hν, map_nsmul, show h + (h + h) = (3 : ℕ) • h by abel]
  exact h3

/-- A point with every lift whose triple is `1` contradicts admissibility. -/
theorem triple_contra {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν) {σ : G →+ H}
    {w : ℝ} {h : H} (hw : w ∈ layer σ Ω (Nat.card σ.ker - 1) h) (hlab : h + (h + h) = σ ν)
    (hval : w + (w + w) = 1) : False := by
  have h0 : w ∈ layer σ Ω 0 h := layer_anti σ Ω (Nat.zero_le _) h hw
  have h1 : w + w ∈ layer σ Ω (Nat.card σ.ker - 1) (h + h) := layer_add_zero hΩ.additive hw h0
  have h2 : w + w + w ∈ layer σ Ω (Nat.card σ.ker - 1) (h + h + h) :=
    layer_add_zero hΩ.additive h1 h0
  have hl : h + h + h = σ ν := by rw [← hlab]; abel
  have hv : w + w + w = 1 := by rw [← hval]; ring
  rw [hl, hv] at h2
  exact hΩ.avoids (layer_top_all h2 ν rfl)

/-! ## Reflections -/

/-- A sum with every lift reflects away from the image family. -/
theorem avoid_of_top {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν) {σ : G →+ H}
    {π : H →+ Q} {s r : ℝ} {q : Q}
    (hs : s ∈ layer π (layer σ Ω (Nat.card σ.ker - 1)) (Nat.card π.ker - 1) q) (hsr : s + r = 1) :
    r ∉ layer π (layer σ Ω 0) 0 (π (σ ν) - q) :=
  reflect_avoid hΩ (all_lifts_of_layer hs) hsr

/-- A sum whose `σ`-fibres absorb one more `E`-term reflects away from `E₀` itself. -/
theorem avoid_E {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν) {σ : G →+ H} {π : H →+ Q}
    {Y E : H → Set ℝ}
    (hYE : ∀ h h' (s t : ℝ), s ∈ Y h → t ∈ E h' → s + t ∈ layer σ Ω (Nat.card σ.ker - 1) (h + h'))
    {q : Q} {s r : ℝ} (hs : s ∈ layer π Y (Nat.card π.ker - 1) q) (hsr : s + r = 1) :
    r ∉ layer π E 0 (π (σ ν) - q) := by
  intro hr
  obtain ⟨h'', hh'', hr'⟩ := (mem_layer_zero_iff _ _ _ _).mp hr
  have hY := layer_top_all hs (σ ν - h'') (by rw [map_sub, hh'']; abel)
  have hsum := hYE _ _ _ _ hY hr'
  rw [sub_add_cancel, hsr] at hsum
  exact hΩ.avoids (layer_top_all hsum ν rfl)

/-! ## The time-tripled bottom layer -/

/-- Points whose triple has every lift above every label over `q`. -/
def Full3 (Ω : G → Set ℝ) (σ : G →+ H) (π : H →+ Q) (q : Q) : Set ℝ :=
  {t | ∀ h : H, π h = q → ∀ g : G, σ g = 3 • h → t ∈ Ω g}

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.middle_le_capacity
#print axioms Shortcut.W8UP.miss_window
#print axioms Shortcut.W8UP.prefixMass_union_zeroPiece
#print axioms Shortcut.W8UP.ordinarySup_third
#print axioms Shortcut.W8UP.layer_comp
