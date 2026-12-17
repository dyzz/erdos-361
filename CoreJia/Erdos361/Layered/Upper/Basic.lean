module
public import Erdos361.Layered.Upper.Lifts

@[expose] public section


/-!
# Auxiliary facts for the kernel steps

Masses of families, layers along a quotient map, capacities, and multiples of the target.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource InMul relSup safe)
open CoreJiaR7Counted

namespace Shortcut.W8UP

variable {G H Q : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [AddCommGroup Q] [Fintype Q]

/-! ## Masses -/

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

theorem prefixMass_zero (X : Q → Set ℝ) : prefixMass X 0 = 0 := by
  unfold prefixMass intervalMass
  have hz : ∀ q : Q, volume (X q ∩ Icc (0 : ℝ) 0) = 0 := fun q =>
    measure_mono_null (inter_subset_right.trans (Set.Icc_self (0 : ℝ)).subset)
      Real.volume_singleton
  simp only [hz, ENNReal.toReal_zero, Finset.sum_const_zero, zero_div]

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

/-- With a full ray inside `C`, the missed part of `[0,τ]` is confined to the vacancy of `C`
on the window `[1-τ, d]`. -/
theorem miss_window {C : Q → Set ℝ} (hC : ∀ q, MeasurableSet (C q)) (α : Q) {τ T d : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hT : 0 ≤ T) (hTd : T ≤ d) (hd1 : d ≤ 1)
    (hray : ∀ q, Ici T ⊆ C q) :
    mass (miss C α τ) ≤ (d - (1 - τ)) - (prefixMass C d - prefixMass C (1 - τ)) := by
  have h2 := miss_le hC α h0 h1
  have h3 := prefix_full (X := C) (T := T) (a := d) (b := 1) (le_trans hT hTd) hray hTd hd1
  linarith

theorem scaled_rel {Q : Type*} [AddCommGroup Q] {C : Q → Set ℝ} (hC : RelSource C) {τ : ℝ}
    (hτ : 0 < τ) : RelSource (fun q => (fun y => τ * y) ⁻¹' C q) := by
  refine ⟨fun q t ht => (mul_nonneg_iff_of_pos_left hτ).mp (hC.nonneg q _ ht), fun q =>
    (hC.closed q).preimage (continuous_const.mul continuous_id), by simpa using hC.origin, ?_⟩
  intro g h s t hs ht
  show τ * (s + t) ∈ C (g + h)
  rw [mul_add]
  exact hC.additive _ _ _ _ hs ht

/-! ## Layers -/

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

/-- Three times a label over `q` does not depend on the choice of the label. -/
theorem nsmul_three_eq {π : H →+ Q} (hkπ : Nat.card π.ker = 3) {h h' : H} (hq : π h = π h') :
    (3 : ℕ) • h = (3 : ℕ) • h' := by
  have hmem : h - h' ∈ π.ker := by rw [AddMonoidHom.mem_ker, map_sub, hq, sub_self]
  have hz : (Nat.card (π.ker)) • (⟨h - h', hmem⟩ : ↥π.ker) = 0 := card_nsmul_eq_zero'
  have hz' : (3 : ℕ) • (h - h') = 0 := by
    have := congrArg (fun z : ↥π.ker => (z : H)) hz
    rw [hkπ] at this
    simpa using this
  exact sub_eq_zero.mp (by rw [← nsmul_sub]; exact hz')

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

/-! ## Capacities -/

theorem ordinarySup_le {ν : Q} {d B : ℝ} (hB : 0 ≤ B)
    (h : ∀ Ω : Q → Set ℝ, TargetAdmissible Ω ν → prefixMass Ω d ≤ B) : ordinarySup ν d ≤ B := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (hx | ⟨Ω, hΩ, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hx]; exact hB
  · exact h Ω hΩ

theorem env_le_relSup {Q : Type*} [AddCommGroup Q] [Fintype Q] (α : Q) {d : ℝ} (hd : 0 ≤ d) :
    envelope d ≤ relSup α d :=
  (CoreJia.Ordinary.envelope_le_ordinarySup α hd).trans (CoreJiaR7.ordinarySup_le_relSup α hd)

/-- A group with one element has at most the capacity of `Unit`. -/
theorem relSup_le_unit {G : Type} [AddCommGroup G] [Fintype G] (hG : Fintype.card G = 1) (ν : G)
    {d : ℝ} (hd0 : 0 ≤ d) : relSup ν d ≤ relSup (0 : Unit) d := by
  have hz : ∀ y : G, y = 0 := by
    rw [Fintype.card_eq_one_iff] at hG
    obtain ⟨x, hx⟩ := hG
    intro y; rw [hx y, hx 0]
  let π : Unit →+ G := 0
  have hπ : Function.Surjective π := fun y => ⟨0, by rw [hz y]; rfl⟩
  have := relSup_quotient_le hπ (0 : Unit) hd0
  have e : π 0 = ν := by rw [hz ν]; rfl
  rwa [e] at this

/-! ## Multiples -/

/-- If `p` does not divide `|G|`, then every target is a `p`-th multiple. -/
theorem inMul_of_not_dvd {G : Type*} [AddCommGroup G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (h : ¬ p ∣ Fintype.card G) (ν : G) : InMul p ν := by
  have hcop : Nat.Coprime p (Fintype.card G) := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
  have hz : IsCoprime (p : ℤ) (Fintype.card G : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa [Int.gcd_natCast_natCast] using hcop)
  obtain ⟨a, b, hab⟩ := hz
  refine ⟨a • ν, ?_⟩
  have hcard : (Fintype.card G : ℤ) • ν = 0 := by
    have : (Fintype.card G) • ν = 0 := by
      rw [← Nat.card_eq_fintype_card]
      exact card_nsmul_eq_zero'
    simpa using this
  have : ((a * p + b * Fintype.card G : ℤ)) • ν = ν := by
    rw [show (a * p + b * Fintype.card G : ℤ) = 1 by linarith [hab]]
    simp
  rw [add_smul, mul_smul, mul_smul, hcard, smul_zero, add_zero] at this
  calc ((p : ℕ) • (a • ν)) = (p : ℤ) • (a • ν) := (natCast_zsmul _ _).symm
    _ = a • ((p : ℤ) • ν) := smul_comm _ _ _
    _ = ν := this

theorem inMul_six_two {G : Type*} [AddCommGroup G] {ν : G} (h : InMul 6 ν) : InMul 2 ν := by
  obtain ⟨g, hg⟩ := h
  exact ⟨3 • g, by rw [← mul_nsmul]; exact hg⟩

theorem inMul_six_three {G : Type*} [AddCommGroup G] {ν : G} (h : InMul 6 ν) : InMul 3 ν := by
  obtain ⟨g, hg⟩ := h
  exact ⟨2 • g, by rw [← mul_nsmul]; exact hg⟩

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

end Shortcut.W8UP
end
