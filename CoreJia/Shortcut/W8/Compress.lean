module
public import CoreJia.Mass
public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section


/-!
# Lemma 8.4: compression of an ordinary family along a kernel of prime order

Light copy of `CoreJiaR7Counted` (counted layers, Cauchy–Davenport in the kernel, the exact mass identity;
`CoreJiaR7DenseRows.lean`) and of `Leanify.Seven8.compress_layered` / `compress_layerMass`
(`Leanify/Seven8/Compress.lean`). Those modules sit in the old CoreJia closure (removal list), so the proofs are
copied here. The avoidance proof is a direct, short counting argument (the original goes through the
relative-source `inclusion` lemma).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped Pointwise ENNReal BigOperators

namespace Shortcut.W8.Counted
open Erdos361.W0Contract Erdos361.Final
open Classical

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- Actual points of the fibre family `S` above `(t, h)`. -/
def fiberPts (π : G →+ H) (S : G → Set ℝ) (t : ℝ) (h : H) : Finset G :=
  Finset.univ.filter (fun g => π g = h ∧ t ∈ S g)

/-- `C_i = {(t,h) : #{g ∈ π⁻¹ h : t ∈ S g} ≥ i + 1}`, fibrewise over `H`. -/
def layer (π : G →+ H) (S : G → Set ℝ) (i : ℕ) (h : H) : Set ℝ :=
  {t | i + 1 ≤ (fiberPts π S t h).card}

theorem mem_layer_iff (π : G →+ H) (S : G → Set ℝ) (i : ℕ) (h : H) (t : ℝ) :
    t ∈ layer π S i h ↔
      ∃ F : Finset G, i + 1 ≤ F.card ∧ ∀ g ∈ F, π g = h ∧ t ∈ S g := by
  constructor
  · intro ht
    exact ⟨fiberPts π S t h, ht, fun g hg => (Finset.mem_filter.mp hg).2⟩
  · rintro ⟨F, hF, hFm⟩
    refine le_trans hF (Finset.card_le_card ?_)
    intro g hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFm g hg⟩

theorem layer_eq (π : G →+ H) (S : G → Set ℝ) (i : ℕ) (h : H) :
    layer π S i h =
      ⋃ F : Finset G, ⋃ (_ : i + 1 ≤ F.card ∧ ∀ g ∈ F, π g = h),
        ⋂ g ∈ F, S g := by
  ext t
  rw [mem_layer_iff]
  simp only [mem_iUnion, mem_iInter, exists_prop]
  constructor
  · rintro ⟨F, hF, hFm⟩
    exact ⟨F, ⟨hF, fun g hg => (hFm g hg).1⟩, fun g hg => (hFm g hg).2⟩
  · rintro ⟨F, ⟨hF, hπ⟩, hS⟩
    exact ⟨F, hF, fun g hg => ⟨hπ g hg, hS g hg⟩⟩

theorem layer_closed (π : G →+ H) {S : G → Set ℝ} (hS : ∀ g, IsClosed (S g))
    (i : ℕ) (h : H) : IsClosed (layer π S i h) := by
  rw [layer_eq]
  exact isClosed_iUnion_of_finite fun F => isClosed_iUnion_of_finite fun _ =>
    isClosed_iInter fun g => isClosed_iInter fun _ => hS g

theorem layer_measurable (π : G →+ H) {S : G → Set ℝ}
    (hS : ∀ g, MeasurableSet (S g)) (i : ℕ) (h : H) :
    MeasurableSet (layer π S i h) := by
  rw [layer_eq]
  exact MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun g => MeasurableSet.iInter fun _ => hS g

theorem layer_anti (π : G →+ H) (S : G → Set ℝ) {i j : ℕ} (hij : i ≤ j) (h : H) :
    layer π S j h ⊆ layer π S i h := fun _ ht =>
  le_trans (show i + 1 ≤ j + 1 by omega) ht

theorem layer_nonneg (π : G →+ H) {S : G → Set ℝ} (hS : ∀ g t, t ∈ S g → 0 ≤ t)
    {i : ℕ} {h : H} {t : ℝ} (ht : t ∈ layer π S i h) : 0 ≤ t := by
  obtain ⟨g, hg⟩ := Finset.card_pos.mp
    (show 0 < (fiberPts π S t h).card from lt_of_lt_of_le (Nat.succ_pos i) ht)
  exact hS g t (Finset.mem_filter.mp hg).2.2

theorem le_minOrder_ker (π : G →+ H) (hp : (Nat.card π.ker).Prime) :
    ((Nat.card π.ker : ℕ) : ℕ∞) ≤ AddMonoid.minOrder π.ker := by
  refine AddMonoid.le_minOrder.mpr fun a ha _ => ?_
  have hdvd : addOrderOf a ∣ Nat.card π.ker := addOrderOf_dvd_natCard a
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) ha
  · rw [h1]

theorem fiber_cauchy_davenport (π : G →+ H) (hp : (Nat.card π.ker).Prime)
    {A B C : Finset G} {a0 b0 : G} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B)
    (hA : ∀ a ∈ A, π a = π a0) (hB : ∀ b ∈ B, π b = π b0)
    (hC : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) :
    min (Nat.card π.ker) (A.card + B.card - 1) ≤ C.card := by
  set K := π.ker
  let A' : Finset K := Finset.univ.filter (fun k => a0 + (k : G) ∈ A)
  let B' : Finset K := Finset.univ.filter (fun k => b0 + (k : G) ∈ B)
  have emb (c : G) : Function.Injective (fun k : K => c + (k : G)) := by
    intro x y hxy
    exact Subtype.ext (add_left_cancel hxy)
  have hcardA : A.card ≤ A'.card := by
    have : A ⊆ A'.map ⟨_, emb a0⟩ := by
      intro a ha
      have hk : a - a0 ∈ K := by
        rw [AddMonoidHom.mem_ker, map_sub, hA a ha, sub_self]
      refine Finset.mem_map.mpr ⟨⟨a - a0, hk⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩
      · simp
    simpa using Finset.card_le_card this
  have hcardB : B.card ≤ B'.card := by
    have : B ⊆ B'.map ⟨_, emb b0⟩ := by
      intro b hb
      have hk : b - b0 ∈ K := by
        rw [AddMonoidHom.mem_ker, map_sub, hB b hb, sub_self]
      refine Finset.mem_map.mpr ⟨⟨b - b0, hk⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩
      · simp
    simpa using Finset.card_le_card this
  have hsum : (A' + B').card ≤ C.card := by
    have : (A' + B').map ⟨_, emb (a0 + b0)⟩ ⊆ C := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hk
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have := hC _ hu' _ hv'
      simp only [Function.Embedding.coeFn_mk, AddSubgroup.coe_add]
      convert this using 1
      abel
    simpa using Finset.card_le_card this
  have hA'ne : A'.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha0⟩⟩
  have hB'ne : B'.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb0⟩⟩
  have hcd := cauchy_davenport_minOrder_add hA'ne hB'ne
  have hmo := le_minOrder_ker π hp
  have h2 : min (Nat.card K) (A'.card + B'.card - 1) ≤ (A' + B').card := by
    rcases min_le_iff.mp hcd with h | h
    · have : ((Nat.card K : ℕ) : ℕ∞) ≤ ((A' + B').card : ℕ∞) := hmo.trans h
      exact (min_le_left _ _).trans (by exact_mod_cast this)
    · exact (min_le_right _ _).trans (by exact_mod_cast h)
  have h3 : min (Nat.card K) (A.card + B.card - 1) ≤ min (Nat.card K) (A'.card + B'.card - 1) :=
    min_le_min_left _ (by omega)
  omega

/-- Counted layers inherit the capped addition law. -/
theorem layer_add (π : G →+ H) (hp : (Nat.card π.ker).Prime) {S T U : G → Set ℝ}
    (hadd : ∀ g g' s u, s ∈ S g → u ∈ T g' → s + u ∈ U (g + g'))
    {i j : ℕ} {h h' : H} {t u : ℝ}
    (ht : t ∈ layer π S i h) (hu : u ∈ layer π T j h') :
    t + u ∈ layer π U (min (i + j) (Nat.card π.ker - 1)) (h + h') := by
  set A := fiberPts π S t h
  set B := fiberPts π T u h'
  have hAc : i + 1 ≤ A.card := ht
  have hBc : j + 1 ≤ B.card := hu
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hAm := fun a (ha : a ∈ A) => (Finset.mem_filter.mp ha).2
  have hBm := fun b (hb : b ∈ B) => (Finset.mem_filter.mp hb).2
  have hcd := fiber_cauchy_davenport π hp ha0 hb0
    (C := fiberPts π U (t + u) (h + h'))
    (fun a ha => by rw [(hAm a ha).1, (hAm a0 ha0).1])
    (fun b hb => by rw [(hBm b hb).1, (hBm b0 hb0).1])
    (fun a ha b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [map_add, (hAm a ha).1, (hBm b hb).1],
      hadd _ _ _ _ (hAm a ha).2 (hBm b hb).2⟩)
  have hp2 := hp.two_le
  show min (i + j) (Nat.card π.ker - 1) + 1 ≤ (fiberPts π U (t + u) (h + h')).card
  omega

/-- A finset inside one fibre has at most `|ker π|` points. -/
theorem card_le_ker_of_fiber (π : G →+ H) (F : Finset G) (h : H) (hF : ∀ g ∈ F, π g = h) :
    F.card ≤ Nat.card π.ker := by
  rcases F.eq_empty_or_nonempty with he | ⟨g0, hg0⟩
  · simp [he]
  · have hπ0 := hF g0 hg0
    have emb : Function.Injective (fun k : ↥π.ker => g0 + (k : G)) := by
      intro x y hxy
      exact Subtype.ext (add_left_cancel hxy)
    have hsub : F ⊆ (Finset.univ : Finset ↥π.ker).map ⟨_, emb⟩ := by
      intro g hg
      have hk : g - g0 ∈ π.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hF g hg, hπ0, sub_self]
      refine Finset.mem_map.mpr ⟨⟨g - g0, hk⟩, Finset.mem_univ _, ?_⟩
      show g0 + (g - g0) = g
      abel
    calc F.card ≤ _ := Finset.card_le_card hsub
      _ = Nat.card π.ker := by
        rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]

theorem card_fiberPts_le (π : G →+ H) (S : G → Set ℝ) (t : ℝ) (h : H) :
    (fiberPts π S t h).card ≤ Nat.card π.ker :=
  card_le_ker_of_fiber π _ h (fun g hg => (Finset.mem_filter.mp hg).2.1)

/-- Pointwise counting identity. -/
theorem indicator_sum (π : G →+ H) (S : G → Set ℝ) (h : H) (I : Set ℝ) (t : ℝ) :
    ∑ i ∈ Finset.range (Nat.card π.ker), (layer π S i h ∩ I).indicator (1 : ℝ → ℝ≥0∞) t =
      ∑ g ∈ Finset.univ.filter (fun g => π g = h), (S g ∩ I).indicator (1 : ℝ → ℝ≥0∞) t := by
  by_cases hI : t ∈ I
  · simp only [Set.indicator_apply, Set.mem_inter_iff, hI, and_true, Pi.one_apply]
    rw [Finset.sum_boole, Finset.sum_boole]
    have hc := card_fiberPts_le π S t h
    have e1 : (Finset.range (Nat.card π.ker)).filter (fun i => t ∈ layer π S i h) =
        Finset.range (fiberPts π S t h).card := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      change i < Nat.card π.ker ∧ i + 1 ≤ (fiberPts π S t h).card ↔ _
      omega
    have e2 : (Finset.univ.filter (fun g => π g = h)).filter (fun g => t ∈ S g) =
        fiberPts π S t h := by
      unfold fiberPts
      rw [Finset.filter_filter]
    rw [e1, e2, Finset.card_range]
  · simp [hI]

theorem volume_sum_layers (π : G →+ H) {S : G → Set ℝ} (hS : ∀ g, MeasurableSet (S g))
    (h : H) {I : Set ℝ} (hI : MeasurableSet I) :
    ∑ i ∈ Finset.range (Nat.card π.ker), volume (layer π S i h ∩ I) =
      ∑ g ∈ Finset.univ.filter (fun g => π g = h), volume (S g ∩ I) := by
  have hL : ∀ i, MeasurableSet (layer π S i h ∩ I) :=
    fun i => (layer_measurable π hS i h).inter hI
  have hM : ∀ g, MeasurableSet (S g ∩ I) := fun g => (hS g).inter hI
  rw [Finset.sum_congr rfl (fun i _ => (lintegral_indicator_one (μ := volume) (hL i)).symm),
    Finset.sum_congr rfl (fun g _ => (lintegral_indicator_one (μ := volume) (hM g)).symm),
    ← lintegral_finsetSum _ (fun i _ => measurable_one.indicator (hL i)),
    ← lintegral_finsetSum _ (fun g _ => measurable_one.indicator (hM g))]
  congr 1
  funext t
  exact indicator_sum π S h I t

/-- `|G| = |ker π| · |H|` for surjective `π`. -/
theorem card_eq_ker_mul (π : G →+ H) (hπ : Function.Surjective π) :
    Fintype.card G = Nat.card π.ker * Fintype.card H := by
  have h1 : Nat.card G = Nat.card (G ⧸ π.ker) * Nat.card π.ker :=
    π.ker.card_eq_card_quotient_mul_card_addSubgroup
  have h2 : Nat.card (G ⧸ π.ker) = Nat.card H :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := H), h1, h2, mul_comm]

/-- **EXACT.** `Σ_{i<p} μ_H(C_i(S)^[d]) = p · μ_G(S^[d])`. -/
theorem exact (π : G →+ H) (hπ : Function.Surjective π) {S : G → Set ℝ}
    (hS : ∀ g, MeasurableSet (S g)) (d : ℝ) :
    ∑ i ∈ Finset.range (Nat.card π.ker), prefixMass (layer π S i) d =
      (Nat.card π.ker : ℝ) * prefixMass S d := by
  have hfib : ∀ h : H,
      ∑ i ∈ Finset.range (Nat.card π.ker), (volume (layer π S i h ∩ Icc 0 d)).toReal =
        ∑ g ∈ Finset.univ.filter (fun g => π g = h), (volume (S g ∩ Icc 0 d)).toReal := by
    intro h
    rw [← ENNReal.toReal_sum (fun i _ => CoreJia.intervalMass_finite _ _),
      ← ENNReal.toReal_sum (fun g _ => CoreJia.intervalMass_finite _ _),
      volume_sum_layers π hS h measurableSet_Icc]
  unfold prefixMass intervalMass
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl (fun h _ => hfib h),
    Finset.sum_fiberwise Finset.univ π (fun g => (volume (S g ∩ Icc 0 d)).toReal)]
  have hH : (0 : ℝ) < Fintype.card H := by
    have : Nonempty H := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast Nat.card_pos
  rw [card_eq_ker_mul π hπ]
  push_cast
  field_simp

/-- Lemma 8.4: the counted layers form a legal `(|ker π| - 1)`-layered family with target `π ν`. -/
theorem compress_layered (π : G →+ H) (hp : (Nat.card π.ker).Prime) {Ω : G → Set ℝ} {ν : G}
    (hΩ : TargetAdmissible Ω ν) :
    Layered (Nat.card π.ker - 1) (π ν) (fun i h => layer π Ω i h) where
  nonnegative := fun _ _ _ _ ht => layer_nonneg π hΩ.nonnegative ht
  closed := fun i _ h => layer_closed π hΩ.closed i h
  nested := fun _ _ hij _ h => layer_anti π Ω hij h
  origin := by
    show 0 + 1 ≤ (fiberPts π Ω 0 0).card
    exact Finset.card_pos.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero π, hΩ.origin⟩⟩
  additive := fun i j _ _ g h s t hs ht => layer_add π hp hΩ.additive hs ht
  avoids := by
    intro h1
    have hc : Nat.card π.ker - 1 + 1 ≤ (fiberPts π Ω 1 (π ν)).card := h1
    have hK := hp.pos
    let Fib : Finset G := Finset.univ.filter (fun g => π g = π ν)
    have hsub : fiberPts π Ω 1 (π ν) ⊆ Fib := fun g hg =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.1⟩
    have hFib : Fib.card ≤ Nat.card π.ker :=
      card_le_ker_of_fiber π Fib (π ν) (fun g hg => (Finset.mem_filter.mp hg).2)
    have heq : fiberPts π Ω 1 (π ν) = Fib := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hν : ν ∈ fiberPts π Ω 1 (π ν) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact hΩ.avoids (Finset.mem_filter.mp hν).2.2

/-- EXACT: the compressed layer mass is the prefix mass of the source. -/
theorem compress_layerMass (π : G →+ H) (hπ : Function.Surjective π) {Ω : G → Set ℝ}
    (hΩ : ∀ g, IsClosed (Ω g)) (d : ℝ) :
    layerMass (Nat.card π.ker - 1) (fun i h => layer π Ω i h) d = prefixMass Ω d := by
  have hK : 0 < Nat.card π.ker := Nat.card_pos
  have hex := exact π hπ (S := Ω) (fun g => (hΩ g).measurableSet) d
  unfold layerMass
  rw [Nat.sub_add_cancel hK]
  rw [hex]
  have : (Nat.card π.ker : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp

end Shortcut.W8.Counted

#print axioms Shortcut.W8.Counted.compress_layered
#print axioms Shortcut.W8.Counted.compress_layerMass
