module
public import CRAssembly
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped BigOperators Pointwise

namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.A5Payment

variable {Q : Type*} [AddCommGroup Q] {p : ℕ} [NeZero p]

def occupied (Ω : Q × ZMod p → Set ℝ) (g : Q) (t : ℝ) : Finset (ZMod p) :=
  open Classical in Finset.univ.filter (fun z => t ∈ Ω (g, z))

omit [AddCommGroup Q] in
theorem mem_occupied (Ω : Q × ZMod p → Set ℝ) (g : Q) (t : ℝ) (z : ZMod p) :
    z ∈ occupied Ω g t ↔ t ∈ Ω (g, z) := by
  classical
  simp [occupied]

def occupancyLayers (Ω : Q × ZMod p → Set ℝ) (i : ℕ) (g : Q) : Set ℝ :=
  {t | i < (occupied Ω g t).card}

omit [AddCommGroup Q] in
private theorem occupied_card_le (Ω : Q × ZMod p → Set ℝ) (g : Q) (t : ℝ) :
    (occupied Ω g t).card ≤ p := by
  simpa using (Finset.card_le_univ (occupied Ω g t))

omit [AddCommGroup Q] in
theorem occupancyLayers_closed {Ω : Q × ZMod p → Set ℝ}
    (hclosed : ∀ x, IsClosed (Ω x)) (i : ℕ) (g : Q) :
    IsClosed (occupancyLayers Ω i g) := by
  classical
  have he : occupancyLayers Ω i g =
      ⋃ A : {s : Finset (ZMod p) // i < s.card}, ⋂ z ∈ A.val, Ω (g, z) := by
    ext t
    simp only [occupancyLayers, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro ht
      exact ⟨⟨occupied Ω g t, ht⟩, fun z hz => (mem_occupied Ω g t z).mp hz⟩
    · rintro ⟨A, hA⟩
      exact A.property.trans_le (Finset.card_le_card
        (fun z hz => (mem_occupied Ω g t z).mpr (hA z hz)))
  rw [he]
  exact isClosed_iUnion_of_finite (fun _ => isClosed_iInter (fun z =>
    isClosed_iInter (fun _ => hclosed (g, z))))

/-- The exact occupation thresholds of actual prime fibres satisfy the
original capped addition law by Cauchy–Davenport. -/
private theorem occupancyLayers_admissible {Ω : Q × ZMod p → Set ℝ}
    {ν : Q × ZMod p} (hp : p.Prime) (hΩ : TargetAdmissible Ω ν) :
    Layered (p - 1) ν.1 (occupancyLayers Ω) := by
  classical
  refine ⟨?_, fun i _ g => occupancyLayers_closed hΩ.closed i g, ?_, ?_, ?_, ?_⟩
  · intro i _ g t ht
    have h : i < (occupied Ω g t).card := ht
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (occupied Ω g t).card)
    exact hΩ.nonnegative (g, z) t ((mem_occupied Ω g t z).mp hz)
  · intro i j hij _ g t ht
    exact lt_of_le_of_lt hij ht
  · exact Finset.card_pos.mpr ⟨0, (mem_occupied Ω 0 0 0).mpr hΩ.origin⟩
  · intro i j _ _ g h s t hs ht
    have hs' : i < (occupied Ω g s).card := hs
    have ht' : j < (occupied Ω h t).card := ht
    have hsub : occupied Ω g s + occupied Ω h t ⊆ occupied Ω (g + h) (s + t) := by
      intro z hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Finset.mem_add.mp hz
      exact (mem_occupied Ω _ _ _).mpr
        (hΩ.additive _ _ _ _ ((mem_occupied Ω g s z₁).mp hz₁)
          ((mem_occupied Ω h t z₂).mp hz₂))
    have hc := (ZMod.cauchy_davenport hp (Finset.card_pos.mp (by omega : 0 < _))
      (Finset.card_pos.mp (by omega : 0 < _))).trans (Finset.card_le_card hsub)
    have hp0 := hp.pos
    change min (i + j) (p - 1) < (occupied Ω (g + h) (s + t)).card
    omega
  · intro ht
    have hc : p - 1 < (occupied Ω ν.1 1).card := ht
    have hfull : occupied Ω ν.1 1 = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [ZMod.card]
      have := occupied_card_le Ω ν.1 1
      omega
    apply hΩ.avoids
    exact (mem_occupied Ω ν.1 1 ν.2).mp (by simp [hfull])

def cutoffIndicator (A : Set ℝ) (d : ℝ) : ℝ → ℝ :=
  (A ∩ Icc 0 d).indicator (fun _ => 1)

theorem cutoffIndicator_integrable {A : Set ℝ} (hA : IsClosed A) (d : ℝ) :
    Integrable (cutoffIndicator A d) := by
  apply (integrable_indicator_iff (hA.measurableSet.inter measurableSet_Icc)).mpr
  exact integrableOn_const
    (measure_mono Set.inter_subset_right |>.trans_lt (measure_Icc_lt_top (μ := volume))).ne

theorem integral_cutoffIndicator {A : Set ℝ} (hA : IsClosed A) (d : ℝ) :
    (∫ t, cutoffIndicator A d t) = intervalMass A d := by
  exact integral_indicator_one (hA.measurableSet.inter measurableSet_Icc)

omit [AddCommGroup Q] in
private theorem sum_occupancy_indicators (Ω : Q × ZMod p → Set ℝ) (g : Q) (d t : ℝ) :
    (∑ i ∈ Finset.range p, cutoffIndicator (occupancyLayers Ω i g) d t) =
      ∑ z : ZMod p, cutoffIndicator (Ω (g, z)) d t := by
  classical
  by_cases ht : t ∈ Icc (0 : ℝ) d
  · simp only [cutoffIndicator, indicator_apply, mem_inter_iff, ht, and_true]
    have hr : (Finset.range p).filter (fun i => t ∈ occupancyLayers Ω i g) =
        Finset.range (occupied Ω g t).card := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro hi
        have hc := Finset.mem_range.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (hc.trans_le (occupied_card_le Ω g t)), hc⟩
    rw [← Finset.sum_filter, ← Finset.sum_filter, hr]
    simp [occupied]
  · simp [cutoffIndicator, ht]

omit [AddCommGroup Q] in
theorem sum_occupancy_intervalMass {Ω : Q × ZMod p → Set ℝ}
    (hclosed : ∀ x, IsClosed (Ω x)) (g : Q) (d : ℝ) :
    (∑ i ∈ Finset.range p, intervalMass (occupancyLayers Ω i g) d) =
      ∑ z : ZMod p, intervalMass (Ω (g, z)) d := by
  simp_rw [← integral_cutoffIndicator (occupancyLayers_closed hclosed _ _),
    ← integral_cutoffIndicator (hclosed _)]
  rw [← integral_finsetSum (Finset.range p) (fun i _ =>
    cutoffIndicator_integrable (occupancyLayers_closed hclosed i g) d)]
  rw [← integral_finsetSum Finset.univ (fun z _ => cutoffIndicator_integrable (hclosed (g, z)) d)]
  exact integral_congr_ae (Filter.Eventually.of_forall (sum_occupancy_indicators Ω g d))

omit [AddCommGroup Q] in
private theorem occupancyLayers_mass [Fintype Q] {Ω : Q × ZMod p → Set ℝ}
    (hclosed : ∀ x, IsClosed (Ω x)) (d : ℝ) :
    layerMass (p - 1) (occupancyLayers Ω) d = prefixMass Ω d := by
  have hp : p - 1 + 1 = p := by have := NeZero.pos p; omega
  unfold layerMass prefixMass
  rw [hp, ← Finset.sum_div, Finset.sum_comm]
  simp_rw [sum_occupancy_intervalMass hclosed]
  rw [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, Nat.cast_mul, div_div]

def primeFibreLayers {n p : ℕ} [NeZero p] (hcop : n.Coprime p)
    (Ω : ZMod (n * p) → Set ℝ) : ℕ → ZMod n → Set ℝ :=
  occupancyLayers (fun x => Ω ((ZMod.chineseRemainder hcop).symm x))

/-- The exact threshold layers of the actual prime fibres in CRT coordinates. -/
theorem primeFibreLayers_spec {n p : ℕ} [NeZero n] [NeZero p] [NeZero (n * p)]
    (hp : p.Prime) (hcop : n.Coprime p) {ν : ZMod (n * p)}
    {Ω : ZMod (n * p) → Set ℝ} (hΩ : TargetAdmissible Ω ν) (d : ℝ) :
    Layered (p - 1) (ν.val : ZMod n) (primeFibreLayers hcop Ω) ∧
      layerMass (p - 1) (primeFibreLayers hcop Ω) d = prefixMass Ω d := by
  let E := (ZMod.chineseRemainder hcop).toAddEquiv
  let A : ZMod n × ZMod p → Set ℝ := fun x => Ω (E.symm x)
  have hA : TargetAdmissible A (E ν) := by
    refine ⟨fun x t ht => hΩ.nonnegative _ t ht, fun x => hΩ.closed _, ?_, ?_, ?_⟩
    · simpa [A, map_zero] using hΩ.origin
    · intro x y s t hs ht
      simpa [A, map_add] using hΩ.additive (E.symm x) (E.symm y) s t hs ht
    · simpa [A] using hΩ.avoids
  have hm : prefixMass A d = prefixMass Ω d := by
    have hsum : (∑ x, intervalMass (Ω (E.symm x)) d) = ∑ x, intervalMass (Ω x) d :=
      E.symm.toEquiv.sum_comp (fun x => intervalMass (Ω x) d)
    unfold prefixMass A
    rw [hsum, Fintype.card_congr E.toEquiv]
  have hres : (E ν).1 = (ν.val : ZMod n) := by
    change (ZMod.cast ν : ZMod n × ZMod p).1 = _
    rw [Prod.fst_zmod_cast, ZMod.cast_eq_val]
  exact ⟨hres ▸ occupancyLayers_admissible hp hA,
    (occupancyLayers_mass hA.closed d).trans hm⟩

theorem prime_fibre_layers {n p : ℕ} [NeZero n] [NeZero (n * p)]
    (hp : p.Prime) (hcop : n.Coprime p) {ν : ZMod (n * p)}
    {Ω : ZMod (n * p) → Set ℝ} (hΩ : TargetAdmissible Ω ν) (d : ℝ) :
    ∃ D, Layered (p - 1) (ν.val : ZMod n) D ∧ layerMass (p - 1) D d = prefixMass Ω d := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨primeFibreLayers hcop Ω, primeFibreLayers_spec hp hcop hΩ d⟩

theorem unit_prime_once_ge_seven_of_cofactor_upper {n p : ℕ} [NeZero n] [NeZero (n * p)]
    (hcore : CoreJia)
    (hupper : ∀ (ζ : ZMod n) (A : ZMod n → Set ℝ), TargetAdmissible A ζ →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → prefixMass A s ≤ cyclicCandidate n ζ.val s)
    (hp : p.Prime)
    (hp7 : 7 ≤ p) (hcop : n.Coprime p) {ν : ZMod (n * p)}
    {Ω : ZMod (n * p) → Set ℝ} (hΩ : TargetAdmissible Ω ν) (hunit : ¬p ∣ ν.val)
    {d : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2) :
    prefixMass Ω d ≤ cyclicCandidate (n * p) ν.val d := by
  obtain ⟨D, hD, hm⟩ := prime_fibre_layers hp hcop hΩ d
  rw [← hm]
  exact (hcore n p hp hp7 hcop (ν.val : ZMod n) D hD d hd hdhalf).trans
    (max_le (prime_price_le_candidate hd.le hp (dvd_mul_left p n) hunit)
      (ordinarySup_le_candidate_of_divisor_upper hupper (dvd_mul_right n p) ν.val hd hdhalf))

/-- Use the original CoreJia premise on the actual eligible prime
fibre, with the cofactor upper bound supplied by the modulus induction. -/
theorem unit_prime_once_ge_seven {n p : ℕ} [NeZero n] [NeZero (n * p)]
    (hcore : CoreJia) (ih : SmallerUpper (n * p)) (hp : p.Prime)
    (hp7 : 7 ≤ p) (hcop : n.Coprime p) {ν : ZMod (n * p)}
    {Ω : ZMod (n * p) → Set ℝ} (hΩ : TargetAdmissible Ω ν) (hunit : ¬p ∣ ν.val)
    {d : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2) :
    prefixMass Ω d ≤ cyclicCandidate (n * p) ν.val d :=
  unit_prime_once_ge_seven_of_cofactor_upper hcore
    (ih n (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (NeZero.pos n)))
    hp hp7 hcop hΩ hunit hd hdhalf

end Erdos361.Final

#print axioms Erdos361.Final.prime_fibre_layers
#print axioms Erdos361.Final.unit_prime_once_ge_seven
