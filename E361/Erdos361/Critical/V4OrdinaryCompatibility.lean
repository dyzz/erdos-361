module

public import Erdos361.Layered.Interface.ScalarCandidates
public import Erdos361.Layered.Interface.Mass
public import Erdos361.Model.Final.Models
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section





/-!
Actual ordinary outputs on the original finite group.  No cyclic upper-bound
theorem or CoreJia hypothesis is used.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace CoreJia.Ordinary
open Erdos361.W0Contract Erdos361.Final

theorem intervalMass_le {A : Set ℝ} {d : ℝ} (hd : 0 ≤ d) : intervalMass A d ≤ d := by
  calc
    _ ≤ (volume (Icc 0 d)).toReal :=
      ENNReal.toReal_mono (by simp) (measure_mono inter_subset_right)
    _ = d := by simp [Real.volume_Icc, ENNReal.toReal_ofReal hd]

theorem prefixMass_le {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (Ω : Q → Set ℝ) {d : ℝ} (hd : 0 ≤ d) : prefixMass Ω d ≤ d := by
  have hc : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  unfold prefixMass
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ ∑ _g : Q, d := Finset.sum_le_sum fun _ _ => intervalMass_le hd
    _ = d * Fintype.card Q := by simp [mul_comm]

theorem ordinaryValues_bdd {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (η : Q) {d : ℝ} (hd : 0 ≤ d) : BddAbove (ordinaryValues η d) := by
  refine ⟨d, ?_⟩
  rintro x (rfl | ⟨Ω, _, rfl⟩)
  · exact hd
  · exact prefixMass_le Ω hd

theorem ordinarySup_nonneg {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (η : Q) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ ordinarySup η d :=
  le_csSup (ordinaryValues_bdd η hd) (Or.inl rfl)

theorem normalized_sum_comp_surjective
    {Q P : Type*} [Fintype Q] [AddCommGroup Q] [Fintype P] [AddCommGroup P]
    (φ : Q →+ P) (hφ : Function.Surjective φ) (f : P → ℝ) :
    (∑ x : Q, f (φ x)) / (Fintype.card Q : ℝ) =
      (∑ y : P, f y) / (Fintype.card P : ℝ) := by
  classical
  have hshift (y : P) : (∑ x : Q, f (φ x + y)) = ∑ x : Q, f (φ x) := by
    obtain ⟨z, rfl⟩ := hφ y
    simpa only [map_add, Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight z) (fun x : Q => f (φ x))
  have hinner (x : Q) : (∑ y : P, f (φ x + y)) = ∑ y : P, f y := by
    simpa only [Equiv.coe_addLeft] using Equiv.sum_comp (Equiv.addLeft (φ x)) f
  have hcount : (Fintype.card P : ℝ) * (∑ x : Q, f (φ x)) =
      (Fintype.card Q : ℝ) * (∑ y : P, f y) := by
    calc
      _ = ∑ y : P, ∑ x : Q, f (φ x + y) := by simp only [hshift, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      _ = ∑ x : Q, ∑ y : P, f (φ x + y) := Finset.sum_comm
      _ = _ := by simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hQ : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hP : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff hQ hP).2
  simpa only [mul_comm] using hcount

theorem admissible_comap {Q P : Type*} [AddCommGroup Q] [AddCommGroup P]
    (φ : Q →+ P) {η : Q} {Ω : P → Set ℝ} (hΩ : TargetAdmissible Ω (φ η)) :
    TargetAdmissible (fun g => Ω (φ g)) η where
  nonnegative := fun g t ht => hΩ.nonnegative (φ g) t ht
  closed := fun g => hΩ.closed (φ g)
  origin := by simpa only [map_zero] using hΩ.origin
  additive := by
    intro g h s t hs ht
    simpa only [map_add] using hΩ.additive (φ g) (φ h) s t hs ht
  avoids := hΩ.avoids

theorem prefixMass_comap {Q P : Type*} [Fintype Q] [AddCommGroup Q]
    [Fintype P] [AddCommGroup P] (φ : Q →+ P) (hφ : Function.Surjective φ)
    (Ω : P → Set ℝ) (d : ℝ) :
    prefixMass (fun g => Ω (φ g)) d = prefixMass Ω d :=
  normalized_sum_comp_surjective φ hφ (fun g => intervalMass (Ω g) d)

theorem ordinarySup_le_comap {Q P : Type*} [Fintype Q] [AddCommGroup Q]
    [Fintype P] [AddCommGroup P] (φ : Q →+ P) (hφ : Function.Surjective φ)
    (η : Q) {d : ℝ} (hd : 0 ≤ d) : ordinarySup (φ η) d ≤ ordinarySup η d := by
  apply csSup_le (s := ordinaryValues (φ η) d) ⟨0, Or.inl rfl⟩
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · exact ordinarySup_nonneg η hd
  · rw [← prefixMass_comap φ hφ Ω d]
    exact mass_le_ordinarySup (admissible_comap φ hΩ) hd

def zeroRay {Q : Type*} [Zero Q] (g : Q) : Set ℝ := by
  classical
  exact if g = 0 then Ici 0 else ∅

theorem zeroRay_admissible {Q : Type*} [AddCommGroup Q]
    {η : Q} (hη : η ≠ 0) : TargetAdmissible (zeroRay (Q := Q)) η where
  nonnegative := by
    intro g t ht
    by_cases hg : g = 0 <;> simp [zeroRay, hg] at ht ⊢
    exact ht
  closed := by intro g; by_cases hg : g = 0 <;> simp [zeroRay, hg, isClosed_Ici]
  origin := by simp [zeroRay]
  additive := by
    intro g h s t hs ht
    by_cases hg : g = 0
    · subst g
      by_cases hh : h = 0
      · subst h
        simp only [zeroRay, ite_true, mem_Ici] at hs ht ⊢
        simpa using add_nonneg hs ht
      · simp [zeroRay, hh] at ht
    · simp [zeroRay, hg] at hs
  avoids := by simp [zeroRay, hη]

theorem zeroRay_mass {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {d : ℝ} (hd : 0 ≤ d) : prefixMass (zeroRay (Q := Q)) d = d / (Fintype.card Q : ℝ) := by
  classical
  have hm (g : Q) : intervalMass (zeroRay g) d = if g = 0 then d else 0 := by
    by_cases hg : g = 0
    · simp only [zeroRay, hg, ite_true, intervalMass]
      rw [inter_eq_right.mpr (show Icc (0:ℝ) d ⊆ Ici 0 from fun _ h => h.1)]
      simp [Real.volume_Icc, ENNReal.toReal_ofReal hd]
    · simp [zeroRay, hg, intervalMass]
  simp only [prefixMass, hm]
  simp

theorem quotient_nonzero {n k : ℕ} [NeZero n] [NeZero k]
    (hkn : k ∣ n) (η : ZMod n) (hη : ¬ k ∣ η.val) :
    ZMod.castHom hkn (ZMod k) η ≠ 0 := by
  intro h
  apply hη
  apply (ZMod.natCast_eq_zero_iff η.val k).mp
  change (ZMod.cast η : ZMod k) = 0 at h
  simpa only [ZMod.cast_eq_val] using h

/-- Every eligible divisor is paid by the full inverse image of a zero-label ray
on the actual quotient.  All original labels and the original target are kept. -/
theorem eligible_divisor_le_ordinarySup {n k : ℕ} [NeZero n]
    (hk : 0 < k) (hkn : k ∣ n) (η : ZMod n) (hη : ¬ k ∣ η.val)
    {d : ℝ} (hd : 0 ≤ d) : d / (k : ℝ) ≤ ordinarySup η d := by
  have : NeZero k := ⟨hk.ne'⟩
  let φ : ZMod n →+ ZMod k := (ZMod.castHom hkn (ZMod k)).toAddMonoidHom
  have hφ : Function.Surjective φ := ZMod.castHom_surjective hkn
  have hzero : φ η ≠ 0 := quotient_nonzero hkn η hη
  have hout := mass_le_ordinarySup (zeroRay_admissible hzero) hd
  rw [zeroRay_mass hd, ZMod.card] at hout
  exact hout.trans (ordinarySup_le_comap φ hφ η hd)

def rays {Q : Type*} (price : Q → ℝ) (g : Q) : Set ℝ := Ici (price g)

theorem rays_admissible {Q : Type*} [AddCommGroup Q] (price : Q → ℝ)
    (hnonneg : ∀ g, 0 ≤ price g) (hzero : price 0 = 0)
    (hadd : ∀ g h, price (g + h) ≤ price g + price h)
    {η : Q} (htarget : 1 < price η) : TargetAdmissible (rays price) η where
  nonnegative := fun g _ ht => (hnonneg g).trans ht
  closed := fun _ => isClosed_Ici
  origin := by simp [rays, hzero]
  additive := fun g h s t hs ht => (hadd g h).trans (add_le_add hs ht)
  avoids := not_le_of_gt htarget

theorem ray_intervalMass {b d : ℝ} (hb : 0 ≤ b) :
    intervalMass (Ici b) d = max 0 (d - b) := by
  have heq : Ici b ∩ Icc 0 d = Icc b d := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hb.trans h.1, h.2⟩⟩
  simp only [intervalMass, heq, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]

def stairPrice (p : ℕ) (lam : ℝ) (g : ZMod p) : ℝ :=
  lam * (g.val : ℝ) / (p - 1 : ℕ)

theorem stairPrice_nonneg {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (g : ZMod p) :
    0 ≤ stairPrice p lam g := by unfold stairPrice; positivity

theorem stairPrice_subadditive {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (g h : ZMod p) :
    stairPrice p lam (g + h) ≤ stairPrice p lam g + stairPrice p lam h := by
  unfold stairPrice
  rw [← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ZMod.val_add_le g h) hlam) (by positivity)

theorem stairPrice_target {p : ℕ} (hp : 2 ≤ p) (lam : ℝ) :
    stairPrice p lam (-1) = lam := by
  have hval : (-1 : ZMod p).val = p - 1 := by
    cases p with
    | zero => omega
    | succ p => simp
  have hden : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by omega)
  simp [stairPrice, hval, hden]

theorem stairRays_admissible {p : ℕ} (hp : 2 ≤ p) {lam : ℝ} (hlam : 1 < lam) :
    TargetAdmissible (rays (stairPrice p lam)) (-1 : ZMod p) := by
  have hlam0 : 0 ≤ lam := by linarith
  exact rays_admissible (stairPrice p lam) (stairPrice_nonneg (p := p) hlam0)
    (by simp only [stairPrice, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div])
    (stairPrice_subadditive (p := p) hlam0)
    (by simpa only [stairPrice_target hp lam] using hlam)

theorem sum_zmod_val {p : ℕ} [NeZero p] (f : ℕ → ℝ) :
    (∑ g : ZMod p, f g.val) = ∑ j ∈ Finset.range p, f j := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p => exact Fin.sum_univ_eq_sum_range f (n := p + 1)

def stairAt (p : ℕ) (lam d : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (p - 1), max 0 (d - lam * (j : ℝ) / (p - 1 : ℕ))) / p

theorem stairRays_mass {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    {lam d : ℝ} (hlam : 1 < lam) (hd : d ≤ 1) :
    prefixMass (rays (stairPrice p lam)) d = stairAt p lam d := by
  have hmass (g : ZMod p) : intervalMass (rays (stairPrice p lam) g) d =
      max 0 (d - lam * (g.val : ℝ) / (p - 1 : ℕ)) :=
    ray_intervalMass (stairPrice_nonneg (by linarith) g)
  unfold prefixMass
  simp only [hmass, ZMod.card]
  rw [sum_zmod_val (p := p) (fun j => max 0 (d - lam * (j : ℝ) / (p - 1 : ℕ)))]
  let f : ℕ → ℝ := fun j => max 0 (d - lam * (j : ℝ) / (p - 1 : ℕ))
  have hp' : p - 1 + 1 = p := by omega
  have hden : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by omega)
  have hlast : f (p - 1) = 0 := by
    dsimp [f]
    simp only [mul_div_cancel_right₀ _ hden]
    exact max_eq_left (by linarith)
  have hs : (∑ j ∈ Finset.range p, f j) = ∑ j ∈ Finset.range (p - 1), f j := by
    conv_lhs => rw [← hp']
    rw [Finset.sum_range_succ, hlast, add_zero]
  change (∑ j ∈ Finset.range p, f j) / (p : ℝ) =
    (∑ j ∈ Finset.range (p - 1), f j) / (p : ℝ)
  rw [hs]

theorem stairAt_continuous (p : ℕ) (d : ℝ) : Continuous (fun lam => stairAt p lam d) := by
  unfold stairAt
  fun_prop

/-- The limiting staircase need not itself be a legal ray object: every
approximating ray uses lam>1, and only its finite normalized score is passed to
the supremum in the limit. -/
theorem stair_le_ordinarySup_neg_one {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) : stair p d ≤ ordinarySup (-1 : ZMod p) d := by
  have hbound : ∀ lam ∈ Ioi (1 : ℝ), stairAt p lam d ≤ ordinarySup (-1 : ZMod p) d := by
    intro lam hlam
    rw [← stairRays_mass hp hlam hd1]
    exact mass_le_ordinarySup (stairRays_admissible hp hlam) hd
  have hmem : (1 : ℝ) ∈ closure (Ioi (1 : ℝ)) := by
    simpa only [closure_Ioi, mem_Ici] using (le_rfl : (1 : ℝ) ≤ 1)
  have hlim : stairAt p 1 d ≤ ordinarySup (-1 : ZMod p) d :=
    ContinuousWithinAt.closure_le (f := fun lam : ℝ => stairAt p lam d)
      (g := fun _ : ℝ => ordinarySup (-1 : ZMod p) d) hmem
      (stairAt_continuous p d).continuousWithinAt continuousWithinAt_const hbound
  simpa only [stairAt, one_mul, stair] using hlim

theorem exists_quotient_target_neg_one {n p : ℕ} [NeZero n]
    (hp : p.Prime) (hpn : p ∣ n) (η : ZMod n) (hη : ¬ p ∣ η.val) :
    ∃ φ : ZMod n →+ ZMod p, Function.Surjective φ ∧ φ η = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let π : ZMod n →+ ZMod p := (ZMod.castHom hpn (ZMod p)).toAddMonoidHom
  have hπ : Function.Surjective π := ZMod.castHom_surjective hpn
  have hη0 : π η ≠ 0 := quotient_nonzero hpn η hη
  let c : ZMod p := -(π η)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hη0)
  let φ : ZMod n →+ ZMod p := {
    toFun := fun g => c * π g
    map_zero' := by simp
    map_add' := by intro g h; simp only [map_add, mul_add]
  }
  refine ⟨φ, ?_, ?_⟩
  · intro z
    obtain ⟨g, hg⟩ := hπ (c⁻¹ * z)
    refine ⟨g, ?_⟩
    change c * π g = z
    rw [hg, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · change -(π η)⁻¹ * π η = -1
    rw [neg_mul, inv_mul_cancel₀ hη0]

/-- Every active prime staircase is paid by actual lam>1 ray models pulled back
to the same original cyclic group and the same original target. -/
theorem active_prime_stair_le_ordinarySup {n p : ℕ} [NeZero n]
    (hp : p.Prime) (hpn : p ∣ n) (η : ZMod n) (hη : ¬ p ∣ η.val)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) : stair p d ≤ ordinarySup η d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨φ, hφ, htarget⟩ := exists_quotient_target_neg_one hp hpn η hη
  have h := ordinarySup_le_comap φ hφ η hd
  rw [htarget] at h
  exact (stair_le_ordinarySup_neg_one hp.two_le hd hd1).trans h



end CoreJia.Ordinary
