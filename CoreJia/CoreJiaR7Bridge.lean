module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Monotone
public import CoreJia.Contract

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought

/-!
Round 7 bridge: source algebra, the exact grade lift of the original contract,
and the reduction of the original payment on W* to a capacity classification.
All definitions from the verified project are reused unchanged.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract

namespace CoreJiaR7

section Source
variable {Q : Type*} [AddCommGroup Q]

/-- A relative source: closed, nonnegative, additive, with origin; it may contain the target. -/
structure RelSource (M : Q → Set ℝ) : Prop where
  nonneg : ∀ g t, t ∈ M g → 0 ≤ t
  closed : ∀ g, IsClosed (M g)
  origin : (0 : ℝ) ∈ M 0
  additive : ∀ g h s t, s ∈ M g → t ∈ M h → s + t ∈ M (g + h)

/-- The safe ideal `J = M \ ((1,η) - M)`, fiberwise. -/
def safe (M : Q → Set ℝ) (η g : Q) : Set ℝ := {t | t ∈ M g ∧ 1 - t ∉ M (η - g)}

theorem safe_subset (M : Q → Set ℝ) (η g : Q) : safe M η g ⊆ M g := fun _ h => h.1

/-- `J + M ⊆ J`. -/
theorem safe_add {M : Q → Set ℝ} (hM : RelSource M) {η g h : Q} {s t : ℝ}
    (hs : s ∈ safe M η g) (ht : t ∈ M h) : s + t ∈ safe M η (g + h) := by
  refine ⟨hM.additive _ _ _ _ hs.1 ht, fun hc => hs.2 ?_⟩
  have := hM.additive _ _ _ _ ht hc
  have e1 : t + (1 - (s + t)) = 1 - s := by ring
  have e2 : h + (η - (g + h)) = η - g := by abel
  rwa [e1, e2] at this

/-- The target is never safe. -/
theorem target_not_safe {M : Q → Set ℝ} (hM : RelSource M) (η : Q) : (1 : ℝ) ∉ safe M η η := by
  intro h
  apply h.2
  simpa using hM.origin

/-- Repeating a safe point stays safe. -/
theorem safe_nsmul {M : Q → Set ℝ} (hM : RelSource M) {η g : Q} {t : ℝ}
    (ht : t ∈ safe M η g) (n : ℕ) :
    ((n : ℝ) + 1) * t ∈ safe M η ((n + 1) • g) := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    have := safe_add hM ih ht.1
    have e1 : ((n : ℝ) + 1) * t + t = (((n + 1 : ℕ) : ℝ) + 1) * t := by push_cast; ring
    have e2 : (n + 1) • g + g = (n + 1 + 1) • g := (succ_nsmul g (n + 1)).symm
    rwa [e1, e2] at this

/-- SHORT: a safe point and an `M` point summing to time `1/p` whose label is a `p`-th root
of the target cannot coexist. -/
theorem short {M : Q → Set ℝ} (hM : RelSource M) {η g g' : Q} {s t : ℝ} {p : ℕ} (hp : 0 < p)
    (ht : t ∈ safe M η g) (hs : s ∈ M g')
    (htime : (p : ℝ) * (t + s) = 1) (hlabel : p • (g + g') = η) : False := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have := safe_nsmul hM (safe_add hM ht hs) n
  have e : ((n : ℝ) + 1) * (t + s) = 1 := by simpa using htime
  rw [e, hlabel] at this
  exact target_not_safe hM η this

/-- An ordinary source has `J = M`. -/
theorem safe_eq_of_avoid {M : Q → Set ℝ} {η : Q} (hA : TargetAdmissible M η) (g : Q) :
    safe M η g = M g := by
  ext t
  refine ⟨fun h => h.1, fun ht => ⟨ht, fun hc => hA.avoids ?_⟩⟩
  have := hA.additive _ _ _ _ ht hc
  have e1 : t + (1 - t) = 1 := by ring
  have e2 : g + (η - g) = η := by abel
  rwa [e1, e2] at this

end Source

section GradeLift
variable {Q : Type*} [AddCommGroup Q]

/-- The grade lift of a layer family to `Q × C_{n+1}`. -/
def gradeLift (n : ℕ) (D : ℕ → Q → Set ℝ) : Q × ZMod (n + 1) → Set ℝ :=
  fun x => D x.2.val x.1

theorem val_le (n : ℕ) (i : ZMod (n + 1)) : i.val ≤ n := Nat.lt_succ_iff.mp (ZMod.val_lt i)

theorem gradeLift_admissible {n : ℕ} {η : Q} {D : ℕ → Q → Set ℝ} (hD : Layered n η D) :
    TargetAdmissible (gradeLift n D) (η, -1) where
  nonnegative := fun x t ht => hD.nonnegative _ (val_le n x.2) _ _ ht
  closed := fun x => hD.closed _ (val_le n x.2) _
  origin := by simpa [gradeLift] using hD.origin
  additive := by
    rintro ⟨g, i⟩ ⟨h, j⟩ s t hs ht
    have key := hD.additive _ _ (val_le n i) (val_le n j) _ _ _ _ hs ht
    simp only [gradeLift, Prod.mk_add_mk] at *
    rw [ZMod.val_add]
    by_cases hc : i.val + j.val ≤ n
    · rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hc)]
      rwa [min_eq_left hc] at key
    · have hc' : n ≤ i.val + j.val := by omega
      rw [min_eq_right hc'] at key
      have hlt : (i.val + j.val) % (n + 1) ≤ n := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
      exact hD.nested _ _ hlt le_rfl _ key
  avoids := by
    have := hD.avoids
    simpa [gradeLift, ZMod.val_neg_one] using this

theorem prefixMass_gradeLift [Fintype Q] (n : ℕ) (D : ℕ → Q → Set ℝ) (d : ℝ) :
    Erdos361.W0Contract.prefixMass (gradeLift n D) d = layerMass n D d := by
  unfold layerMass gradeLift
  simp only [Erdos361.W0Contract.prefixMass]
  rw [Fintype.sum_prod_type_right]
  have hsum : ∀ f : ℕ → ℝ, ∑ i : ZMod (n + 1), f i.val = ∑ i ∈ Finset.range (n + 1), f i := by
    intro f
    exact Fin.sum_univ_eq_sum_range f (n + 1)
  rw [hsum (fun i => ∑ g : Q, Erdos361.W0Contract.intervalMass (D i g) d)]
  have hq : (Fintype.card Q : ℝ) ≠ 0 := by
    have : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hl : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Fintype.card_prod, ZMod.card, ← Finset.sum_div]
  push_cast
  field_simp

/-- `Φ ≤ U_{Q × C_ℓ, (η,-1)}`: the exact grade-lift inequality. -/
theorem layerMass_le_ordinarySup [Fintype Q] {n : ℕ} {η : Q} {D : ℕ → Q → Set ℝ}
    (hD : Layered n η D) {d : ℝ} (hd : 0 ≤ d) :
    layerMass n D d ≤ ordinarySup ((η, -1) : Q × ZMod (n + 1)) d := by
  rw [← prefixMass_gradeLift]
  exact le_csSup (ordinaryValues_bdd _ hd) (Or.inr ⟨_, gradeLift_admissible hD, rfl⟩)

end GradeLift

section Classification

/-- `W* = [2/5, 167/400]`. -/
def WStar (d : ℝ) : Prop := 2 / 5 ≤ d ∧ d ≤ 167 / 400

def P5 (d : ℝ) : ℝ := (2 * d - 1 / 4) / 5
def P7 (d : ℝ) : ℝ := (3 * d - 1 / 2) / 7

/-- `ν ∈ pG`. -/
def InMul {G : Type*} [AddCommGroup G] (p : ℕ) (ν : G) : Prop := ∃ g : G, p • g = ν





theorem one_tenth_le_P7 {d : ℝ} (hd : WStar d) : 1 / 10 ≤ P7 d := by
  obtain ⟨h1, _⟩ := hd
  unfold P7
  linarith

variable {Q : Type*} [AddCommGroup Q]

theorem inMul_prod_iff {ℓ c : ℕ} [Fact ℓ.Prime] (hc : ¬ ℓ ∣ c) (η : Q) (k : ZMod ℓ) :
    InMul c ((η, k) : Q × ZMod ℓ) ↔ InMul c η := by
  constructor
  · rintro ⟨⟨g, _⟩, h⟩
    exact ⟨g, by simpa using congrArg Prod.fst h⟩
  · rintro ⟨g, h⟩
    have hc0 : (c : ZMod ℓ) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    refine ⟨(g, (c : ZMod ℓ)⁻¹ * k), ?_⟩
    ext
    · simpa using h
    · simp only [Prod.smul_snd, nsmul_eq_mul]
      field_simp





end Classification

section KernelChain

/-- The relative capacity `R⁺`, with the real safe ideal and `j > 0`. -/
def relValues {Q : Type*} [Fintype Q] [AddCommGroup Q] (ν : Q) (d : ℝ) : Set ℝ :=
  {0} ∪ {x | ∃ M : Q → Set ℝ, RelSource M ∧
    0 < Erdos361.W0Contract.prefixMass (safe M ν) d ∧
    x = (Erdos361.W0Contract.prefixMass M d + Erdos361.W0Contract.prefixMass (safe M ν) d) / 2}

def relSup {Q : Type*} [Fintype Q] [AddCommGroup Q] (ν : Q) (d : ℝ) : ℝ := sSup (relValues ν d)

theorem relValues_bdd {Q : Type*} [Fintype Q] [AddCommGroup Q] (ν : Q) {d : ℝ} (hd : 0 ≤ d) :
    BddAbove (relValues ν d) := by
  refine ⟨d, ?_⟩
  rintro x (rfl | ⟨M, _, _, rfl⟩)
  · exact hd
  · have h1 := Erdos361.W0Foundations.prefixMass_le M hd
    have h2 := Erdos361.W0Foundations.prefixMass_le (safe M ν) hd
    linarith

/-- `U ≤ R⁺`. -/
theorem ordinarySup_le_relSup {Q : Type*} [Fintype Q] [AddCommGroup Q] (ν : Q) {d : ℝ}
    (hd : 0 ≤ d) : ordinarySup ν d ≤ relSup ν d := by
  have h0 : (0 : ℝ) ≤ relSup ν d := le_csSup (relValues_bdd ν hd) (Or.inl rfl)
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨Ω, hΩ, rfl⟩)
  · exact h0
  · have hsafe : safe Ω ν = Ω := funext (safe_eq_of_avoid hΩ)
    by_cases hp : 0 < Erdos361.W0Contract.prefixMass Ω d
    · refine le_csSup (relValues_bdd ν hd) (Or.inr ⟨Ω, ⟨hΩ.nonnegative, hΩ.closed, hΩ.origin,
        hΩ.additive⟩, by rwa [hsafe], ?_⟩)
      rw [hsafe]; ring
    · exact (not_lt.mp hp).trans h0

theorem prefixMass_comp {G H : Type*} [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]
    (π : G →+ H) (hs : Function.Surjective π) (Ω : H → Set ℝ) (d : ℝ) :
    Erdos361.W0Contract.prefixMass (fun g => Ω (π g)) d =
      Erdos361.W0Contract.prefixMass Ω d := by
  classical
  unfold Erdos361.W0Contract.prefixMass
  set f : H → ℝ := fun h => Erdos361.W0Contract.intervalMass (Ω h) d with hf
  set c := (Finset.univ.filter (fun g : G => π g = 0)).card with hc
  have hfib : ∀ h : H, (Finset.univ.filter (fun g : G => π g = h)).card = c := by
    intro h
    obtain ⟨x, rfl⟩ := hs h
    exact AddMonoidHom.card_fiber_eq_of_mem_range π ⟨x, rfl⟩ ⟨0, map_zero π⟩
  have himg : (Finset.univ : Finset G).image π = Finset.univ :=
    Finset.image_univ_of_surjective hs
  have h1 : ∑ g : G, f (π g) = (c : ℝ) * ∑ h : H, f h := by
    rw [Finset.sum_comp f π, himg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hfib h, nsmul_eq_mul]
  have h2 : Fintype.card G = c * Fintype.card H := by
    have := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simp only [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ] at this
    rw [this, mul_comm]
  have hG : (Fintype.card G : ℝ) ≠ 0 := by
    have : Nonempty G := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hc0 : (c : ℝ) ≠ 0 := by
    intro h0
    apply hG
    rw [h2]
    push_cast
    rw [h0, zero_mul]
  have hH : (Fintype.card H : ℝ) ≠ 0 := by
    have : Nonempty H := ⟨0⟩
    exact_mod_cast Fintype.card_ne_zero
  change (∑ g : G, f (π g)) / _ = _
  rw [h1, h2]
  push_cast
  field_simp



theorem inMul_map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (π : G →+ H) {c : ℕ} {ν : G}
    (h : InMul c ν) : InMul c (π ν) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨π g, by simp⟩

/-- Named source-level obligations of the round 7 argument, exactly as the handoff lists them. -/
structure R7Obligations : Prop where
  /-- New kernel theorem for `p = 5, 7` (the only new source-level content of round 7). -/
  stable : ∀ (p : ℕ), (p = 5 ∨ p = 7) → ∀ (G H : Type) [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (π : G →+ H), Function.Surjective π → Nat.card π.ker = p →
    Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ), WStar d → InMul p ν →
    relSup ν d = relSup (π ν) d
  /-- Round 4 Theorem A: prime kernels of order at least 11, any target. -/
  large : ∀ (p : ℕ), p.Prime → 11 ≤ p → ∀ (G H : Type) [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (π : G →+ H), Function.Surjective π → Nat.card π.ker = p →
    Nat.Coprime (Fintype.card G) 6 → ∀ (ν : G) (d : ℝ), WStar d → relSup ν d = relSup (π ν) d
  /-- Full-target B5 and the real C₅ staircase. -/
  active5 : ∀ (G : Type) [AddCommGroup G] [Fintype G], Nat.Coprime (Fintype.card G) 6 →
    ∀ (ν : G) (d : ℝ), WStar d → ¬ InMul 5 ν → relSup ν d = P5 d ∧ ordinarySup ν d = P5 d
  /-- LIFT-7 on 7-groups and the real C₇ staircase. -/
  active7 : ∀ (G : Type) [AddCommGroup G] [Fintype G] (b : ℕ), Fintype.card G = 7 ^ b →
    ∀ (ν : G) (d : ℝ), WStar d → ¬ InMul 7 ν → relSup ν d = P7 d ∧ ordinarySup ν d = P7 d
  /-- Scalar M1S on the trivial group, and `E = 1/10` on `W*`. -/
  trivial : ∀ (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = 1 →
    ∀ (ν : G) (d : ℝ), WStar d → relSup ν d = 1 / 10 ∧ ordinarySup ν d = 1 / 10





end KernelChain

end CoreJiaR7

