module
public import Erdos361.Model.Final.Statement
public import Erdos361.W0.SingleBand
public import Erdos361.W0.Completion
public import Erdos361.W0.QuotientModel
public import Erdos361.W0.FiniteKneser

@[expose] public section


noncomputable section
open Set
open scoped BigOperators
namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations

/-- Ordinary physical model with an arbitrary target label. -/
structure TargetAdmissible {Q : Type*} [AddCommGroup Q]
    (Ω : Q → Set ℝ) (ν : Q) : Prop where
  nonnegative : ∀ g t, t ∈ Ω g → 0 ≤ t
  closed : ∀ g, IsClosed (Ω g)
  origin : (0 : ℝ) ∈ Ω 0
  additive : ∀ g h s t, s ∈ Ω g → t ∈ Ω h → s + t ∈ Ω (g + h)
  avoids : (1 : ℝ) ∉ Ω ν

theorem TargetAdmissible.toW0 {Q : Type*} [AddCommGroup Q]
    {Ω : Q → Set ℝ} (h : TargetAdmissible Ω 0) : Admissible Ω :=
  ⟨h.nonnegative, h.closed, h.origin, h.additive, h.avoids⟩

/-- Insert 0 so that every supremum has an explicit nonempty domain. -/
def ordinaryValues {Q : Type*} [Fintype Q] [AddCommGroup Q] (ν : Q) (d : ℝ) : Set ℝ :=
  {0} ∪ {x | ∃ Ω : Q → Set ℝ, TargetAdmissible Ω ν ∧ x = prefixMass Ω d}

def ordinarySup {Q : Type*} [Fintype Q] [AddCommGroup Q] (ν : Q) (d : ℝ) : ℝ :=
  sSup (ordinaryValues ν d)

theorem ordinaryValues_bdd {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (ν : Q) {d : ℝ} (hd : 0 ≤ d) : BddAbove (ordinaryValues ν d) := by
  refine ⟨d, ?_⟩
  rintro x (rfl | ⟨Ω, _, rfl⟩)
  · exact hd
  · exact prefixMass_le Ω hd


/-- Only divisors of the actual cyclic label modulus occur in this envelope. -/
def cyclicValues (q r : ℕ) (d : ℝ) : Set ℝ :=
  {0} ∪ {x | ∃ k : ℕ, 0 < k ∧ k ∣ q ∧ ¬k ∣ r ∧ x = d / k} ∪
    {x | ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬p ∣ r ∧ x = stair p d}

def cyclicCandidate (q r : ℕ) (d : ℝ) : ℝ :=
  max (envelope d) (sSup (cyclicValues q r d))

theorem cyclicValues_bdd (q r : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    BddAbove (cyclicValues q r d) := by
  refine ⟨d, ?_⟩
  rintro x ((rfl | ⟨k, hk, _, _, rfl⟩) | ⟨p, hp, _, _, rfl⟩)
  · exact hd
  · exact div_le_self hd (by exact_mod_cast hk)
  · exact stair_le hp.pos hd

theorem cyclicCandidate_zero (q : ℕ) {d : ℝ} :
    cyclicCandidate q 0 d = envelope d := by
  have hv : cyclicValues q 0 d = {0} := by
    ext x
    simp [cyclicValues]
  simp [cyclicCandidate, hv, max_eq_left (envelope_nonneg d)]

/-- Finite-label envelope is dominated by the integer candidate; no limit bridge assumed. -/
theorem cyclicCandidate_mod_le {n q : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) :
    cyclicCandidate q (n % q) d ≤ mPrime n d := by
  apply max_le (envelope_le_mPrime n d)
  refine csSup_le (s := cyclicValues q (n % q) d) ⟨0, Or.inl (Or.inl rfl)⟩ ?_
  rintro x ((rfl | ⟨k, hk, hkq, hkn, rfl⟩) | ⟨p, hp, hpq, hpn, rfl⟩)
  · exact mPrime_nonneg n d
  · exact nondivisor_le_mPrime hn hk (fun h => hkn ((Nat.dvd_mod_iff hkq).mpr h)) hd
  · exact stair_le_mPrime hd hp (fun h => hpn ((Nat.dvd_mod_iff hpq).mpr h))

/-- All layer fibers are physical closed sets, with the capped addition rule. -/
structure Layered {Q : Type*} [AddCommGroup Q]
    (m : ℕ) (η : Q) (D : ℕ → Q → Set ℝ) : Prop where
  nonnegative : ∀ i, i ≤ m → ∀ q t, t ∈ D i q → 0 ≤ t
  closed : ∀ i, i ≤ m → ∀ q, IsClosed (D i q)
  nested : ∀ i j, i ≤ j → j ≤ m → ∀ q, D j q ⊆ D i q
  origin : (0 : ℝ) ∈ D 0 0
  additive : ∀ i j, i ≤ m → j ≤ m → ∀ q r s t,
    s ∈ D i q → t ∈ D j r → s + t ∈ D (min (i + j) m) (q + r)
  avoids : (1 : ℝ) ∉ D m η

def layerMass {Q : Type*} [Fintype Q] (m : ℕ) (D : ℕ → Q → Set ℝ) (d : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (m + 1), prefixMass (D i) d) / (m + 1 : ℕ)

/-- Full physical core-甲 obligation, including small d, not merely the current focus d≥1/3. -/
def CoreJia : Prop :=
  ∀ (q ℓ : ℕ) [NeZero q], ℓ.Prime → 7 ≤ ℓ → Nat.Coprime q ℓ →
    ∀ (η : ZMod q) (D : ℕ → ZMod q → Set ℝ), Layered (ℓ - 1) η D →
      ∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
        layerMass (ℓ - 1) D d ≤ max (stair ℓ d) (ordinarySup η d)



/-- Global ordinary bound on every finite cyclic label group. -/
def CyclicUpper : Prop :=
  ∀ (q : ℕ) [NeZero q] (ν : ZMod q) (Ω : ZMod q → Set ℝ), TargetAdmissible Ω ν →
    ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → prefixMass Ω d ≤ cyclicCandidate q ν.val d







end Erdos361.Final
