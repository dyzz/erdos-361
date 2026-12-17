module
public import Erdos361.W0.Foundations
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section


/-! Original finite-set problem and the M' asymptotic target.
No research hypothesis is an axiom. The finite definitions match the upstream
FormalConjectures/ErdosProblems/361.lean definitions (namespaced separately).
M' is a specified candidate, not the upstream unresolved `answer` placeholder. -/
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations

def AvoidsSubsetSum (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ B ∈ A.powerset, n ≠ ∑ a ∈ B, a

instance (n : ℕ) (A : Finset ℕ) : Decidable (AvoidsSubsetSum n A) := by
  unfold AvoidsSubsetSum
  infer_instance

def maxSubsetSumAvoidingCard (N n : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (AvoidsSubsetSum n)).sup Finset.card

def subsetSumAvoidanceNumber (c : ℝ) (n : ℕ) : ℕ :=
  maxSubsetSumAvoidingCard ⌊c * n⌋₊ n

/-- Repetitions are allowed here, unlike in AvoidsSubsetSum. -/
def AvoidsRepeatedSum (n : ℕ) (A : Finset ℕ) : Prop :=
  n ∉ AddSubmonoid.closure (A : Set ℕ)

def repeatedAvoidanceCard (N n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).powerset.filter (AvoidsRepeatedSum n)).sup Finset.card

def fNorm (c : ℝ) (n : ℕ) : ℝ := (subsetSumAvoidanceNumber c n : ℝ) / n
def gNorm (d : ℝ) (n : ℕ) : ℝ := (repeatedAvoidanceCard ⌊d * n⌋₊ n : ℝ) / n

theorem exists_nondivisor {n : ℕ} (hn : 0 < n) : ∃ q : ℕ, 0 < q ∧ ¬q ∣ n :=
  ⟨n + 1, by omega, Nat.not_dvd_of_pos_of_lt hn (by omega)⟩

/-- Least positive nondivisor; value 0 at n=0 is immaterial for n→∞. -/
def snd (n : ℕ) : ℕ :=
  if hn : 0 < n then Nat.find (exists_nondivisor hn) else 0

theorem snd_spec {n : ℕ} (hn : 0 < n) : 0 < snd n ∧ ¬snd n ∣ n := by
  simpa [snd, hn] using Nat.find_spec (exists_nondivisor hn)

theorem snd_le {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (h : ¬q ∣ n) : snd n ≤ q := by
  simpa [snd, hn] using Nat.find_min' (exists_nondivisor hn) ⟨hq, h⟩

/-- P_p(d), also defined for composite indices for the layer interface. -/
def stair (p : ℕ) (d : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (p - 1), max 0 (d - (j : ℝ) / (p - 1 : ℕ))) / p

def primeValues (n : ℕ) (d : ℝ) : Set ℝ :=
  {0} ∪ {x | ∃ p : ℕ, p.Prime ∧ ¬p ∣ n ∧ x = stair p d}

def primeEnvelope (n : ℕ) (d : ℝ) : ℝ := sSup (primeValues n d)

/-- The candidate retains dependence on divisibility of n. -/
def mPrime (n : ℕ) (d : ℝ) : ℝ :=
  max (d / (snd n : ℝ)) (max (primeEnvelope n d) (envelope d))

/-- Candidate for the original F_c(n)/n, including reflection and c≥1. -/
def finalMainTerm (c : ℝ) (n : ℕ) : ℝ :=
  if c ≤ 1 / 2 then mPrime n c
  else if c < 1 then c - 1 / 2 + mPrime n (1 - c)
  else c - 1 / 2

def ErrorTendsToZero (f g : ℕ → ℝ) : Prop :=
  Tendsto (fun n => f n - g n) atTop (𝓝 0)

/-- A quantitative asymptotic answer, not an exact finite-n formula. -/
def Erdos361Asymptotic : Prop :=
  ∀ c : ℝ, 0 < c → ErrorTendsToZero (fNorm c) (finalMainTerm c)

theorem stair_nonneg (p : ℕ) (d : ℝ) : 0 ≤ stair p d := by
  unfold stair
  positivity

theorem stair_le {p : ℕ} (hp : 0 < p) {d : ℝ} (hd : 0 ≤ d) : stair p d ≤ d := by
  unfold stair
  apply (div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p)).mpr
  calc
    _ ≤ ∑ _j ∈ Finset.range (p - 1), d := by
      apply Finset.sum_le_sum
      intro j _
      exact max_le hd (sub_le_self _ (by positivity))
    _ = (p - 1 : ℕ) * d := by simp
    _ ≤ (p : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) hd
    _ = d * p := mul_comm _ _

theorem primeValues_nonempty (n : ℕ) (d : ℝ) : (primeValues n d).Nonempty :=
  ⟨0, Or.inl rfl⟩

theorem primeValues_bdd (n : ℕ) {d : ℝ} (hd : 0 ≤ d) : BddAbove (primeValues n d) := by
  refine ⟨d, ?_⟩
  rintro x (rfl | ⟨p, hp, _, rfl⟩)
  · exact hd
  · exact stair_le hp.pos hd

theorem stair_le_mPrime {n p : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hp : p.Prime) (hnp : ¬p ∣ n) : stair p d ≤ mPrime n d := by
  have h : stair p d ≤ primeEnvelope n d :=
    le_csSup (primeValues_bdd n hd) (Or.inr ⟨p, hp, hnp, rfl⟩)
  exact h.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem envelope_le_mPrime (n : ℕ) (d : ℝ) : envelope d ≤ mPrime n d :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem nondivisor_le_mPrime {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (h : ¬q ∣ n) {d : ℝ} (hd : 0 ≤ d) : d / q ≤ mPrime n d := by
  have hs : (0 : ℝ) < snd n := by exact_mod_cast (snd_spec hn).1
  have hsq : (snd n : ℝ) ≤ q := by exact_mod_cast snd_le hn hq h
  exact (div_le_div_of_nonneg_left hd hs hsq).trans (le_max_left _ _)

theorem mPrime_nonneg (n : ℕ) (d : ℝ) : 0 ≤ mPrime n d :=
  (envelope_nonneg d).trans (envelope_le_mPrime n d)

end Erdos361.Final
