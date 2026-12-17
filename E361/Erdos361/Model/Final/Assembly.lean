module
public import Erdos361.Model.Final.Models

@[expose] public section


/-! Conditional assembly. Every unproved mathematical obligation is a theorem
parameter. In particular the CRT and discrete/continuous bridges are not
silently inferred from the names of the research branches. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Erdos361.Final
open Erdos361.W0Contract

/-- Uniform-in-n finite-model approximation for each fixed d and epsilon.
The modulus can depend on n and epsilon. This is a sufficient quantitative
bridge contract; equivalence to the historical profinite derivation is NOT proved. -/
def DiscreteModelBridge : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      ∃ q : ℕ, ∃ Ω : ZMod (q + 1) → Set ℝ,
        TargetAdmissible Ω (n : ZMod (q + 1)) ∧ gNorm d n ≤ prefixMass Ω d + ε

/-- Matching constructions for G, with a genuine full-sequence quantifier. -/
def CandidateLowerBound : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → mPrime n d ≤ gNorm d n + ε

/-- Only the fixed-c consequence of the stronger uniform F/G reduction is needed. -/
def DistinctSumBridge : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 → ErrorTendsToZero (fNorm c) (gNorm c)

/-- Includes the floor and endpoint errors in the reflected discrete cutoff.
Not a claim that G(n,floor(c*n)) is exactly the reflected real expression. -/
def ReflectionBridge : Prop :=
  ∀ c : ℝ, 1 / 2 < c → c < 1 →
    ErrorTendsToZero (gNorm c) (fun n => c - 1 / 2 + gNorm (1 - c) n)

/-- Classical large-cutoff branch, retained as explicit proof debt here. -/
def LargeCutoffBridge : Prop :=
  ∀ c : ℝ, 1 ≤ c → ErrorTendsToZero (fNorm c) (fun _ => c - 1 / 2)

theorem ErrorTendsToZero.trans {f g h : ℕ → ℝ}
    (hfg : ErrorTendsToZero f g) (hgh : ErrorTendsToZero g h) : ErrorTendsToZero f h := by
  have hh := hfg.add hgh
  simpa only [ErrorTendsToZero, sub_add_sub_cancel, add_zero] using hh

theorem ErrorTendsToZero.add_left (a : ℝ) {f g : ℕ → ℝ}
    (h : ErrorTendsToZero f g) :
    ErrorTendsToZero (fun n => a + f n) (fun n => a + g n) := by
  simpa only [ErrorTendsToZero, add_sub_add_left_eq_sub] using h

/-- Genuine sandwich assembly: the lower bound and a physical upper model
produce the n-dependent M' main term for the repeated-sum problem. -/
theorem repeated_asymptotic (hcyclic : CyclicUpper) (hmodel : DiscreteModelBridge)
    (hlower : CandidateLowerBound) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    ErrorTendsToZero (gNorm d) (fun n => mPrime n d) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hmodel d hd hd2 (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hlower d hd hd2 (ε / 2) (by positivity)
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  obtain ⟨q, Ω, hΩ, hu⟩ := hN₁ n (by omega) hn0
  have hm := hcyclic (q + 1) (n : ZMod (q + 1)) Ω hΩ d hd hd2
  rw [ZMod.val_natCast] at hm
  have hu' := hm.trans (cyclicCandidate_mod_le hn0 hd.le)
  have hl := hN₂ n (by omega) hn0
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Assembles the three c regimes. Error tends to zero; the n-dependent
main term itself is not asserted to converge. -/
theorem original_asymptotic_of_cyclic (hcyclic : CyclicUpper)
    (hmodel : DiscreteModelBridge) (hlower : CandidateLowerBound)
    (hFG : DistinctSumBridge) (hreflection : ReflectionBridge)
    (hlarge : LargeCutoffBridge) : Erdos361Asymptotic := by
  intro c hc
  by_cases hc2 : c ≤ 1 / 2
  · have hG := repeated_asymptotic hcyclic hmodel hlower hc hc2
    have hF := (hFG c hc (by linarith)).trans hG
    simpa only [ErrorTendsToZero, finalMainTerm, ite_eq_left hc2] using hF
  by_cases hc1 : c < 1
  · have hd : 0 < 1 - c := by linarith
    have hd2 : 1 - c ≤ 1 / 2 := by linarith
    have hG := repeated_asymptotic hcyclic hmodel hlower hd hd2
    have hr := (hreflection c (by linarith) hc1).trans (hG.add_left (c - 1 / 2))
    have hF := (hFG c hc hc1.le).trans hr
    simpa only [ErrorTendsToZero, finalMainTerm, ite_eq_right hc2, ite_eq_left hc1] using hF
  · simpa only [ErrorTendsToZero, finalMainTerm, ite_eq_right hc2, ite_eq_right hc1] using hlarge c (by linarith)


end Erdos361.Final
