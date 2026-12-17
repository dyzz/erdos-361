module
public import A5H.ThickWords
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Erdos361.A5H

/-- Round to the next point with the ORIGINAL residue, not to an arbitrary
nearby lattice point. The time error is less than q/N. -/
theorem round_original_label {q N : ℕ} [NeZero q] (hN : 0<N)
    (g : ZMod q) {s : ℝ} (hs : 0<s) :
    ∃ k : ℕ,0<k ∧ (k : ZMod q)=g ∧
      s≤(k : ℝ)/N ∧ (k : ℝ)/N<s+(q : ℝ)/N := by
  have hqr : (0 : ℝ)<q := by exact_mod_cast NeZero.pos q
  have hNr : (0 : ℝ)<N := by exact_mod_cast hN
  let x := ((N : ℝ)*s-g.val)/q
  let j := ⌈x⌉
  let z : ℤ := (g.val : ℤ)+(q : ℤ)*j
  have hlo : (N : ℝ)*s≤g.val+(q : ℝ)*(j : ℝ) := by
    have hh := (div_le_iff₀ hqr).mp (Int.le_ceil x)
    dsimp [x] at hh
    nlinarith
  have hhi : (g.val : ℝ)+(q : ℝ)*(j : ℝ)<(N : ℝ)*s+q := by
    have hh : (j : ℝ)-1<x := by have := Int.ceil_lt_add_one x;linarith
    have hh' := (lt_div_iff₀ hqr).mp hh
    nlinarith
  have hzpos : 0<z := by
    have hh : (0 : ℝ)<(g.val : ℝ)+(q : ℝ)*(j : ℝ) := by nlinarith
    exact_mod_cast hh
  let k := z.toNat
  have hkZ : (k : ℤ)=z := Int.toNat_of_nonneg hzpos.le
  have hkR : (k : ℝ)=(g.val : ℝ)+(q : ℝ)*(j : ℝ) := by exact_mod_cast hkZ
  have hkpos : 0<k := by omega
  have hklabel : (k : ZMod q)=g := by
    have hh := congrArg (fun z : ℤ => (z : ZMod q)) hkZ
    simpa [z] using hh
  refine ⟨k,hkpos,hklabel,?_,?_⟩
  · apply (le_div_iff₀ hNr).mpr
    rw [hkR]
    nlinarith
  · apply (div_lt_iff₀ hNr).mpr
    rw [hkR]
    have hcancel : ((q : ℝ)/N)*N=q := div_mul_cancel₀ _ hNr.ne'
    nlinarith

def gridCell (q N k : ℕ) : Set ℝ :=
  Icc ((k : ℝ)/N-(q : ℝ)/N) ((k : ℝ)/N)

theorem gridCell_mass {q N k : ℕ} :
    volume.real (gridCell q N k)=(q : ℝ)/N := by
  rw [gridCell,Real.volume_real_Icc]
  have h : (0 : ℝ)≤(q : ℝ)/N := by positivity
  rw [show (k : ℝ)/N-((k : ℝ)/N-(q : ℝ)/N)=(q : ℝ)/N by ring,
    max_eq_left h]

def prefixPoints (K : AddSubmonoid ℕ) (u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 u).filter (fun k => k∈K)

def labelPoints {q : ℕ} (K : AddSubmonoid ℕ) (u : ℕ) (g : ZMod q) : Finset ℕ :=
  (prefixPoints K u).filter (fun k => (k : ZMod q)=g)

theorem rounded_source_cover {q N : ℕ} [NeZero q] {Ω : ZMod q → Set ℝ}
    {ε d δ : ℝ} (hε : 0<ε) (hN : 0<N) (hmesh : (q : ℝ)/N≤δ)
    (g : ZMod q) :
    Ω g∩Icc ε d ⊆ ⋃ k∈labelPoints (thickIntegerMonoid Ω ε d δ N)
      (⌈d*(N : ℝ)⌉₊+q) g, gridCell q N k := by
  intro s hs
  obtain ⟨k,hkpos,hklabel,hlo,hhi⟩ := round_original_label hN g (hε.trans_le hs.2.1)
  have ht : thickLetter Ω ε d δ ((k : ℝ)/N,(k : ZMod q)) := by
    refine ⟨s,?_,hs.2.1,hs.2.2,?_⟩
    · simpa [hklabel] using hs.1
    · rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
  have hku : k≤⌈d*(N : ℝ)⌉₊+q := by
    have hNr : (0 : ℝ)<N := by exact_mod_cast hN
    have hc := Nat.le_ceil (d*(N : ℝ))
    have hh := (div_lt_iff₀ hNr).mp hhi
    have hcancel : ((q : ℝ)/N)*N=q := div_mul_cancel₀ _ hNr.ne'
    have hh' : (k : ℝ)≤(⌈d*(N : ℝ)⌉₊ : ℝ)+q := by nlinarith [hs.2.2]
    exact_mod_cast hh'
  apply mem_iUnion.mpr
  refine ⟨k,mem_iUnion.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hkpos,hku⟩,thickIntegerMonoid_source ht⟩,hklabel⟩
  · exact ⟨by change (k : ℝ)/N-(q : ℝ)/N≤s;linarith,hlo⟩

end Erdos361.A5H
