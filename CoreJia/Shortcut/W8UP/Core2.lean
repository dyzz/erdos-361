module
public import Shortcut.W8UP.Core1

@[expose] public section


/-! # The bottom layer of the middle family on a short interval

Tripling time turns `X₀` into a family whose finite sums avoid `(1, πσξ)`; Lemma 8.19 and
Lemma 8.16 then bound its mass by one third. -/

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

theorem mem_Full3 {Ω : G → Set ℝ} {σ : G →+ H} {π : H →+ Q} {q : Q} {t : ℝ}
    (h : ∀ h : H, π h = q → ∀ g : G, σ g = 3 • h → t ∈ Ω g) : t ∈ Full3 Ω σ π q := h

/-- **Lemma 8.16 after tripling time**: `β ≤ h/3`. -/
theorem beta_third {Ω : G → Set ℝ} {ν ξ : G} (hΩ : TargetAdmissible Ω ν) (hν : ν = 3 • ξ)
    (hξ2 : InMul 2 ξ) {σ : G →+ H} (hσ : Function.Surjective σ) {π : H →+ Q}
    (hkπ : Nat.card π.ker = 3) {m : ℕ} (hkσ : Nat.card σ.ker = 3 ^ (m + 1)) {i : ℕ}
    (hi1 : 1 ≤ i) (hil : i ≤ 3 ^ m) {w : ℝ} (hw0 : 0 < w) (hw2 : 6 * w < 1) :
    prefixMass (layer π (layer σ Ω (2 * 3 ^ m - i)) 0) w ≤ w / 3 := by
  set X : H → Set ℝ := layer σ Ω (2 * 3 ^ m - i) with hXdef
  set X0 : Q → Set ℝ := layer π X 0 with hX0def
  have hXc : ∀ h, IsClosed (X h) := fun h => layer_closed σ hΩ.closed _ h
  have hX0c : ∀ q, IsClosed (X0 q) := fun q => layer_closed π hXc 0 q
  have hXsub : ∀ h, X h ⊆ layer σ Ω 0 h := fun h => layer_anti σ Ω (Nat.zero_le _) h
  -- a point of `X0` and its chosen labels
  have hpt : ∀ (q : Q) (s : ℝ), s ∈ X0 q → ∃ h : H, π h = q ∧ s ∈ X h := by
    intro q s hs
    obtain ⟨h, hh, hsh⟩ := (mem_layer_zero_iff _ _ _ _).mp hs
    exact ⟨h, hh, hsh⟩
  set Z : Q → Set ℝ := fun q => (fun y : ℝ => (1 / 3 : ℝ) * y) ⁻¹' X0 q with hZdef
  have hZmem : ∀ (q : Q) (s : ℝ), s ∈ Z q ↔ (1 / 3 : ℝ) * s ∈ X0 q := fun q s => Iff.rfl
  have hscale : prefixMass Z (3 * w) = 3 * prefixMass X0 w := by
    have h := prefixMass_scaled X0 (τ := 1 / 3) (by norm_num) w
    rw [show w / (1 / 3 : ℝ) = 3 * w by ring] at h
    rw [hZdef, h]
    ring
  -- the three-fold sums land in `Full3`
  have hXF3 : ∀ (g h k : Q) (s t r : ℝ), s ∈ Z g → t ∈ Z h → r ∈ Z k → s ∈ Icc 0 (3 * w) →
      t ∈ Icc 0 (3 * w) → r ∈ Icc 0 (3 * w) → s + (t + r) ∈ Full3 Ω σ π (g + (h + k)) := by
    intro g h k s t r hs ht hr _ _ _
    obtain ⟨h₁, hh₁, hs₁⟩ := hpt g _ ((hZmem g s).mp hs)
    obtain ⟨h₂, hh₂, ht₂⟩ := hpt h _ ((hZmem h t).mp ht)
    obtain ⟨h₃, hh₃, hr₃⟩ := hpt k _ ((hZmem k r).mp hr)
    have htop := sigma_triple hΩ.additive hkσ hi1 hil hs₁ ht₂ hr₃
    refine mem_Full3 fun hh hπh gg hgg => ?_
    have hlab : π (h₁ + (h₂ + h₃)) = π hh := by
      rw [map_add, map_add, hh₁, hh₂, hh₃, hπh]
    have h3 : (3 : ℕ) • (h₁ + (h₂ + h₃)) = (3 : ℕ) • hh := nsmul_three_eq hkπ hlab
    obtain ⟨ga, hga⟩ := hσ (h₁ + (h₂ + h₃))
    have hgc : σ (gg - (ga + ga)) = h₁ + (h₂ + h₃) := by
      rw [map_sub, map_add, hga, hgg, ← h3]
      abel
    have hwa := layer_top_all htop ga hga
    have hwc := layer_top_all htop (gg - (ga + ga)) hgc
    have hsum := hΩ.additive _ _ _ _ hwa (hΩ.additive _ _ _ _ hwa hwc)
    have hlabel : ga + (ga + (gg - (ga + ga))) = gg := by abel
    have hvalue : (1 / 3 : ℝ) * s + ((1 / 3 : ℝ) * t + (1 / 3 : ℝ) * r) +
        ((1 / 3 : ℝ) * s + ((1 / 3 : ℝ) * t + (1 / 3 : ℝ) * r) +
          ((1 / 3 : ℝ) * s + ((1 / 3 : ℝ) * t + (1 / 3 : ℝ) * r))) = s + (t + r) := by ring
    rw [hlabel, hvalue] at hsum
    exact hsum
  -- `Full3` absorbs one more term
  have hFX : ∀ (g h : Q) (s t : ℝ), s ∈ Full3 Ω σ π g → t ∈ Z h → t ∈ Icc 0 (3 * w) →
      s + t ∈ Full3 Ω σ π (g + h) := by
    intro g h s t hs ht _
    obtain ⟨h', hh', ht'⟩ := hpt h _ ((hZmem h t).mp ht)
    obtain ⟨g₁, hg₁, ht₁⟩ := (mem_layer_zero_iff _ _ _ _).mp (hXsub h' ht')
    refine mem_Full3 fun hh hπh gg hgg => ?_
    have htriple : (1 / 3 : ℝ) * t + ((1 / 3 : ℝ) * t + (1 / 3 : ℝ) * t) ∈
        Ω (g₁ + (g₁ + g₁)) := hΩ.additive _ _ _ _ ht₁ (hΩ.additive _ _ _ _ ht₁ ht₁)
    have hv : (1 / 3 : ℝ) * t + ((1 / 3 : ℝ) * t + (1 / 3 : ℝ) * t) = t := by ring
    have hl : g₁ + (g₁ + g₁) = (3 : ℕ) • g₁ := by abel
    rw [hv, hl] at htriple
    have hback : σ (gg - (3 : ℕ) • g₁) = 3 • (hh - h') := by
      rw [map_sub, map_nsmul, hg₁, hgg, nsmul_sub]
    have hπ' : π (hh - h') = g := by rw [map_sub, hπh, hh']; abel
    have hs' := hs (hh - h') hπ' (gg - (3 : ℕ) • g₁) hback
    have hsum := hΩ.additive _ _ _ _ hs' htriple
    rw [show gg - (3 : ℕ) • g₁ + (3 : ℕ) • g₁ = gg by abel] at hsum
    exact hsum
  have hF1 : (1 : ℝ) ∉ Full3 Ω σ π (π (σ ξ)) := by
    intro hc
    refine hΩ.avoids (hc (σ ξ) rfl ν ?_)
    rw [hν, map_nsmul]
  classical
  have hkey := sums_avoid_bound (X := Z) (F := Full3 Ω σ π) (ν := π (σ ξ)) (d := 3 * w)
    (by linarith) (by linarith)
    (fun q => (hX0c q).preimage (by fun_prop))
    (by
      intro q t ht
      have h1 : (1 / 3 : ℝ) * t ∈ X0 q := (hZmem q t).mp ht
      obtain ⟨h, -, hth⟩ := hpt q _ h1
      obtain ⟨g, -, htg⟩ := (mem_layer_zero_iff _ _ _ _).mp (hXsub h hth)
      have := hΩ.nonnegative g _ htg
      linarith)
    hXF3 hFX hF1
  have hcap : ordinarySup (π (σ ξ)) (3 * w) ≤ 3 * w / 3 := by
    refine ordinarySup_third ?_ (by linarith) (by linarith)
    obtain ⟨g, hg⟩ := CoreJiaR7.inMul_map π (CoreJiaR7.inMul_map σ hξ2)
    exact ⟨g, hg.symm⟩
  rw [hscale] at hkey
  linarith [hkey.trans hcap]

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.beta_third
