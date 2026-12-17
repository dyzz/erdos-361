module
public import Shortcut.W8UP.Kneser3

@[expose] public section


/-! # Counting lifts through a two-step quotient

`G →σ→ H →π→ Q`.  A point of the top layer of `σ` has *every* lift, and the pigeonhole
principle, Kneser's theorem and Cauchy–Davenport let one certify that a sum of layer points
has every lift.  Such a sum reflects to a point avoiding the image family. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open scoped Pointwise
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (RelSource InMul relSup)
open CoreJiaR7Counted

namespace Shortcut.W8UP

variable {G H Q : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [AddCommGroup Q] [Fintype Q]

theorem mem_fiberPts {σ : G →+ H} {S : G → Set ℝ} {t : ℝ} {h : H} {g : G} :
    g ∈ fiberPts σ S t h ↔ σ g = h ∧ t ∈ S g := by
  simp [fiberPts]

/-- A point of the top layer lies in every fibre above its label. -/
theorem layer_top_all {σ : G →+ H} {S : G → Set ℝ} {t : ℝ} {h : H}
    (ht : t ∈ layer σ S (Nat.card σ.ker - 1) h) : ∀ g : G, σ g = h → t ∈ S g := by
  classical
  intro g hg
  have hsub : fiberPts σ S t h ⊆ Finset.univ.filter (fun g => σ g = h) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_fiberPts.mp hx).1⟩
  have hc1 : Nat.card σ.ker - 1 + 1 ≤ (fiberPts σ S t h).card := ht
  have hpos : 0 < Nat.card (σ.ker) := Nat.card_pos
  have hle := card_fiber_le σ h
  have heq : fiberPts σ S t h = Finset.univ.filter (fun g => σ g = h) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : g ∈ fiberPts σ S t h := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
  exact (mem_fiberPts.mp hmem).2

/-- Conversely, a point lying in every fibre above `h` is in the top layer. -/
theorem layer_full_of_all {σ : G →+ H} {S : G → Set ℝ} {t : ℝ} {h : H} {g₀ : G} (hg₀ : σ g₀ = h)
    (hall : ∀ g : G, σ g = h → t ∈ S g) : t ∈ layer σ S (Nat.card σ.ker - 1) h := by
  classical
  have hinj : Function.Injective (fun k : ↥σ.ker => g₀ + (k : G)) :=
    fun x y hxy => Subtype.ext (add_left_cancel hxy)
  have hsub : (Finset.univ : Finset ↥σ.ker).image (fun k : ↥σ.ker => g₀ + (k : G)) ⊆
      fiberPts σ S t h := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    have hk : σ (g₀ + (k : G)) = h := by
      rw [map_add, hg₀, AddMonoidHom.mem_ker.mp k.2, add_zero]
    exact mem_fiberPts.mpr ⟨hk, hall _ hk⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hcard
  have hpos : 0 < Nat.card (σ.ker) := Nat.card_pos
  show Nat.card σ.ker - 1 + 1 ≤ _
  omega

theorem fiber_coset {σ : G →+ H} {S : G → Set ℝ} {t : ℝ} {h : H} {g₀ : G}
    (hg₀ : g₀ ∈ fiberPts σ S t h) : ∀ x ∈ fiberPts σ S t h, x - g₀ ∈ σ.ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker, map_sub, (mem_fiberPts.mp hx).1, (mem_fiberPts.mp hg₀).1, sub_self]

/-- Pigeonhole: two layers whose indices add past the kernel size sum into the top layer. -/
theorem sigma_pigeon {Ω : G → Set ℝ}
    (hadd : ∀ g g' (s t : ℝ), s ∈ Ω g → t ∈ Ω g' → s + t ∈ Ω (g + g'))
    {σ : G →+ H} {s t : ℝ} {h₁ h₂ : H} {a b : ℕ}
    (hs : s ∈ layer σ Ω a h₁) (ht : t ∈ layer σ Ω b h₂)
    (hab : Nat.card σ.ker ≤ a + b + 1) :
    s + t ∈ layer σ Ω (Nat.card σ.ker - 1) (h₁ + h₂) := by
  classical
  letI : DecidableEq G := Classical.decEq G
  have hA : a + 1 ≤ (fiberPts σ Ω s h₁).card := hs
  have hB : b + 1 ≤ (fiberPts σ Ω t h₂).card := ht
  obtain ⟨g₀, hg₀⟩ : (fiberPts σ Ω s h₁).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₁, hg₁⟩ : (fiberPts σ Ω t h₂).Nonempty := Finset.card_pos.mp (by omega)
  have hcard : Fintype.card ↥σ.ker < (fiberPts σ Ω s h₁).card + (fiberPts σ Ω t h₂).card := by
    rw [← Nat.card_eq_fintype_card]; omega
  have hfull := fiber_full (fiber_coset hg₀) (fiber_coset hg₁) hcard
  refine layer_full_of_all (g₀ := g₀ + g₁) ?_ ?_
  · rw [map_add, (mem_fiberPts.mp hg₀).1, (mem_fiberPts.mp hg₁).1]
  · intro g hg
    have hmem : g ∈ fiberPts σ Ω s h₁ + fiberPts σ Ω t h₂ := by
      refine hfull g ?_
      rw [AddMonoidHom.mem_ker, map_sub, hg, map_add, (mem_fiberPts.mp hg₀).1,
        (mem_fiberPts.mp hg₁).1, sub_self]
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hmem
    exact hadd _ _ _ _ (mem_fiberPts.mp hx).2 (mem_fiberPts.mp hy).2

/-- Kneser: the two middle layers of a `3`-power kernel sum into the lower layer. -/
theorem sigma_kneser {Ω : G → Set ℝ}
    (hadd : ∀ g g' (s t : ℝ), s ∈ Ω g → t ∈ Ω g' → s + t ∈ Ω (g + g'))
    {σ : G →+ H} {m : ℕ} (hker : Nat.card σ.ker = 3 ^ (m + 1))
    {s t : ℝ} {h₁ h₂ : H} {i : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ 3 ^ m)
    (hs : s ∈ layer σ Ω (2 * 3 ^ m - i) h₁) (ht : t ∈ layer σ Ω (2 * 3 ^ m - i) h₂) :
    s + t ∈ layer σ Ω (3 * 3 ^ m - i) (h₁ + h₂) := by
  classical
  letI : DecidableEq G := Classical.decEq G
  have hA : 2 * 3 ^ m - i + 1 ≤ (fiberPts σ Ω s h₁).card := hs
  have hB : 2 * 3 ^ m - i + 1 ≤ (fiberPts σ Ω t h₂).card := ht
  obtain ⟨g₀, hg₀⟩ : (fiberPts σ Ω s h₁).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₁, hg₁⟩ : (fiberPts σ Ω t h₂).Nonempty := Finset.card_pos.mp (by omega)
  have hS : Fintype.card ↥σ.ker = 3 ^ (m + 1) := by rw [← Nat.card_eq_fintype_card]; exact hker
  have hkn := fiber_pair hS (fiber_coset hg₀) (fiber_coset hg₁) hi1 hil (by omega) (by omega)
  have hsub : fiberPts σ Ω s h₁ + fiberPts σ Ω t h₂ ⊆ fiberPts σ Ω (s + t) (h₁ + h₂) := by
    intro g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hg
    refine mem_fiberPts.mpr ⟨?_, hadd _ _ _ _ (mem_fiberPts.mp hx).2 (mem_fiberPts.mp hy).2⟩
    rw [map_add, (mem_fiberPts.mp hx).1, (mem_fiberPts.mp hy).1]
  have := le_trans hkn (Finset.card_le_card hsub)
  show 3 * 3 ^ m - i + 1 ≤ _
  omega

/-- Three middle layers of a `3`-power kernel sum into the top layer. -/
theorem sigma_triple {Ω : G → Set ℝ}
    (hadd : ∀ g g' (s t : ℝ), s ∈ Ω g → t ∈ Ω g' → s + t ∈ Ω (g + g'))
    {σ : G →+ H} {m : ℕ} (hker : Nat.card σ.ker = 3 ^ (m + 1))
    {s t r : ℝ} {h₁ h₂ h₃ : H} {i : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ 3 ^ m)
    (hs : s ∈ layer σ Ω (2 * 3 ^ m - i) h₁) (ht : t ∈ layer σ Ω (2 * 3 ^ m - i) h₂)
    (hr : r ∈ layer σ Ω (2 * 3 ^ m - i) h₃) :
    s + (t + r) ∈ layer σ Ω (Nat.card σ.ker - 1) (h₁ + (h₂ + h₃)) := by
  classical
  letI : DecidableEq G := Classical.decEq G
  have hA : 2 * 3 ^ m - i + 1 ≤ (fiberPts σ Ω s h₁).card := hs
  have hB : 2 * 3 ^ m - i + 1 ≤ (fiberPts σ Ω t h₂).card := ht
  have hC : 2 * 3 ^ m - i + 1 ≤ (fiberPts σ Ω r h₃).card := hr
  obtain ⟨g₀, hg₀⟩ : (fiberPts σ Ω s h₁).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₁, hg₁⟩ : (fiberPts σ Ω t h₂).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₂, hg₂⟩ : (fiberPts σ Ω r h₃).Nonempty := Finset.card_pos.mp (by omega)
  have hS : Fintype.card ↥σ.ker = 3 ^ (m + 1) := by rw [← Nat.card_eq_fintype_card]; exact hker
  have hkn := fiber_triple hS (fiber_coset hg₀) (fiber_coset hg₁) (fiber_coset hg₂) hi1 hil
    (by omega) (by omega) (by omega)
  refine layer_full_of_all (g₀ := g₀ + (g₁ + g₂)) ?_ ?_
  · rw [map_add, map_add, (mem_fiberPts.mp hg₀).1, (mem_fiberPts.mp hg₁).1,
      (mem_fiberPts.mp hg₂).1]
  · intro g hg
    have hmem : g ∈ fiberPts σ Ω s h₁ + fiberPts σ Ω t h₂ + fiberPts σ Ω r h₃ := by
      refine hkn g ?_
      rw [AddMonoidHom.mem_ker, map_sub, hg, map_add, map_add,
        (mem_fiberPts.mp hg₀).1, (mem_fiberPts.mp hg₁).1, (mem_fiberPts.mp hg₂).1]
      abel
    obtain ⟨w, hw, z, hz, rfl⟩ := Finset.mem_add.mp hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hw
    have h1 := hadd _ _ _ _ (mem_fiberPts.mp hy).2 (mem_fiberPts.mp hz).2
    have h2 := hadd _ _ _ _ (mem_fiberPts.mp hx).2 h1
    have : x + (y + z) = x + y + z := by abel
    rwa [this] at h2

/-- Every lift of a point of the top layer of a two-step quotient. -/
theorem all_lifts_of_layer {Ω : G → Set ℝ} {σ : G →+ H} {π : H →+ Q} {s : ℝ} {q : Q}
    (hs : s ∈ layer π (layer σ Ω (Nat.card σ.ker - 1)) (Nat.card π.ker - 1) q) :
    ∀ g : G, π (σ g) = q → s ∈ Ω g := by
  intro g hg
  exact layer_top_all (layer_top_all hs (σ g) hg) g rfl

/-- A sum with every lift reflects into the complement of the image family. -/
theorem reflect_avoid {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν) {σ : G →+ H}
    {π : H →+ Q} {s r : ℝ} {q : Q} (hs : ∀ g : G, π (σ g) = q → s ∈ Ω g) (hsr : s + r = 1) :
    r ∉ layer π (layer σ Ω 0) 0 (π (σ ν) - q) := by
  intro hr
  obtain ⟨h, hh, hrh⟩ := (mem_layer_zero_iff _ _ _ _).mp hr
  obtain ⟨g', hg', hrg⟩ := (mem_layer_zero_iff _ _ _ _).mp hrh
  have hkey : π (σ (ν - g')) = q := by
    rw [map_sub, map_sub, hg', hh]
    abel
  have := hΩ.additive _ _ _ _ (hs _ hkey) hrg
  rw [sub_add_cancel, hsr] at this
  exact hΩ.avoids this

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.sigma_pigeon
#print axioms Shortcut.W8UP.sigma_kneser
#print axioms Shortcut.W8UP.sigma_triple
#print axioms Shortcut.W8UP.all_lifts_of_layer
#print axioms Shortcut.W8UP.reflect_avoid
