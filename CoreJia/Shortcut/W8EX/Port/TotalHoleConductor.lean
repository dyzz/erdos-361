module
-- W8EX port: verbatim copy of `CoreJia.TotalHoleConductor` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.FinitePrefix
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! A uniform bound on the holes of one actual additive family gives an
actual full-label closed ray. The endpoint is supplied by closedness; it is
not inferred from an almost-everywhere covering statement. -/
noncomputable section
open Set MeasureTheory
namespace Shortcut.W8EX.CoreJia.TotalHoleConductor
open _root_.CoreJia
open Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth FinitePrefix

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem prefix_bound_at_actual_missing (D : Q → Set ℝ)
    (hDm : ∀ g, MeasurableSet (D g))
    (hadd : ∀ g h s t, s ∈ D g → t ∈ D h → s+t ∈ D (g+h))
    {t : ℝ} {η : Q} (ht : 0 ≤ t) (hmiss : t ∉ D η) :
    prefixMass D t ≤ t/2 := by
  apply reflection_prefix_le D hDm ht (η := η)
  intro hsum
  obtain ⟨g,s,hsg,u,hug,hsu⟩ := Set.mem_iUnion.mp hsum
  apply hmiss
  rw [← hsu]
  have hlabel : g+(η-g)=η := by abel
  simpa only [hlabel] using hadd g (η-g) s u hsg hug

/-- The original total-hole conductor, including its left endpoint. -/
theorem closed_ray_of_hole_bound (D : Q → Set ℝ)
    (hDc : ∀ g, IsClosed (D g))
    (hadd : ∀ g h s t, s ∈ D g → t ∈ D h → s+t ∈ D (g+h))
    {G : ℝ} (hholes : ∀ t : ℝ, 0 ≤ t → t-prefixMass D t ≤ G) :
    ∀ g, Ici (2*G) ⊆ D g := by
  have hG : 0 ≤ G := by
    have hz := hholes 0 le_rfl
    have hz0 : prefixMass D 0 = 0 := by
      unfold prefixMass
      simp_rw [intervalMass_nonpos _ le_rfl]
      simp
    simpa only [hz0,sub_zero] using hz
  intro g
  have hopen : Ioi (2*G) ⊆ D g := by
    intro t ht
    change 2*G<t at ht
    by_contra hmiss
    have ht0 : 0 ≤ t := by linarith
    have hp := prefix_bound_at_actual_missing D (fun g => (hDc g).measurableSet)
      hadd ht0 hmiss
    have hh := hholes t ht0
    linarith
  simpa only [closure_Ioi] using closure_minimal hopen (hDc g)

/-- Bounds at all multiples of one positive mesh control every real
cutoff. This uses the actual prefix's Lipschitz property, with no sampling
assumption about the sets between mesh points. -/
theorem all_holes_of_mesh_bound (D : Q → Set ℝ) {ρ G : ℝ} (hρ : 0 < ρ)
    (hmesh : ∀ n : ℕ, (n : ℝ)*ρ-prefixMass D ((n : ℝ)*ρ) ≤ G) :
    ∀ t : ℝ, 0 ≤ t → t-prefixMass D t ≤ G := by
  intro t _ht
  let n : ℕ := ⌈t/ρ⌉₊
  have ht : t ≤ (n : ℝ)*ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil (t/ρ))
  have hl := prefixMass_lipschitz D ht
  have hm := hmesh n
  linarith

theorem closed_ray_of_mesh_hole_bound (D : Q → Set ℝ)
    (hDc : ∀ g, IsClosed (D g))
    (hadd : ∀ g h s t, s ∈ D g → t ∈ D h → s+t ∈ D (g+h))
    {ρ G : ℝ} (hρ : 0 < ρ)
    (hmesh : ∀ n : ℕ, (n : ℝ)*ρ-prefixMass D ((n : ℝ)*ρ) ≤ G) :
    ∀ g, Ici (2*G) ⊆ D g :=
  closed_ray_of_hole_bound D hDc hadd (all_holes_of_mesh_bound D hρ hmesh)

end Shortcut.W8EX.CoreJia.TotalHoleConductor

