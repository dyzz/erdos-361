module
-- W8EX port: verbatim copy of `CoreJia.MiddleMixedPair` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.MiddlePrefix
public import Shortcut.W8EX.Port.MixedGrowth
public import Shortcut.W8EX.Port.DenseConductor

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! The actual mixed-source hinge for P03. The same finite bottom prefix
pays every complementary pair. No global-hole integrability premise is
needed: each reflected TOP source lies inside the original double window. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.MiddleMixedPair
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth RealReflection DenseWordBudget MiddlePrefix

variable {q ℓ : ℕ} [NeZero q]

theorem triple_bottom_growth (X : Model q ℓ)
    (hsparse : X.bottomMass ≤ X.d/2) (hpos : 0 < X.bottomMass)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤) :
    3*X.bottomMass ≤ prefixMass (X.layers 0) (2*X.d) := by
  obtain ⟨ρ,σ,hρ0,_,hend,hmax⟩ := prefix_maximum X
  have hρM := double_mass_le_maximum X hsparse hρ0 hmax
  have hρ : 0 < ρ := by linarith
  have hg := MixedGrowth.mixed_growth_aligned hρ (prefixSource X 0) (prefixSource X 0)
    (prefix_compact X (Nat.zero_le _)) (prefix_compact X (Nat.zero_le _))
    hmax hmax (prefix_origin X) hend hgen ⟨0,0,prefix_origin X⟩
  have hs : ∀ g, sumset (prefixSource X 0) (prefixSource X 0) g ⊆
      X.layers 0 g ∩ Icc 0 (2*X.d) := by
    intro g z hz
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    have ha := X.valid.additive 0 0 (Nat.zero_le _) (Nat.zero_le _) h (g-h) s t hs.1 ht.1
    have hl : h+(g-h)=g := by abel
    refine ⟨by simpa only [Nat.zero_add,Nat.min_eq_left (Nat.zero_le _),hl] using ha,?_,?_⟩
    · exact add_nonneg hs.2.1 ht.2.1
    · linarith [hs.2.2,ht.2.2]
  have hu := mass_le_original_prefix X _ hs
  change min (X.bottomMass+2*X.bottomMass) (ρ+X.bottomMass) ≤ _ at hg
  rw [min_eq_left (by linarith)] at hg
  linarith

theorem sparse_double_conductor (X : Model q ℓ)
    (hsparse : X.bottomMass ≤ X.d/2) (hthird : X.d/3 < X.bottomMass)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤) :
    ∀ g, Ici (2*(2*X.d-prefixMass (X.layers 0) (2*X.d))) ⊆ X.layers 0 g := by
  exact by have hg := triple_bottom_growth X hsparse (by linarith [X.positive]) hgen
           apply DenseConductor.ray_of_strict_half_density (X.layers 0) X.valid.origin
             (fun g => X.valid.closed 0 (Nat.zero_le _) g) ?_
             (show 0 < 2*X.d by linarith [X.positive]) (by linarith)
           intro g h s t hs ht
           simpa using X.valid.additive 0 0 (Nat.zero_le _) (Nat.zero_le _) g h s t hs ht

/-- Every actual TOP point is above the complement of any full-label
bottom ray, including isolated points and the exact boundary. -/
theorem top_time_gt_of_ray (X : Model q ℓ) {c : ℝ}
    (hray : ∀ g, Ici c ⊆ X.layers 0 g)
    {g : ZMod q} {t : ℝ} (ht : t ∈ X.layers (ℓ-1) g) : 1-c < t := by
  by_contra hn
  have hb : 1-t ∈ X.layers 0 (X.eta-g) :=
    hray (X.eta-g) (by change c ≤ 1-t; linarith)
  have ha := X.valid.additive (ℓ-1) 0 le_rfl (Nat.zero_le _)
    g (X.eta-g) t (1-t) ht hb
  have hl : g+(X.eta-g)=X.eta := by abel
  have he : t+(1-t)=1 := by ring
  exact X.valid.avoids (by simpa only [Nat.add_zero,min_self,hl,he] using ha)

/-- A compact TOP source lying before time one reflects into the holes of
one fixed original bottom window. The source need not have positive mass. -/
theorem receiver_hole_bound (X : Model q ℓ) {c D : ℝ} (hD : 0 ≤ D) (hcD : c ≤ D)
    (hray : ∀ g, Ici c ⊆ X.layers 0 g)
    (A : ZMod q → Set ℝ) (hAc : ∀ g, IsCompact (A g))
    (hAtop : ∀ g t, t ∈ A g → t ∈ X.layers (ℓ-1) g)
    (hAone : ∀ g t, t ∈ A g → t ≤ 1) :
    mass A+prefixMass (X.layers 0) D ≤ D := by
  let B : ZMod q → Set ℝ := fun g => X.layers 0 g ∩ Icc 0 D
  by_contra hn
  have hsum : (1 : ℝ) ∈ sumset B A X.eta := by
    apply reflection_of_mass_gt B A
      (fun g => (X.valid.closed 0 (Nat.zero_le _) g).measurableSet.inter measurableSet_Icc)
      (fun g => (hAc g).isClosed.measurableSet) hD (fun _ _ ht => ht.2)
    · intro g t ht
      have hu := hAone (X.eta-g) (1-t) ht
      have hl := top_time_gt_of_ray X hray (hAtop (X.eta-g) (1-t) ht)
      constructor <;> linarith
    · change D-0 < prefixMass (X.layers 0) D+mass A
      linarith
  obtain ⟨g,s,hs,t,ht,hst⟩ := Set.mem_iUnion.mp hsum
  have ha := X.valid.additive 0 (ℓ-1) (Nat.zero_le _) le_rfl
    g (X.eta-g) s t hs.1 (hAtop (X.eta-g) t ht)
  have hl : g+(X.eta-g)=X.eta := by abel
  exact X.valid.avoids (by simpa only [Nat.zero_add,min_self,hl,hst] using ha)

/-- The complete original mixed-growth bound for each complementary
  positive-mass pair in the sparse hard branch. Actual nonempty anchors,
the full generated support, and the second source's diameter are proved. -/
theorem complementary_pair (X : Model q ℓ)
    (hlower : 1/4 ≤ X.d) (hupper : X.d ≤ 1/3)
    (hsparse : X.bottomMass ≤ X.d/2) (hhard : 2*X.ordinary < X.bottomMass)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤)
    {i j : ℕ} (hi : i ≤ ℓ-1) (hj : j ≤ ℓ-1) (hgrade : ℓ-1 ≤ i+j)
    (hpi : 0 < prefixMass (X.layers i) X.d)
    (hpj : 0 < prefixMass (X.layers j) X.d) :
    prefixMass (X.layers i) X.d+prefixMass (X.layers j) X.d ≤ X.d-2*X.bottomMass := by
  have hguards := ordinary_guards X hlower hupper
  have hthird : X.d/3 < X.bottomMass := by linarith [hguards.1]
  have hM : 0 < X.bottomMass := by linarith [X.positive]
  obtain ⟨ρ,σ,hρ0,_,hend,hmax⟩ := prefix_maximum X
  have hρM := double_mass_le_maximum X hsparse hρ0 hmax
  have hρ : 0 < ρ := by linarith
  let G : ℝ := 2*X.d-prefixMass (X.layers 0) (2*X.d)
  have hgrowth := triple_bottom_growth X hsparse hM hgen
  have hG : G ≤ 2*X.d-3*X.bottomMass := by dsimp only [G]; linarith
  have hGd : G ≤ X.d := by linarith
  have hray : ∀ g, Ici (2*G) ⊆ X.layers 0 g :=
    sparse_double_conductor X hsparse hthird hgen
  let E := prefixSource X 0
  let A := sumset (prefixSource X i) (prefixSource X j)
  let P := sumset E A
  have hEc : ∀ g, IsCompact (E g) := prefix_compact X (Nat.zero_le _)
  have hAc : ∀ g, IsCompact (A g) := fun g =>
    isCompact_iUnion (fun h => (prefix_compact X hi h).add (prefix_compact X hj (g-h)))
  have hPc : ∀ g, IsCompact (P g) := fun g =>
    isCompact_iUnion (fun h => (hEc h).add (hAc (g-h)))
  have hAb : ∀ g, A g ⊆ Icc 0 (2*X.d) := by
    intro g z hz
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    constructor
    · exact add_nonneg hs.2.1 ht.2.1
    · linarith [hs.2.2,ht.2.2]
  have hAtop : ∀ g t, t ∈ A g → t ∈ X.layers (ℓ-1) g := by
    intro g z hz
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    have ha := X.valid.additive i j hi hj h (g-h) s t hs.1 ht.1
    have hl : h+(g-h)=g := by abel
    simpa only [min_eq_right hgrade,hl] using ha
  have hPtop : ∀ g t, t ∈ P g → t ∈ X.layers (ℓ-1) g := by
    intro g z hz
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    have ha := X.valid.additive 0 (ℓ-1) (Nat.zero_le _) le_rfl h (g-h) s t hs.1
      (hAtop (g-h) t ht)
    have hl : h+(g-h)=g := by abel
    simpa only [Nat.zero_add,min_self,hl] using ha
  have hPone : ∀ g t, t ∈ P g → t ≤ 1 := by
    intro g z hz
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    have hb := hAb (g-h) ht
    linarith [hs.2.2,hb.2]
  have hhole := receiver_hole_bound X (show 0 ≤ 2*X.d by linarith [X.positive])
    (show 2*G ≤ 2*X.d by linarith) hray P hPc hPtop hPone
  have hPmass : mass P ≤ G := by dsimp only [G]; linarith
  obtain ⟨g,s,hs,hsd⟩ := FinitePrefix.actual_point_of_prefix_pos (X.layers i) hpi
  obtain ⟨h,t,ht,htd⟩ := FinitePrefix.actual_point_of_prefix_pos (X.layers j) hpj
  have hNC := compact_sumset_growth (prefixSource X i) (prefixSource X j)
    (prefix_compact X hi) (prefix_compact X hj)
    (fun _ _ hz => hz.2) (fun _ _ hz => hz.2) ⟨g,s,hs,hsd⟩ ⟨h,t,ht,htd⟩
  have hAmass : prefixMass (X.layers i) X.d+prefixMass (X.layers j) X.d ≤ mass A := hNC
  have hAne : ∃ g, (A g).Nonempty := by
    refine ⟨g+h,s+t,?_⟩
    exact Set.mem_iUnion.mpr ⟨g,s,⟨hs,hsd⟩,t,by simpa [prefixSource] using And.intro ht htd,rfl⟩
  have hdiam : ∀ g h x y, x ∈ A g → y ∈ A h → x-y ≤ ρ := by
    intro g h x y hx hy
    have hxb := hAb g hx
    have hyb := top_time_gt_of_ray X hray (hAtop h y hy)
    linarith [hxb.2,hguards.2]
  have hmix := MixedGrowth.mixed_growth_of_time_diameter hρ E A hEc hAc
    hmax hdiam (prefix_origin X) hend hgen hAne
  have hmin : min (X.bottomMass+2*mass A) (ρ+mass A) ≤ G := hmix.trans hPmass
  rcases min_le_iff.mp hmin with hleft | hright
  · linarith
  · linarith

end Shortcut.W8EX.CoreJia.MiddleMixedPair

