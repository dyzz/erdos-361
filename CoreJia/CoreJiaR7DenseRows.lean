module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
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
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import CoreJiaR7Bridge
public import CoreJia.Mass
public import CoreJia.DenseConductor

@[expose] public section


/-! merged module `CoreJiaR7DenseRows` (cj_cluster): `CoreJiaR7DenseCert`, `CoreJiaR7Counted`, `CoreJiaR7DenseRows` -/
-- Integration patch G44G45 (2026-12-16): the p = 5/7 dense certificates (`cert5_*`, `cert7_*`,
-- `dense_bound_5/7`), `relValue_le_of_dense5/7` and `dense_branch_le_relSup` moved to
-- `CoreJiaR7SparseCert`, so that this infrastructure module no longer contains certificates.

section
-- from `CoreJiaR7DenseCert`
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
namespace CoreJiaR7

/-- The dense count rows, with every guard kept. `h` is the HALF price. -/
structure DenseRows (p : ℕ) (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ) (h : ℝ) : Prop where
  L_nonneg : ∀ i, 0 ≤ L i
  V_nonneg : ∀ i, 0 ≤ V i
  L_zero : ∀ i, I < i → L i = 0
  V_zero : ∀ r, R < r → V r = 0
  Lmon : ∀ i, L (i + 1) ≤ L i
  Vmon : ∀ i, V (i + 1) ≤ V i
  contain : ∀ i, V i ≤ L i
  dense : d / 2 ≤ L 0
  boxL : ∀ i, L i ≤ d
  boxV : ∀ i, V i ≤ d
  bm : ∀ i j t, i ≤ I → j ≤ I → t = min (i + j) (p - 1) → L i + L j ≤ d + L t
  safeBM : ∀ r s t, r ≤ R → s ≤ I → t = min (r + s) (p - 1) → V r + L s ≤ d + V t
  pair : ∀ r s, r ≤ R → s ≤ I → p - 1 ≤ r + s → V r + L s + L 0 ≤ 2 * d - 1 / 2
  word2 : ∀ r i j, r ≤ R → i ≤ I → j ≤ I → p - 1 ≤ r + i + j →
    V r + L i + L j + L 0 ≤ 4 * d - 1
  wordk : ∀ r k s, r ≤ R → s ≤ I → 3 ≤ k → k ≤ 7 → p - 1 ≤ r + k * s →
    V r + k * L s + L 0 ≤ (k + 2) * d - 1
  half : ∀ r s, r ≤ R → s ≤ I → p - 1 ≤ r + 2 * s → L s ≤ h
  cut : ∀ r k s, r ≤ R → 2 * r > R → 3 ≤ k → k ≤ 5 → 1 ≤ s → s ≤ I → p - 1 ≤ r + k * s →
    k * L s + V r ≤ (k + 1) * d - 1
  shortR : V 0 ≤ d - 1 / (2 * p)
  shortH : L 0 + V 0 ≤ 2 * d - 1 / p

end CoreJiaR7
end

section
-- from `CoreJiaR7Counted`
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Pointwise
open Erdos361.W0Contract

namespace CoreJiaR7Counted
open Classical

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-! ## Counted layers -/

/-- Actual points of the fibre family `S` above `(t, h)`. -/
def fiberPts (π : G →+ H) (S : G → Set ℝ) (t : ℝ) (h : H) : Finset G :=
  Finset.univ.filter (fun g => π g = h ∧ t ∈ S g)

/-- `C_i = {(t,h) : #{g ∈ π⁻¹ h : t ∈ S g} ≥ i + 1}`, fibrewise over `H`. -/
def layer (π : G →+ H) (S : G → Set ℝ) (i : ℕ) (h : H) : Set ℝ :=
  {t | i + 1 ≤ (fiberPts π S t h).card}

theorem mem_layer_iff (π : G →+ H) (S : G → Set ℝ) (i : ℕ) (h : H) (t : ℝ) :
    t ∈ layer π S i h ↔
      ∃ F : Finset G, i + 1 ≤ F.card ∧ ∀ g ∈ F, π g = h ∧ t ∈ S g := by
  constructor
  · intro ht
    exact ⟨fiberPts π S t h, ht, fun g hg => (Finset.mem_filter.mp hg).2⟩
  · rintro ⟨F, hF, hFm⟩
    refine le_trans hF (Finset.card_le_card ?_)
    intro g hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFm g hg⟩

theorem layer_eq (π : G →+ H) (S : G → Set ℝ) (i : ℕ) (h : H) :
    layer π S i h =
      ⋃ F : Finset G, ⋃ (_ : i + 1 ≤ F.card ∧ ∀ g ∈ F, π g = h),
        ⋂ g ∈ F, S g := by
  ext t
  rw [mem_layer_iff]
  simp only [mem_iUnion, mem_iInter, exists_prop]
  constructor
  · rintro ⟨F, hF, hFm⟩
    exact ⟨F, ⟨hF, fun g hg => (hFm g hg).1⟩, fun g hg => (hFm g hg).2⟩
  · rintro ⟨F, ⟨hF, hπ⟩, hS⟩
    exact ⟨F, hF, fun g hg => ⟨hπ g hg, hS g hg⟩⟩

theorem layer_closed (π : G →+ H) {S : G → Set ℝ} (hS : ∀ g, IsClosed (S g))
    (i : ℕ) (h : H) : IsClosed (layer π S i h) := by
  rw [layer_eq]
  exact isClosed_iUnion_of_finite fun F => isClosed_iUnion_of_finite fun _ =>
    isClosed_iInter fun g => isClosed_iInter fun _ => hS g

theorem layer_measurable (π : G →+ H) {S : G → Set ℝ}
    (hS : ∀ g, MeasurableSet (S g)) (i : ℕ) (h : H) :
    MeasurableSet (layer π S i h) := by
  rw [layer_eq]
  exact MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun g => MeasurableSet.iInter fun _ => hS g

theorem layer_succ_subset (π : G →+ H) (S : G → Set ℝ) (i : ℕ) (h : H) :
    layer π S (i + 1) h ⊆ layer π S i h := fun _ ht => by
  simp only [layer, Set.mem_ofPred_eq] at ht ⊢
  omega

theorem layer_mono_source (π : G →+ H) {S T : G → Set ℝ} (hST : ∀ g, S g ⊆ T g)
    (i : ℕ) (h : H) : layer π S i h ⊆ layer π T i h := by
  intro t ht
  refine le_trans ht (Finset.card_le_card ?_)
  intro g hg
  obtain ⟨_, hπ, hS⟩ := Finset.mem_filter.mp hg
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ, hST g hS⟩

/-! ## Cauchy–Davenport in the kernel -/

theorem le_minOrder_ker (π : G →+ H) (hp : (Nat.card π.ker).Prime) :
    ((Nat.card π.ker : ℕ) : ℕ∞) ≤ AddMonoid.minOrder π.ker := by
  refine AddMonoid.le_minOrder.mpr fun a ha _ => ?_
  have hdvd : addOrderOf a ∣ Nat.card π.ker := addOrderOf_dvd_natCard a
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) ha
  · rw [h1]

/-- Two finite sets inside single `π`-fibres: their sum meets at least
`min p (|A|+|B|-1)` points of any set containing all pairwise sums. -/
theorem fiber_cauchy_davenport (π : G →+ H) (hp : (Nat.card π.ker).Prime)
    {A B C : Finset G} {a0 b0 : G} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B)
    (hA : ∀ a ∈ A, π a = π a0) (hB : ∀ b ∈ B, π b = π b0)
    (hC : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) :
    min (Nat.card π.ker) (A.card + B.card - 1) ≤ C.card := by
  set K := π.ker
  let A' : Finset K := Finset.univ.filter (fun k => a0 + (k : G) ∈ A)
  let B' : Finset K := Finset.univ.filter (fun k => b0 + (k : G) ∈ B)
  have emb (c : G) : Function.Injective (fun k : K => c + (k : G)) := by
    intro x y hxy
    exact Subtype.ext (add_left_cancel hxy)
  have hcardA : A.card ≤ A'.card := by
    have : A ⊆ A'.map ⟨_, emb a0⟩ := by
      intro a ha
      have hk : a - a0 ∈ K := by
        rw [AddMonoidHom.mem_ker, map_sub, hA a ha, sub_self]
      refine Finset.mem_map.mpr ⟨⟨a - a0, hk⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩
      · simp
    simpa using Finset.card_le_card this
  have hcardB : B.card ≤ B'.card := by
    have : B ⊆ B'.map ⟨_, emb b0⟩ := by
      intro b hb
      have hk : b - b0 ∈ K := by
        rw [AddMonoidHom.mem_ker, map_sub, hB b hb, sub_self]
      refine Finset.mem_map.mpr ⟨⟨b - b0, hk⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩
      · simp
    simpa using Finset.card_le_card this
  have hsum : (A' + B').card ≤ C.card := by
    have : (A' + B').map ⟨_, emb (a0 + b0)⟩ ⊆ C := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hk
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      have := hC _ hu' _ hv'
      simp only [Function.Embedding.coeFn_mk, AddSubgroup.coe_add]
      convert this using 1
      abel
    simpa using Finset.card_le_card this
  have hA'ne : A'.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha0⟩⟩
  have hB'ne : B'.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb0⟩⟩
  have hcd := cauchy_davenport_minOrder_add hA'ne hB'ne
  have hmo := le_minOrder_ker π hp
  have h2 : min (Nat.card K) (A'.card + B'.card - 1) ≤ (A' + B').card := by
    rcases min_le_iff.mp hcd with h | h
    · have : ((Nat.card K : ℕ) : ℕ∞) ≤ ((A' + B').card : ℕ∞) := hmo.trans h
      exact (min_le_left _ _).trans (by exact_mod_cast this)
    · exact (min_le_right _ _).trans (by exact_mod_cast h)
  have h3 : min (Nat.card K) (A.card + B.card - 1) ≤ min (Nat.card K) (A'.card + B'.card - 1) :=
    min_le_min_left _ (by omega)
  omega

/-- **ACTUAL-IDEAL.** Counted layers inherit the capped ideal law. -/
theorem layer_add (π : G →+ H) (hp : (Nat.card π.ker).Prime) {S T U : G → Set ℝ}
    (hadd : ∀ g g' s u, s ∈ S g → u ∈ T g' → s + u ∈ U (g + g'))
    {i j : ℕ} {h h' : H} {t u : ℝ}
    (ht : t ∈ layer π S i h) (hu : u ∈ layer π T j h') :
    t + u ∈ layer π U (min (i + j) (Nat.card π.ker - 1)) (h + h') := by
  set A := fiberPts π S t h
  set B := fiberPts π T u h'
  have hAc : i + 1 ≤ A.card := ht
  have hBc : j + 1 ≤ B.card := hu
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hAm := fun a (ha : a ∈ A) => (Finset.mem_filter.mp ha).2
  have hBm := fun b (hb : b ∈ B) => (Finset.mem_filter.mp hb).2
  have hcd := fiber_cauchy_davenport π hp ha0 hb0
    (C := fiberPts π U (t + u) (h + h'))
    (fun a ha => by rw [(hAm a ha).1, (hAm a0 ha0).1])
    (fun b hb => by rw [(hBm b hb).1, (hBm b0 hb0).1])
    (fun a ha b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [map_add, (hAm a ha).1, (hBm b hb).1],
      hadd _ _ _ _ (hAm a ha).2 (hBm b hb).2⟩)
  have hp2 := hp.two_le
  show min (i + j) (Nat.card π.ker - 1) + 1 ≤ (fiberPts π U (t + u) (h + h')).card
  omega

/-! ## Real-axis growth rows -/

theorem prefixMass_mono_set {X Y : H → Set ℝ} (hXY : ∀ h, X h ⊆ Y h) (d : ℝ) :
    prefixMass X d ≤ prefixMass Y d := by
  unfold prefixMass intervalMass
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun g _ => ENNReal.toReal_mono (CoreJia.intervalMass_finite _ _)
      (measure_mono (inter_subset_inter_left _ (hXY g)))) (Nat.cast_nonneg _)

theorem prefixMass_le_self (X : H → Set ℝ) {d : ℝ} (hd : 0 ≤ d) : prefixMass X d ≤ d := by
  haveI : Nonempty H := ⟨0⟩
  have h := CoreJia.prefixMass_increment X hd
  have h0 : prefixMass X 0 = 0 := by
    unfold prefixMass intervalMass
    have hz : ∀ g : H, volume (X g ∩ Icc (0 : ℝ) 0) = 0 := fun g =>
      measure_mono_null
        (show X g ∩ Icc (0 : ℝ) 0 ⊆ {0} from fun t ht => le_antisymm ht.2.2 ht.2.1)
        (measure_singleton 0)
    simp only [hz, ENNReal.toReal_zero, Finset.sum_const_zero, zero_div]
  linarith

theorem exists_point_of_pos {X : H → Set ℝ} {d : ℝ} (hpos : 0 < prefixMass X d) :
    ∃ g s, s ∈ X g ∧ s ∈ Icc 0 d := by
  by_contra hne
  have hz : prefixMass X d = 0 := by
    unfold prefixMass intervalMass
    have : ∀ g : H, (volume (X g ∩ Icc 0 d)).toReal = 0 := by
      intro g
      have he : X g ∩ Icc 0 d = ∅ := by
        ext s
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hs hsd => hne ⟨g, s, hs, hsd⟩
      simp [he]
    simp [this]
  linarith

/-- Generic growth row: if `X + Y ⊆ Z` fibrewise, then
`μ(X^[d]) + μ(Y^[d]) ≤ d + μ(Z^[d])`. Zero-mass inputs are allowed. -/
theorem growth_row {X Y Z : H → Set ℝ} (hX : ∀ h, MeasurableSet (X h))
    (hY : ∀ h, MeasurableSet (Y h)) (hZ : ∀ h, MeasurableSet (Z h))
    (hadd : ∀ h h' s t, s ∈ X h → t ∈ Y h' → s + t ∈ Z (h + h'))
    {d : ℝ} (hd : 0 ≤ d) :
    prefixMass X d + prefixMass Y d ≤ d + prefixMass Z d := by
  haveI : Nonempty H := ⟨0⟩
  have hZ0 := CoreJia.prefixMass_nonneg Z d
  rcases (CoreJia.prefixMass_nonneg X d).eq_or_lt with hX0 | hXpos
  · rw [← hX0, zero_add]; linarith [prefixMass_le_self Y hd]
  rcases (CoreJia.prefixMass_nonneg Y d).eq_or_lt with hY0 | hYpos
  · rw [← hY0, add_zero]; linarith [prefixMass_le_self X hd]
  obtain ⟨g, s, hs, hsd⟩ := exists_point_of_pos hXpos
  obtain ⟨g', t, ht, htd⟩ := exists_point_of_pos hYpos
  have hg := CoreJia.RealFiniteGrowth.bounded_growth
    (fun h => X h ∩ Icc 0 d) (fun h => Y h ∩ Icc 0 d) (fun h => Z h ∩ Icc 0 (d + d))
    (fun h => (hX h).inter measurableSet_Icc) (fun h => (hY h).inter measurableSet_Icc)
    (fun h => (hZ h).inter measurableSet_Icc)
    (fun _ => inter_subset_right) (fun _ => inter_subset_right) (fun _ => inter_subset_right)
    (g := g) (h := g') ⟨hs, hsd⟩ ⟨ht, htd⟩
    (fun i j z w hz hw => ⟨hadd i j z w hz.1 hw.1,
      by constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]⟩)
  have e1 : CoreJia.RealFiniteGrowth.mass (fun h => X h ∩ Icc 0 d) = prefixMass X d := rfl
  have e2 : CoreJia.RealFiniteGrowth.mass (fun h => Y h ∩ Icc 0 d) = prefixMass Y d := rfl
  have e3 : CoreJia.RealFiniteGrowth.mass (fun h => Z h ∩ Icc 0 (d + d)) =
      prefixMass Z (d + d) := rfl
  rw [e1, e2, e3] at hg
  have hinc := CoreJia.prefixMass_increment Z (show d ≤ d + d by linarith)
  linarith

/-! ## The round 7 rows -/

section Rows
variable (π : G →+ H) (M : G → Set ℝ) (η : G) (d : ℝ)

/-- `L_i = μ_H(C_i^[d])`. -/
def L (i : ℕ) : ℝ := prefixMass (layer π M i) d

/-- `V_r = μ_H(A_r^[d])`, counting the actual safe ideal `J = safe M η`. -/
def V (r : ℕ) : ℝ := prefixMass (layer π (CoreJiaR7.safe M η) r) d

variable {π M η d}

theorem safe_measurable (hM : CoreJiaR7.RelSource M) (g : G) :
    MeasurableSet (CoreJiaR7.safe M η g) :=
  ((hM.closed g).measurableSet).inter
    (((hM.closed (η - g)).measurableSet.compl).preimage
      (measurable_const.sub measurable_id))

theorem L_nonneg (i : ℕ) : 0 ≤ L π M d i := CoreJia.prefixMass_nonneg _ _
theorem V_nonneg (r : ℕ) : 0 ≤ V π M η d r := CoreJia.prefixMass_nonneg _ _

theorem Lmon (i : ℕ) : L π M d (i + 1) ≤ L π M d i :=
  prefixMass_mono_set (layer_succ_subset π M i) d

theorem Vmon (r : ℕ) : V π M η d (r + 1) ≤ V π M η d r :=
  prefixMass_mono_set (layer_succ_subset π _ r) d

theorem contain (r : ℕ) : V π M η d r ≤ L π M d r :=
  prefixMass_mono_set (layer_mono_source π (CoreJiaR7.safe_subset M η) r) d

theorem boxL (hd : 0 ≤ d) (i : ℕ) : L π M d i ≤ d := prefixMass_le_self _ hd
theorem boxV (hd : 0 ≤ d) (r : ℕ) : V π M η d r ≤ d := prefixMass_le_self _ hd

/-- **BM** for actual counted layers: `L_i + L_j ≤ d + L_min(i+j,p-1)`. -/
theorem bm (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd : 0 ≤ d)
    (i j : ℕ) :
    L π M d i + L π M d j ≤ d + L π M d (min (i + j) (Nat.card π.ker - 1)) :=
  growth_row (layer_measurable π (fun g => (hM.closed g).measurableSet) i)
    (layer_measurable π (fun g => (hM.closed g).measurableSet) j)
    (layer_measurable π (fun g => (hM.closed g).measurableSet) _)
    (fun _ _ _ _ hs ht => layer_add π hp hM.additive hs ht) hd

/-- **safeBM**: `V_r + L_s ≤ d + V_min(r+s,p-1)`, from `J + M ⊆ J`. -/
theorem safeBM (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd : 0 ≤ d)
    (r s : ℕ) :
    V π M η d r + L π M d s ≤ d + V π M η d (min (r + s) (Nat.card π.ker - 1)) :=
  growth_row (layer_measurable π (safe_measurable hM) r)
    (layer_measurable π (fun g => (hM.closed g).measurableSet) s)
    (layer_measurable π (safe_measurable hM) _)
    (fun _ _ _ _ hs ht => layer_add π hp
      (fun _ _ _ _ ha hb => CoreJiaR7.safe_add hM ha hb) hs ht) hd

theorem C_closed (hM : CoreJiaR7.RelSource M) (i : ℕ) (h : H) :
    IsClosed (layer π M i h) := layer_closed π hM.closed i h


end Rows

/-! ## EXACT: `p e = Σ L_i`, `p j = Σ V_r` -/

section Exact
open scoped ENNReal

/-- A counted fibre has at most `|ker π|` points. -/
theorem card_fiberPts_le (π : G →+ H) (S : G → Set ℝ) (t : ℝ) (h : H) :
    (fiberPts π S t h).card ≤ Nat.card π.ker := by
  rcases (fiberPts π S t h).eq_empty_or_nonempty with he | ⟨g0, hg0⟩
  · simp [he]
  · have hπ0 := (Finset.mem_filter.mp hg0).2.1
    have emb : Function.Injective (fun k : ↥π.ker => g0 + (k : G)) := by
      intro x y hxy
      exact Subtype.ext (add_left_cancel hxy)
    have hsub : fiberPts π S t h ⊆ (Finset.univ : Finset ↥π.ker).map ⟨_, emb⟩ := by
      intro g hg
      have hπ := (Finset.mem_filter.mp hg).2.1
      have hk : g - g0 ∈ π.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hπ, hπ0, sub_self]
      refine Finset.mem_map.mpr ⟨⟨g - g0, hk⟩, Finset.mem_univ _, ?_⟩
      show g0 + (g - g0) = g
      abel
    calc (fiberPts π S t h).card ≤ _ := Finset.card_le_card hsub
      _ = Nat.card π.ker := by
        rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Pointwise counting identity: `Σ_{i<p} 1[n(t,h) ≥ i+1] = n(t,h)`. -/
theorem indicator_sum (π : G →+ H) (S : G → Set ℝ) (h : H) (I : Set ℝ) (t : ℝ) :
    ∑ i ∈ Finset.range (Nat.card π.ker), (layer π S i h ∩ I).indicator (1 : ℝ → ℝ≥0∞) t =
      ∑ g ∈ Finset.univ.filter (fun g => π g = h), (S g ∩ I).indicator (1 : ℝ → ℝ≥0∞) t := by
  by_cases hI : t ∈ I
  · simp only [Set.indicator_apply, Set.mem_inter_iff, hI, and_true, Pi.one_apply]
    rw [Finset.sum_boole, Finset.sum_boole]
    have hc := card_fiberPts_le π S t h
    have e1 : (Finset.range (Nat.card π.ker)).filter (fun i => t ∈ layer π S i h) =
        Finset.range (fiberPts π S t h).card := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      change i < Nat.card π.ker ∧ i + 1 ≤ (fiberPts π S t h).card ↔ _
      omega
    have e2 : (Finset.univ.filter (fun g => π g = h)).filter (fun g => t ∈ S g) =
        fiberPts π S t h := by
      unfold fiberPts
      rw [Finset.filter_filter]
    rw [e1, e2, Finset.card_range]
  · simp [hI]

/-- Fibrewise measure identity on a measurable window `I`. -/
theorem volume_sum_layers (π : G →+ H) {S : G → Set ℝ} (hS : ∀ g, MeasurableSet (S g))
    (h : H) {I : Set ℝ} (hI : MeasurableSet I) :
    ∑ i ∈ Finset.range (Nat.card π.ker), volume (layer π S i h ∩ I) =
      ∑ g ∈ Finset.univ.filter (fun g => π g = h), volume (S g ∩ I) := by
  have hL : ∀ i, MeasurableSet (layer π S i h ∩ I) :=
    fun i => (layer_measurable π hS i h).inter hI
  have hM : ∀ g, MeasurableSet (S g ∩ I) := fun g => (hS g).inter hI
  rw [Finset.sum_congr rfl (fun i _ => (lintegral_indicator_one (μ := volume) (hL i)).symm),
    Finset.sum_congr rfl (fun g _ => (lintegral_indicator_one (μ := volume) (hM g)).symm),
    ← lintegral_finsetSum _ (fun i _ => measurable_one.indicator (hL i)),
    ← lintegral_finsetSum _ (fun g _ => measurable_one.indicator (hM g))]
  congr 1
  funext t
  exact indicator_sum π S h I t

/-- `|G| = |ker π| · |H|` for surjective `π`. -/
theorem card_eq_ker_mul (π : G →+ H) (hπ : Function.Surjective π) :
    Fintype.card G = Nat.card π.ker * Fintype.card H := by
  have h1 : Nat.card G = Nat.card (G ⧸ π.ker) * Nat.card π.ker :=
    π.ker.card_eq_card_quotient_mul_card_addSubgroup
  have h2 : Nat.card (G ⧸ π.ker) = Nat.card H :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := H), h1, h2, mul_comm]

/-- **EXACT.** For any measurable fibre family `S` on `G` and surjective `π`
with kernel of order `p`: `Σ_{i<p} μ_H(C_i(S)^[d]) = p · μ_G(S^[d])`. -/
theorem exact (π : G →+ H) (hπ : Function.Surjective π) {S : G → Set ℝ}
    (hS : ∀ g, MeasurableSet (S g)) (d : ℝ) :
    ∑ i ∈ Finset.range (Nat.card π.ker), prefixMass (layer π S i) d =
      (Nat.card π.ker : ℝ) * prefixMass S d := by
  have hfib : ∀ h : H,
      ∑ i ∈ Finset.range (Nat.card π.ker), (volume (layer π S i h ∩ Icc 0 d)).toReal =
        ∑ g ∈ Finset.univ.filter (fun g => π g = h), (volume (S g ∩ Icc 0 d)).toReal := by
    intro h
    rw [← ENNReal.toReal_sum (fun i _ => CoreJia.intervalMass_finite _ _),
      ← ENNReal.toReal_sum (fun g _ => CoreJia.intervalMass_finite _ _),
      volume_sum_layers π hS h measurableSet_Icc]
  unfold prefixMass intervalMass
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl (fun h _ => hfib h),
    Finset.sum_fiberwise Finset.univ π (fun g => (volume (S g ∩ Icc 0 d)).toReal)]
  have hH : (0 : ℝ) < Fintype.card H := by
    have : Nonempty H := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast Nat.card_pos
  rw [card_eq_ker_mul π hπ]
  push_cast
  field_simp

variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

/-- **EXACT** in round 7 form: `S = Σ_{i<p} (L_i + V_i) = p (e + j)`. -/
theorem exact_S (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M) :
    ∑ i ∈ Finset.range (Nat.card π.ker), (L π M d i + V π M η d i) =
      (Nat.card π.ker : ℝ) * (prefixMass M d + prefixMass (CoreJiaR7.safe M η) d) := by
  rw [Finset.sum_add_distrib, mul_add]
  unfold L V
  rw [exact π hπ (fun g => (hM.closed g).measurableSet),
    exact π hπ (safe_measurable hM)]

end Exact

/-! ## SHORT: the actual safe bottom avoids the short target `(1/p, η_H)` -/

section Short

variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

/-- Point form. If `η = p • g₁` and `η_H = π g₁`, an actual safe bottom point
`(t,h)` forbids `(1/p - t, η_H - h)` in the ordinary counted bottom `C_0`. -/
theorem short_point (hM : CoreJiaR7.RelSource M) (hp0 : 0 < Nat.card π.ker)
    {g₁ : G} (hg₁ : Nat.card π.ker • g₁ = η) {h : H} {t : ℝ}
    (ht : t ∈ layer π (CoreJiaR7.safe M η) 0 h)
    (hs : 1 / (Nat.card π.ker : ℝ) - t ∈ layer π M 0 (π g₁ - h)) : False := by
  obtain ⟨g, hg⟩ := Finset.card_pos.mp
    (show 0 < (fiberPts π (CoreJiaR7.safe M η) t h).card from ht)
  obtain ⟨g', hg'⟩ := Finset.card_pos.mp
    (show 0 < (fiberPts π M (1 / (Nat.card π.ker : ℝ) - t) (π g₁ - h)).card from hs)
  obtain ⟨_, hπg, htg⟩ := Finset.mem_filter.mp hg
  obtain ⟨_, hπg', hsg'⟩ := Finset.mem_filter.mp hg'
  have hk : g + g' - g₁ ∈ π.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_add, hπg, hπg']
    abel
  have hz : Nat.card π.ker • (g + g' - g₁) = 0 := by
    have := congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, hk⟩ : π.ker)))
    simpa using this
  have hlabel : Nat.card π.ker • (g + g') = η := by
    rw [nsmul_sub, sub_eq_zero] at hz
    rw [hz, hg₁]
  have hpR : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp0
  exact CoreJiaR7.short hM hp0 htg hsg'
    (by field_simp; ring) hlabel

/-- Reflection core: if no actual pair from `X` and `Y` meets `(c, η_H)`
and both live in `[0,c]`, then `μ(X) + μ(Y) ≤ c`. -/
theorem reflect_pair {X Y : H → Set ℝ} (hX : ∀ h, MeasurableSet (X h))
    (hY : ∀ h, MeasurableSet (Y h)) {c : ℝ} (hc : 0 ≤ c) (ηH : H)
    (hno : ∀ h a b, a ∈ X h → b ∈ Y (ηH - h) → a ∈ Icc 0 c → b ∈ Icc 0 c →
      a + b = c → False) :
    prefixMass X c + prefixMass Y c ≤ c := by
  by_contra hlt
  push Not at hlt
  have hmem := CoreJia.RealReflection.reflection_of_mass_gt
    (fun h => X h ∩ Icc 0 c) (fun h => Y h ∩ Icc 0 c)
    (fun h => (hX h).inter measurableSet_Icc) (fun h => (hY h).inter measurableSet_Icc)
    (L := 0) (R := c) (t := c) (η := ηH) hc (fun _ => inter_subset_right)
    (fun q x hx => by
      obtain ⟨h0, h1⟩ := hx.2
      constructor <;> linarith)
    (by
      have e1 : CoreJia.RealFiniteGrowth.mass (fun h => X h ∩ Icc 0 c) = prefixMass X c := rfl
      have e2 : CoreJia.RealFiniteGrowth.mass (fun h => Y h ∩ Icc 0 c) = prefixMass Y c := rfl
      rw [e1, e2]; linarith)
  obtain ⟨h, a, ha, b, hb, hab⟩ := Set.mem_iUnion.mp hmem
  exact hno h a b ha.1 hb.1 ha.2 hb.2 hab

/-- **SHORT-REFLECTION**: `V_0 ≤ d - 1/(2p)` whenever `1/p ≤ d`. -/
theorem shortR (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime)
    {g₁ : G} (hg₁ : Nat.card π.ker • g₁ = η) (hd : 1 / (Nat.card π.ker : ℝ) ≤ d) :
    V π M η d 0 ≤ d - 1 / (2 * (Nat.card π.ker : ℝ)) := by
  haveI : Nonempty H := ⟨0⟩
  set c : ℝ := 1 / (Nat.card π.ker : ℝ) with hcdef
  have hpR : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp.pos
  have hc : 0 ≤ c := by positivity
  have hJ : ∀ h, MeasurableSet (layer π (CoreJiaR7.safe M η) 0 h) :=
    layer_measurable π (safe_measurable hM) 0
  have key := reflect_pair hJ hJ hc (π g₁) (fun h a b ha hb _ _ hab => by
    apply short_point hM hp.pos hg₁ ha
    rw [← hcdef, show c - a = b by linarith]
    exact layer_mono_source π (CoreJiaR7.safe_subset M η) 0 _ hb)
  have hinc := CoreJia.prefixMass_increment (layer π (CoreJiaR7.safe M η) 0) hd
  have e : 1 / (2 * (Nat.card π.ker : ℝ)) = c / 2 := by rw [hcdef]; field_simp
  unfold V
  rw [e]
  linarith

/-- **SHORT-HOLES**: `L_0 + V_0 ≤ 2d - 1/p` whenever `1/p ≤ d`.
The dense conductor is not needed: the reflected safe bottom lands in holes
of `C_0` inside `[0,1/p] ⊆ [0,d]`. -/
theorem shortH (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime)
    {g₁ : G} (hg₁ : Nat.card π.ker • g₁ = η) (hd : 1 / (Nat.card π.ker : ℝ) ≤ d) :
    L π M d 0 + V π M η d 0 ≤ 2 * d - 1 / (Nat.card π.ker : ℝ) := by
  haveI : Nonempty H := ⟨0⟩
  set c : ℝ := 1 / (Nat.card π.ker : ℝ) with hcdef
  have hpR : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp.pos
  have hc : 0 ≤ c := by positivity
  have key := reflect_pair (layer_measurable π (safe_measurable hM) 0)
    (layer_measurable π (fun g => (hM.closed g).measurableSet) 0) hc (π g₁)
    (fun h a b ha hb _ _ hab => by
      apply short_point hM hp.pos hg₁ ha
      rw [← hcdef, show c - a = b by linarith]
      exact hb)
  have hincV := CoreJia.prefixMass_increment (layer π (CoreJiaR7.safe M η) 0) hd
  have hincL := CoreJia.prefixMass_increment (layer π M 0) hd
  unfold L V
  linarith


end Short

end CoreJiaR7Counted
end
end

section
-- from `CoreJiaR7DenseRows`
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open scoped Pointwise
open Erdos361.W0Contract

namespace CoreJiaR7Counted
open Classical

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-! ## Basic facts on counted layers -/

theorem layer_anti (π : G →+ H) (S : G → Set ℝ) {i j : ℕ} (hij : i ≤ j) (h : H) :
    layer π S j h ⊆ layer π S i h := fun _ ht =>
  le_trans (show i + 1 ≤ j + 1 by omega) ht

theorem layer_empty_of_ge (π : G →+ H) (S : G → Set ℝ) {i : ℕ} (hi : Nat.card π.ker ≤ i)
    (h : H) : layer π S i h = ∅ := by
  ext t
  simp only [mem_empty_iff_false, iff_false]
  intro ht
  have h1 := card_fiberPts_le π S t h
  have h2 : i + 1 ≤ (fiberPts π S t h).card := ht
  omega

theorem layer_nonneg (π : G →+ H) {S : G → Set ℝ} (hS : ∀ g t, t ∈ S g → 0 ≤ t)
    {i : ℕ} {h : H} {t : ℝ} (ht : t ∈ layer π S i h) : 0 ≤ t := by
  obtain ⟨g, hg⟩ := Finset.card_pos.mp
    (show 0 < (fiberPts π S t h).card from lt_of_lt_of_le (Nat.succ_pos i) ht)
  exact hS g t (Finset.mem_filter.mp hg).2.2

theorem prefixMass_empty_family {X : H → Set ℝ} (hX : ∀ h, X h = ∅) (d : ℝ) :
    prefixMass X d = 0 := by
  unfold prefixMass intervalMass
  simp [hX]

theorem prefixMass_inter_Icc (X : H → Set ℝ) (d : ℝ) :
    prefixMass (fun h => X h ∩ Icc 0 d) d = prefixMass X d := by
  unfold prefixMass intervalMass
  simp only [inter_assoc, inter_self]

/-- `prefixMass X d ≤ prefixMass X x + mass (X ∩ [x,d])`. -/
theorem prefixMass_split (X : H → Set ℝ) (x d : ℝ) :
    prefixMass X d ≤ prefixMass X x + CoreJia.RealFiniteGrowth.mass (fun h => X h ∩ Icc x d) := by
  unfold prefixMass intervalMass CoreJia.RealFiniteGrowth.mass
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h _
  have hsub : X h ∩ Icc 0 d ⊆ (X h ∩ Icc 0 x) ∪ (X h ∩ Icc x d) := by
    intro t ht
    rcases le_total t x with htx | htx
    · exact Or.inl ⟨ht.1, ht.2.1, htx⟩
    · exact Or.inr ⟨ht.1, htx, ht.2.2⟩
  have hf1 : volume (X h ∩ Icc 0 x) ≠ ⊤ := CoreJia.intervalMass_finite _ _
  have hf2 : volume (X h ∩ Icc x d) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by simp)
  rw [← ENNReal.toReal_add hf1 hf2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩)
    ((measure_mono hsub).trans (measure_union_le _ _))

variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

theorem L_zero_of_ge {i : ℕ} (hi : Nat.card π.ker ≤ i) : L π M d i = 0 :=
  prefixMass_empty_family (layer_empty_of_ge π M hi) d

theorem V_zero_of_ge {r : ℕ} (hr : Nat.card π.ker ≤ r) : V π M η d r = 0 :=
  prefixMass_empty_family (layer_empty_of_ge π _ hr) d

theorem L_anti {i j : ℕ} (hij : i ≤ j) : L π M d j ≤ L π M d i :=
  prefixMass_mono_set (layer_anti π M hij) d

theorem V_anti {i j : ℕ} (hij : i ≤ j) : V π M η d j ≤ V π M η d i :=
  prefixMass_mono_set (layer_anti π _ hij) d

/-! ## INCLUSION `A_r ⊆ K_r` -/

theorem card_fiber_le (π : G →+ H) (h : H) :
    (Finset.univ.filter (fun g => π g = h)).card ≤ Nat.card π.ker := by
  rcases (Finset.univ.filter (fun g => π g = h)).eq_empty_or_nonempty with he | ⟨g0, hg0⟩
  · simp [he]
  · have hπ0 := (Finset.mem_filter.mp hg0).2
    have emb : Function.Injective (fun k : ↥π.ker => g0 + (k : G)) := by
      intro x y hxy
      exact Subtype.ext (add_left_cancel hxy)
    have hsub : Finset.univ.filter (fun g => π g = h) ⊆
        (Finset.univ : Finset ↥π.ker).map ⟨_, emb⟩ := by
      intro g hg
      have hπ := (Finset.mem_filter.mp hg).2
      have hk : g - g0 ∈ π.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hπ, hπ0, sub_self]
      refine Finset.mem_map.mpr ⟨⟨g - g0, hk⟩, Finset.mem_univ _, ?_⟩
      show g0 + (g - g0) = g
      abel
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = Nat.card π.ker := by
        rw [Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]

/-- An actual safe count `≥ r+1` at `(t,h)` leaves at most `p-1-r` ordinary
points at the reflected place `(1-t, πη-h)`. -/
theorem inclusion (π : G →+ H) (M : G → Set ℝ) (η : G) {r : ℕ} {h : H} {t : ℝ}
    (ht : t ∈ layer π (CoreJiaR7.safe M η) r h) :
    1 - t ∉ layer π M (Nat.card π.ker - 1 - r) (π η - h) := by
  intro hc
  set F := fiberPts π (CoreJiaR7.safe M η) t h
  set F' := fiberPts π M (1 - t) (π η - h)
  set Fib := Finset.univ.filter (fun g => π g = h)
  have hF : r + 1 ≤ F.card := ht
  have hF' : Nat.card π.ker - 1 - r + 1 ≤ F'.card := hc
  have hFib : Fib.card ≤ Nat.card π.ker := card_fiber_le π h
  have hsub : F ⊆ Fib := fun g hg => by
    obtain ⟨_, hπ, _⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩
  have himg : F'.image (fun g => η - g) ⊆ Fib \ F := by
    intro x hx
    obtain ⟨g'', hg'', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hπ'', hM''⟩ := Finset.mem_filter.mp hg''
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [map_sub, hπ'']
      abel
    · intro hxF
      obtain ⟨_, _, hJ⟩ := Finset.mem_filter.mp hxF
      apply hJ.2
      simpa using hM''
  have hinj : (F'.image (fun g => η - g)).card = F'.card :=
    Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)
  have h1 := Finset.card_le_card himg
  have h2 := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Top case of INCLUSION: an actual top safe point reflects into a hole of `C_0`. -/
theorem top_hole {h : H} {w : ℝ}
    (hw : w ∈ layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h) :
    1 - w ∉ layer π M 0 (π η - h) := by
  have := inclusion π M η hw
  simpa using this

/-! ## The counted dense conductor -/

theorem C0_origin (hM : CoreJiaR7.RelSource M) : (0 : ℝ) ∈ layer π M 0 0 := by
  show 0 + 1 ≤ (fiberPts π M 0 0).card
  exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero π, hM.origin⟩⟩

theorem C0_add (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) :
    ∀ i j s t, s ∈ layer π M 0 i → t ∈ layer π M 0 j → s + t ∈ layer π M 0 (i + j) := by
  intro i j s t hs ht
  have := layer_add π hp hM.additive hs ht
  simpa using this

theorem conductor (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd : 0 < d)
    (hdense : d / 2 < L π M d 0) : ∀ h, Ici (2 * (d - L π M d 0)) ⊆ layer π M 0 h :=
  CoreJia.DenseConductor.ray_of_strict_half_density (layer π M 0) (C0_origin hM)
    (layer_closed π hM.closed 0) (C0_add hM hp) hd hdense

/-- Under the conductor, a top safe point `w` has `1 - w < T`. -/
theorem top_time {T : ℝ} (hcond : ∀ h, Ici T ⊆ layer π M 0 h) {h : H} {w : ℝ}
    (hw : w ∈ layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h) : 1 - w < T := by
  by_contra hn
  push Not at hn
  exact top_hole hw (hcond _ hn)

/-- `V_{p-1} = 0` in the dense window `d ≤ 1/2`. -/
theorem V_top_zero (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) (hdense : d / 2 < L π M d 0) :
    V π M η d (Nat.card π.ker - 1) = 0 := by
  have hcond := conductor hM hp hd hdense
  unfold V
  rw [← prefixMass_inter_Icc]
  apply prefixMass_empty_family
  intro h
  ext t
  constructor
  · rintro ⟨ht, _, htd⟩
    have := top_time (η := η) hcond ht
    exfalso
    linarith
  · intro ht
    exact ht.elim

/-! ## Reflection of a top word: WORD-type bound -/

theorem top_word_bound (hM : CoreJiaR7.RelSource M) {T U : ℝ} (hT : T ≤ d) (hd : 0 ≤ d)
    (hcond : ∀ h, Ici T ⊆ layer π M 0 h) {W : H → Set ℝ} (hWm : ∀ h, MeasurableSet (W h))
    (hWtop : ∀ h, W h ⊆ layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h)
    (hWU : ∀ h, W h ⊆ Icc 0 U) :
    L π M d 0 + CoreJia.RealFiniteGrowth.mass W ≤ d + max 0 (U - 1) := by
  set Lo := min 0 (1 - U) with hLo
  have hLR : Lo ≤ d := (min_le_left _ _).trans hd
  have hwidth : d - Lo = d + max 0 (U - 1) := by
    rcases le_total U 1 with hU | hU
    · rw [hLo, min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [hLo, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  by_contra hlt
  push Not at hlt
  have hmem := CoreJia.RealReflection.reflection_of_mass_gt
    (fun h => layer π M 0 h ∩ Icc 0 d) W
    (fun h => (layer_measurable π (fun g => (hM.closed g).measurableSet) 0 h).inter
      measurableSet_Icc) hWm
    (L := Lo) (R := d) (t := 1) (η := π η) hLR
    (fun h x hx => ⟨(min_le_left _ _).trans hx.2.1, hx.2.2⟩)
    (fun q x hx => by
      have hU := (hWU _ hx).2
      refine ⟨(min_le_right _ _).trans (by linarith), ?_⟩
      have := top_time (η := η) hcond (hWtop _ hx)
      linarith)
    (by
      have e : CoreJia.RealFiniteGrowth.mass (fun h => layer π M 0 h ∩ Icc 0 d) =
          L π M d 0 := rfl
      rw [e]
      linarith)
  obtain ⟨q, a, ha, w, hw, haw⟩ := Set.mem_iUnion.mp hmem
  apply top_hole (hWtop _ hw)
  rw [sub_sub_cancel, show 1 - w = a by linarith]
  exact ha.1

/-! ## Word growth for mixed actual words -/

theorem hadd_MJ (hM : CoreJiaR7.RelSource M) :
    ∀ g g' s u, s ∈ M g → u ∈ CoreJiaR7.safe M η g' → s + u ∈ CoreJiaR7.safe M η (g + g') := by
  intro g g' s u hs hu
  have := CoreJiaR7.safe_add hM hu hs
  rwa [add_comm u s, add_comm g' g] at this

theorem r_le_of_V_pos {r : ℕ} (hV : 0 < V π M η d r) : r ≤ Nat.card π.ker - 1 := by
  by_contra hn
  have : V π M η d r = 0 := V_zero_of_ge (by omega)
  linarith

/-- Growth of the mixed word `A_r + C_{i₁} + ... + C_{iₙ}` into the actual
top-capped safe layer, on the time window `[0,(n+1)d]`. -/
theorem word_growth (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd : 0 ≤ d)
    (r : ℕ) (hV : 0 < V π M η d r) :
    ∀ w : List ℕ, (∀ i ∈ w, 0 < L π M d i) →
      V π M η d r + (w.map (L π M d)).sum ≤
        prefixMass (layer π (CoreJiaR7.safe M η) (min (r + w.sum) (Nat.card π.ker - 1)))
          (((w.length + 1 : ℕ) : ℝ) * d) ∧
      ∃ h t, t ∈ layer π (CoreJiaR7.safe M η) (min (r + w.sum) (Nat.card π.ker - 1)) h ∧
        t ∈ Icc 0 (((w.length + 1 : ℕ) : ℝ) * d) := by
  intro w
  induction w with
  | nil =>
    intro _
    have hr := r_le_of_V_pos hV
    simp only [List.map_nil, List.sum_nil, add_zero, List.length_nil, zero_add,
      Nat.cast_one, one_mul, min_eq_left hr]
    refine ⟨le_rfl, ?_⟩
    obtain ⟨h, t, ht, htd⟩ := exists_point_of_pos hV
    exact ⟨h, t, ht, htd⟩
  | cons i w ih =>
    intro hw
    have hi : 0 < L π M d i := hw i (by simp)
    obtain ⟨ihm, h1, t1, ht1, ht1d⟩ := ih (fun j hj => hw j (by simp [hj]))
    obtain ⟨h0, s0, hs0, hs0d⟩ := exists_point_of_pos hi
    set c := min (r + w.sum) (Nat.card π.ker - 1)
    set n : ℝ := ((w.length + 1 : ℕ) : ℝ)
    have hcap : min (i + c) (Nat.card π.ker - 1) =
        min (r + (i :: w).sum) (Nat.card π.ker - 1) := by
      simp only [List.sum_cons, c]
      omega
    have hlen : (((i :: w).length + 1 : ℕ) : ℝ) * d = d + n * d := by
      simp only [List.length_cons, n]
      push_cast
      ring
    have hg := CoreJia.RealFiniteGrowth.bounded_growth
      (fun h => layer π M i h ∩ Icc 0 d)
      (fun h => layer π (CoreJiaR7.safe M η) c h ∩ Icc 0 (n * d))
      (fun h => layer π (CoreJiaR7.safe M η) (min (i + c) (Nat.card π.ker - 1)) h ∩
        Icc 0 (d + n * d))
      (fun h => (layer_measurable π (fun g => (hM.closed g).measurableSet) i h).inter
        measurableSet_Icc)
      (fun h => (layer_measurable π (safe_measurable hM) c h).inter measurableSet_Icc)
      (fun h => (layer_measurable π (safe_measurable hM) _ h).inter measurableSet_Icc)
      (fun _ => inter_subset_right) (fun _ => inter_subset_right) (fun _ => inter_subset_right)
      (g := h0) (h := h1) ⟨hs0, hs0d⟩ ⟨ht1, ht1d⟩
      (fun a b z u hz hu => ⟨layer_add π hp (hadd_MJ hM) hz.1 hu.1,
        by constructor <;> linarith [hz.2.1, hz.2.2, hu.2.1, hu.2.2]⟩)
    have e1 : CoreJia.RealFiniteGrowth.mass (fun h => layer π M i h ∩ Icc 0 d) =
        L π M d i := rfl
    have e2 : CoreJia.RealFiniteGrowth.mass
        (fun h => layer π (CoreJiaR7.safe M η) c h ∩ Icc 0 (n * d)) =
        prefixMass (layer π (CoreJiaR7.safe M η) c) (n * d) := rfl
    have e3 : CoreJia.RealFiniteGrowth.mass
        (fun h => layer π (CoreJiaR7.safe M η) (min (i + c) (Nat.card π.ker - 1)) h ∩
          Icc 0 (d + n * d)) =
        prefixMass (layer π (CoreJiaR7.safe M η) (min (i + c) (Nat.card π.ker - 1)))
          (d + n * d) := rfl
    rw [e1, e2, e3] at hg
    rw [← hcap, hlen]
    refine ⟨?_, h0 + h1, s0 + t1, layer_add π hp (hadd_MJ hM) hs0 ht1, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      linarith
    · constructor <;> linarith [hs0d.1, hs0d.2, ht1d.1, ht1d.2]

/-- **WORD**: every actual mixed word reaching the top grade obeys
`b + V_r + Σ L_i ≤ d + max 0 ((n+1)d - 1)`. -/
theorem word_row (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd0 : 0 < d)
    (hdense : d / 2 < L π M d 0) {r : ℕ} (hV : 0 < V π M η d r) (w : List ℕ)
    (hw : ∀ i ∈ w, 0 < L π M d i) (htop : Nat.card π.ker - 1 ≤ r + w.sum) :
    L π M d 0 + (V π M η d r + (w.map (L π M d)).sum) ≤
      d + max 0 (((w.length + 1 : ℕ) : ℝ) * d - 1) := by
  obtain ⟨hg, _⟩ := word_growth hM hp hd0.le r hV w hw
  rw [min_eq_right htop] at hg
  have hcond := conductor hM hp hd0 hdense
  have hb := top_word_bound (η := η) hM (T := 2 * (d - L π M d 0))
    (U := ((w.length + 1 : ℕ) : ℝ) * d) (by linarith) hd0.le hcond
    (W := fun h => layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h ∩
      Icc 0 (((w.length + 1 : ℕ) : ℝ) * d))
    (fun h => (layer_measurable π (safe_measurable hM) _ h).inter measurableSet_Icc)
    (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  have e : CoreJia.RealFiniteGrowth.mass (fun h => layer π (CoreJiaR7.safe M η)
      (Nat.card π.ker - 1) h ∩ Icc 0 (((w.length + 1 : ℕ) : ℝ) * d)) =
      prefixMass (layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1))
        (((w.length + 1 : ℕ) : ℝ) * d) := rfl
  rw [e] at hb
  linarith

/-! ## PAIR -/

/-- Half-hole bound: before a reflected top safe point, `C_0` has at most half the mass. -/
theorem half_hole (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) {w : ℝ} {h0 : H}
    (hw : w ∈ layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h0) (hw1 : w ≤ 1) :
    L π M (1 - w) 0 + L π M (1 - w) 0 ≤ 1 - w := by
  have hC0m := layer_measurable π (fun g => (hM.closed g).measurableSet) 0
  exact reflect_pair hC0m hC0m (by linarith) (π η - h0)
    (fun h a b ha hb _ _ hab => by
      have hab' := C0_add hM hp _ _ _ _ ha hb
      have e : h + (π η - h0 - h) = π η - h0 := by abel
      rw [e, hab] at hab'
      exact top_hole hw hab')

/-- Window bound after a reflected top safe point `w`. -/
theorem top_window_bound (hM : CoreJiaR7.RelSource M) {T : ℝ} (hT : T ≤ d)
    (hcond : ∀ h, Ici T ⊆ layer π M 0 h) {w : ℝ} (hwd : 1 - w ≤ d) :
    L π M d 0 - L π M (1 - w) 0 +
      prefixMass (layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1)) w ≤ d - (1 - w) := by
  have hsplit := prefixMass_split (layer π M 0) (1 - w) d
  have hA : ∀ h, MeasurableSet (layer π M 0 h ∩ Icc (1 - w) d) := fun h =>
    (layer_measurable π (fun g => (hM.closed g).measurableSet) 0 h).inter measurableSet_Icc
  have hB : ∀ h, MeasurableSet (layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h ∩
      Icc 0 w) := fun h =>
    (layer_measurable π (safe_measurable hM) _ h).inter measurableSet_Icc
  have key : CoreJia.RealFiniteGrowth.mass (fun h => layer π M 0 h ∩ Icc (1 - w) d) +
      prefixMass (layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1)) w ≤ d - (1 - w) := by
    by_contra hlt
    push Not at hlt
    have hmem := CoreJia.RealReflection.reflection_of_mass_gt
      (fun h => layer π M 0 h ∩ Icc (1 - w) d)
      (fun h => layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h ∩ Icc 0 w) hA hB
      (L := 1 - w) (R := d) (t := 1) (η := π η) hwd (fun _ => inter_subset_right)
      (fun q x hx => by
        refine ⟨by linarith [hx.2.2], ?_⟩
        have := top_time (η := η) hcond hx.1
        linarith)
      hlt
    obtain ⟨q, a, ha, u, hu, hau⟩ := Set.mem_iUnion.mp hmem
    apply top_hole hu.1
    rw [sub_sub_cancel, show 1 - u = a by linarith]
    exact ha.1
  unfold L
  unfold L at hsplit
  linarith

/-- A point near the top of a positive-mass family. -/
theorem near_top {X : H → Set ℝ} (hpos : 0 < prefixMass X d) (hd : 0 ≤ d) {ε : ℝ}
    (hε : 0 < ε) : ∃ h a, a ∈ X h ∧ a ∈ Icc 0 d ∧ prefixMass X d ≤ prefixMass X a + ε := by
  set S : Set ℝ := {a | ∃ h, a ∈ X h ∧ a ∈ Icc 0 d}
  obtain ⟨h1, a1, ha1, ha1d⟩ := exists_point_of_pos hpos
  have hne : S.Nonempty := ⟨a1, h1, ha1, ha1d⟩
  have hbdd : BddAbove S := ⟨d, fun a ⟨_, _, ha⟩ => ha.2⟩
  obtain ⟨a, ⟨h, ha, had⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
  refine ⟨h, a, ha, had, ?_⟩
  have hsplit := prefixMass_split X a d
  have htop : CoreJia.RealFiniteGrowth.mass (fun h => X h ∩ Icc a d) ≤ sSup S - a := by
    have has : a ≤ sSup S := le_csSup hbdd ⟨h, ha, had⟩
    unfold CoreJia.RealFiniteGrowth.mass
    have hc : (0 : ℝ) < Fintype.card H := by
      have : Nonempty H := ⟨0⟩
      exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hc]
    calc ∑ q, (volume (X q ∩ Icc a d)).toReal ≤ ∑ _q : H, (sSup S - a) := by
          apply Finset.sum_le_sum
          intro q _
          have hsub : X q ∩ Icc a d ⊆ Icc a (sSup S) := fun x hx =>
            ⟨hx.2.1, le_csSup hbdd ⟨q, hx.1, le_trans (le_trans had.1 hx.2.1) le_rfl, hx.2.2⟩⟩
          calc (volume (X q ∩ Icc a d)).toReal ≤ (volume (Icc a (sSup S))).toReal :=
                ENNReal.toReal_mono (by simp) (measure_mono hsub)
            _ = sSup S - a := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      _ = (sSup S - a) * Fintype.card H := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  linarith

/-- **PAIR**: `r + s ≥ p-1`, actual positive `V_r`, `L_s` ⟹ `V_r + L_s + b ≤ 2d - 1/2`. -/
theorem pair_row (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd0 : 0 < d)
    (hd2 : d ≤ 1 / 2) (hdense : d / 2 < L π M d 0) {r s : ℕ} (hV : 0 < V π M η d r)
    (hL : 0 < L π M d s) (htop : Nat.card π.ker - 1 ≤ r + s) :
    V π M η d r + L π M d s + L π M d 0 ≤ 2 * d - 1 / 2 := by
  have hcond := conductor hM hp hd0 hdense
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ha0, a, ha, had, hVa⟩ := near_top hV hd0.le (half_pos hε)
  obtain ⟨hu0, u, hu, hud, hLu⟩ := near_top hL hd0.le (half_pos hε)
  have hw : a + u ∈ layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) (ha0 + hu0) := by
    have := layer_add π hp (fun g g' s t hs ht => CoreJiaR7.safe_add hM hs ht) ha hu
    rwa [min_eq_right htop] at this
  have hg := CoreJia.RealFiniteGrowth.bounded_growth
    (fun h => layer π (CoreJiaR7.safe M η) r h ∩ Icc 0 a)
    (fun h => layer π M s h ∩ Icc 0 u)
    (fun h => layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1) h ∩ Icc 0 (a + u))
    (fun h => (layer_measurable π (safe_measurable hM) r h).inter measurableSet_Icc)
    (fun h => (layer_measurable π (fun g => (hM.closed g).measurableSet) s h).inter
      measurableSet_Icc)
    (fun h => (layer_measurable π (safe_measurable hM) _ h).inter measurableSet_Icc)
    (fun _ => inter_subset_right) (fun _ => inter_subset_right) (fun _ => inter_subset_right)
    (g := ha0) (h := hu0) ⟨ha, had.1, le_rfl⟩ ⟨hu, hud.1, le_rfl⟩
    (fun i j z v hz hv => ⟨by
        have := layer_add π hp (fun g g' s t hs ht => CoreJiaR7.safe_add hM hs ht) hz.1 hv.1
        rwa [min_eq_right htop] at this,
      by constructor <;> linarith [hz.2.1, hz.2.2, hv.2.1, hv.2.2]⟩)
  have e1 : CoreJia.RealFiniteGrowth.mass
      (fun h => layer π (CoreJiaR7.safe M η) r h ∩ Icc 0 a) = V π M η a r := rfl
  have e2 : CoreJia.RealFiniteGrowth.mass (fun h => layer π M s h ∩ Icc 0 u) =
      L π M u s := rfl
  have e3 : CoreJia.RealFiniteGrowth.mass (fun h => layer π (CoreJiaR7.safe M η)
      (Nat.card π.ker - 1) h ∩ Icc 0 (a + u)) =
      prefixMass (layer π (CoreJiaR7.safe M η) (Nat.card π.ker - 1)) (a + u) := rfl
  rw [e1, e2, e3] at hg
  have hxT := top_time (η := η) hcond hw
  have hhalf := half_hole (η := η) hM hp hw (by linarith [had.2, hud.2])
  have hwin := top_window_bound (η := η) (d := d) hM (T := 2 * (d - L π M d 0))
    (by linarith) hcond (w := a + u) (by linarith)
  have hVa' : V π M η d r ≤ V π M η a r + ε / 2 := hVa
  have hLu' : L π M d s ≤ L π M u s + ε / 2 := hLu
  linarith [had.2, hud.2]

/-! ## Moving ordinary sources, scaling, reflection above `1/2`, B5 -/

/-- The full-target B5 ordinary envelope. -/
def B5 (v : ℝ) : ℝ := max (v / 5) (max ((2 * v - 1 / 4) / 5) (v - 1 / 3))

/-- **Old input, kept as a named hypothesis.** Full-target B5 ordinary upper
bound on `H` (round 7 upstream `B5_ORDINARY_UPPER_ASSEMBLY`; also the content of
`R7Obligations.active5`). Not proved in Lean. -/
def B5Cap (H : Type*) [AddCommGroup H] [Fintype H] : Prop :=
  ∀ (β : H) (v : ℝ), 0 < v → v ≤ 1 / 2 → Erdos361.Final.ordinarySup β v ≤ B5 v

/-- An ordinary source avoiding the moving target `(τ, β)`. -/
structure Moving (N : H → Set ℝ) (τ : ℝ) (β : H) : Prop where
  nonneg : ∀ h t, t ∈ N h → 0 ≤ t
  closed : ∀ h, IsClosed (N h)
  origin : (0 : ℝ) ∈ N 0
  additive : ∀ g h s t, s ∈ N g → t ∈ N h → s + t ∈ N (g + h)
  avoids : τ ∉ N β

theorem Moving.scaled {N : H → Set ℝ} {τ : ℝ} {β : H} (hN : Moving N τ β) (hτ : 0 < τ) :
    Erdos361.Final.TargetAdmissible (fun h => (fun x => τ * x) ⁻¹' N h) β where
  nonnegative := fun h x hx => (mul_nonneg_iff_of_pos_left hτ).mp (hN.nonneg h _ hx)
  closed := fun h => (hN.closed h).preimage (continuous_const.mul continuous_id)
  origin := by simpa using hN.origin
  additive := fun g h s t hs ht => by
    show τ * (s + t) ∈ N (g + h)
    rw [mul_add]
    exact hN.additive g h _ _ hs ht
  avoids := by simpa using hN.avoids

theorem prefixMass_scaled (N : H → Set ℝ) {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    prefixMass (fun h => (fun x => τ * x) ⁻¹' N h) (u / τ) = prefixMass N u / τ := by
  unfold prefixMass intervalMass
  have hfib : ∀ h, (volume ((fun x => τ * x) ⁻¹' N h ∩ Icc 0 (u / τ))).toReal =
      (volume (N h ∩ Icc 0 u)).toReal / τ := by
    intro h
    have hset : (fun x => τ * x) ⁻¹' N h ∩ Icc 0 (u / τ) =
        (fun x => τ * x) ⁻¹' (N h ∩ Icc 0 u) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Icc]
      constructor
      · rintro ⟨hx, h0, h1⟩
        rw [le_div_iff₀ hτ] at h1
        exact ⟨hx, mul_nonneg hτ.le h0, by linarith⟩
      · rintro ⟨hx, h0, h1⟩
        refine ⟨hx, (mul_nonneg_iff_of_pos_left hτ).mp h0, ?_⟩
        rw [le_div_iff₀ hτ]
        linarith
    rw [hset, Real.volume_preimage_mul_left hτ.ne', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hτ), inv_mul_eq_div]
  rw [Finset.sum_congr rfl (fun h _ => hfib h), ← Finset.sum_div, div_right_comm]

theorem Moving.le_ordinary {N : H → Set ℝ} {τ : ℝ} {β : H} (hN : Moving N τ β) (hτ : 0 < τ)
    {u : ℝ} (hu : 0 ≤ u) : prefixMass N u ≤ τ * Erdos361.Final.ordinarySup β (u / τ) := by
  have h1 : prefixMass (fun h => (fun x => τ * x) ⁻¹' N h) (u / τ) ≤
      Erdos361.Final.ordinarySup β (u / τ) :=
    le_csSup (Erdos361.Final.ordinaryValues_bdd β (by positivity))
      (Or.inr ⟨_, hN.scaled hτ, rfl⟩)
  rw [prefixMass_scaled N hτ, div_le_iff₀ hτ] at h1
  linarith

/-- Reflection inside an ordinary source above `1/2`. -/
theorem admissible_reflect {Ω : H → Set ℝ} {β : H} (hΩ : Erdos361.Final.TargetAdmissible Ω β)
    {v : ℝ} (hv : 1 / 2 ≤ v) : prefixMass Ω v ≤ prefixMass Ω (1 - v) + (v - 1 / 2) := by
  have hsplit := prefixMass_split Ω (1 - v) v
  have hm : ∀ h, MeasurableSet (Ω h ∩ Icc (1 - v) v) := fun h =>
    (hΩ.closed h).measurableSet.inter measurableSet_Icc
  have key : CoreJia.RealFiniteGrowth.mass (fun h => Ω h ∩ Icc (1 - v) v) ≤ v - 1 / 2 := by
    by_contra hlt
    push Not at hlt
    have hmem := CoreJia.RealReflection.reflection_of_mass_gt
      (fun h => Ω h ∩ Icc (1 - v) v) (fun h => Ω h ∩ Icc (1 - v) v) hm hm
      (L := 1 - v) (R := v) (t := 1) (η := β) (by linarith) (fun _ => inter_subset_right)
      (fun q x hx => ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩) (by linarith)
    obtain ⟨q, a, ha, b, hb, hab⟩ := Set.mem_iUnion.mp hmem
    have := hΩ.additive _ _ _ _ ha.1 hb.1
    have hab' : a + b = 1 := hab
    rw [hab', show q + (β - q) = β by abel] at this
    exact hΩ.avoids this
  linarith

theorem tau_B5 {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    τ * B5 (x / τ) = max (x / 5) (max ((2 * x - τ / 4) / 5) (x - τ / 3)) := by
  unfold B5
  rw [mul_max_of_nonneg _ _ hτ.le, mul_max_of_nonneg _ _ hτ.le]
  have e1 : τ * (x / τ / 5) = x / 5 := by field_simp
  have e2 : τ * ((2 * (x / τ) - 1 / 4) / 5) = (2 * x - τ / 4) / 5 := by field_simp
  have e3 : τ * (x / τ - 1 / 3) = x - τ / 3 := by field_simp
  rw [e1, e2, e3]

theorem Moving.bound_low {N : H → Set ℝ} {τ : ℝ} {β : H} (hN : Moving N τ β) (B5c : B5Cap H)
    (hτ : 0 < τ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ τ / 2) :
    prefixMass N u ≤ max (u / 5) (max ((2 * u - τ / 4) / 5) (u - τ / 3)) := by
  have h1 := hN.le_ordinary hτ hu0.le
  have hv0 : 0 < u / τ := by positivity
  have hv1 : u / τ ≤ 1 / 2 := by rw [div_le_iff₀ hτ]; linarith
  have h2 := mul_le_mul_of_nonneg_left (B5c β _ hv0 hv1) hτ.le
  rw [tau_B5 hτ] at h2
  linarith

theorem Moving.bound_high {N : H → Set ℝ} {τ : ℝ} {β : H} (hN : Moving N τ β) (B5c : B5Cap H)
    (hτ : 0 < τ) {u : ℝ} (hu1 : τ / 2 ≤ u) (hu2 : u < τ) :
    prefixMass N u ≤
      max ((τ - u) / 5) (max ((2 * (τ - u) - τ / 4) / 5) ((τ - u) - τ / 3)) + u - τ / 2 := by
  have hadm := hN.scaled hτ
  have hv1 : 1 / 2 ≤ u / τ := by rw [le_div_iff₀ hτ]; linarith
  have hrefl := admissible_reflect hadm hv1
  have hlt1 : u / τ < 1 := (div_lt_one hτ).mpr hu2
  have hw0 : 0 < 1 - u / τ := by linarith
  have hw1 : 1 - u / τ ≤ 1 / 2 := by linarith
  have hord : prefixMass (fun h => (fun x => τ * x) ⁻¹' N h) (1 - u / τ) ≤
      Erdos361.Final.ordinarySup β (1 - u / τ) :=
    le_csSup (Erdos361.Final.ordinaryValues_bdd β hw0.le) (Or.inr ⟨_, hadm, rfl⟩)
  have hB := B5c β _ hw0 hw1
  have hsc := prefixMass_scaled N hτ u
  have e : 1 - u / τ = (τ - u) / τ := by field_simp
  have hT := tau_B5 hτ (τ - u)
  rw [← e] at hT
  have h1 : prefixMass N u = τ * prefixMass (fun h => (fun x => τ * x) ⁻¹' N h) (u / τ) := by
    rw [hsc]
    field_simp
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left
    (hrefl.trans (add_le_add_left (hord.trans hB) _)) hτ.le
  have e2 : τ * (B5 (1 - u / τ) + (u / τ - 1 / 2)) = τ * B5 (1 - u / τ) + u - τ / 2 := by
    field_simp; ring
  linarith

/-! ## HALF -/

/-- `{0}` at label `0`, empty elsewhere. -/
def zeroPiece (h : H) : Set ℝ := if h = 0 then {0} else ∅

theorem mem_zeroPiece {h : H} {x : ℝ} : x ∈ zeroPiece h ↔ h = 0 ∧ x = 0 := by
  unfold zeroPiece
  split_ifs with hh <;> simp [hh]

theorem zeroPiece_closed (h : H) : IsClosed (zeroPiece h) := by
  unfold zeroPiece
  split_ifs
  exacts [isClosed_singleton, isClosed_empty]

/-- The two-word moving source of HALF. -/
def halfSource (π : G →+ H) (M : G → Set ℝ) (s c : ℕ) (d : ℝ) (h : H) : Set ℝ :=
  zeroPiece h ∪ (layer π M s h ∩ Icc 0 d) ∪ layer π M c h


/-! ## CUT -/

/-- The truncated `k`-word moving source of CUT. -/
def cutSource (π : G →+ H) (M : G → Set ℝ) (s k c : ℕ) (u : ℝ) (h : H) : Set ℝ :=
  zeroPiece h ∪
    (⋃ j ∈ Finset.Icc 1 (k - 1),
      layer π M (min (j * s) (Nat.card π.ker - 1)) h ∩ Icc 0 ((j : ℝ) * u)) ∪
    layer π M c h

theorem near_bottom {X : H → Set ℝ} (hpos : 0 < prefixMass X d) (hd : 0 ≤ d) {ε : ℝ}
    (hε : 0 < ε) : ∃ h t, t ∈ X h ∧ 0 ≤ t ∧ t ≤ d ∧ t ≤ d - prefixMass X d + ε := by
  haveI : Nonempty H := ⟨0⟩
  have hle := prefixMass_le_self X hd
  by_cases hcase : d ≤ d - prefixMass X d + ε
  · obtain ⟨h, t, ht, ht0, htd⟩ := exists_point_of_pos hpos
    exact ⟨h, t, ht, ht0, htd, htd.trans hcase⟩
  · push Not at hcase
    have hinc := CoreJia.prefixMass_increment X hcase.le
    have hpos' : 0 < prefixMass X (d - prefixMass X d + ε) := by linarith
    obtain ⟨h, t, ht, ht0, htx⟩ := exists_point_of_pos hpos'
    exact ⟨h, t, ht, ht0, by linarith, htx⟩

theorem limit_le {A κ c X : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (h : ∀ u, 0 < u → u < c → X ≤ A - κ * u) : X ≤ A - κ * c := by
  by_contra hlt
  push Not at hlt
  set g := X - (A - κ * c) with hg
  have hg0 : 0 < g := by linarith
  set u := max (c / 2) (c - g / (2 * κ))
  have hu0 : 0 < u := lt_of_lt_of_le (half_pos hc) (le_max_left _ _)
  have hq : 0 < g / (2 * κ) := by positivity
  have huc : u < c := max_lt (by linarith) (by linarith)
  have hX := h u hu0 huc
  have hu2 : c - g / (2 * κ) ≤ u := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_left hu2 hκ.le
  have e : κ * (c - g / (2 * κ)) = κ * c - g / 2 := by field_simp
  linarith

/-- One truncated source: `k L_s ≤ k d - (k-1) u` for admissible `u`. -/
theorem cut_source_bound (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime)
    (B5c : B5Cap H) {r s k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    (htop : Nat.card π.ker - 1 ≤ r + k * s) {h0 : H} {t : ℝ}
    (ht : t ∈ layer π (CoreJiaR7.safe M η) r h0) {u : ℝ} (hu0 : 0 < u) (hud : u ≤ d)
    (hku : ((k : ℝ) - 1) * u < 1 - t) :
    (k : ℝ) * L π M d s ≤ k * d - ((k : ℝ) - 1) * u := by
  set τ := 1 - t with hτdef
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hτ : 0 < τ := by nlinarith
  set c := Nat.card π.ker - 1 - r
  set m := Nat.card π.ker - 1
  have hN : Moving (cutSource π M s k c u) τ (π η - h0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h x hx
      rcases hx with (hx0 | hxP) | hxC
      · exact le_of_eq (mem_zeroPiece.mp hx0).2.symm
      · obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp hxP
        exact hj.2.1
      · exact layer_nonneg π hM.nonneg hxC
    · intro h
      exact ((zeroPiece_closed h).union (isClosed_biUnion_finset fun j _ =>
        (layer_closed π hM.closed _ h).inter isClosed_Icc)).union (layer_closed π hM.closed c h)
    · exact Or.inl (Or.inl (mem_zeroPiece.mpr ⟨rfl, rfl⟩))
    · intro g g' x y hx hy
      rcases hx with (hx0 | hxP) | hxC
      · obtain ⟨rfl, rfl⟩ := mem_zeroPiece.mp hx0
        simpa using hy
      rcases hy with (hy0 | hyP) | hyC
      · obtain ⟨rfl, rfl⟩ := mem_zeroPiece.mp hy0
        rw [add_zero, add_zero]
        exact Or.inl (Or.inr hxP)
      · obtain ⟨j1, hj1, hx1⟩ := mem_iUnion₂.mp hxP
        obtain ⟨j2, hj2, hy2⟩ := mem_iUnion₂.mp hyP
        rw [Finset.mem_Icc] at hj1 hj2
        have hsum := layer_add π hp hM.additive hx1.1 hy2.1
        have hjs : (j1 + j2) * s = j1 * s + j2 * s := Nat.add_mul _ _ _
        by_cases hjk : j1 + j2 ≤ k - 1
        · refine Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j1 + j2, Finset.mem_Icc.mpr ⟨by omega, hjk⟩,
            ?_, ?_⟩))
          · have hidx : min (min (j1 * s) m + min (j2 * s) m) m = min ((j1 + j2) * s) m := by
              rw [hjs]
              omega
            rwa [hidx] at hsum
          · push_cast
            constructor <;> nlinarith [hx1.2.1, hx1.2.2, hy2.2.1, hy2.2.2]
        · refine Or.inr (layer_anti π M ?_ _ hsum)
          have hks : k * s ≤ (j1 + j2) * s := Nat.mul_le_mul_right s (by omega)
          omega
      · obtain ⟨j1, hj1, hx1⟩ := mem_iUnion₂.mp hxP
        exact Or.inr (layer_anti π M (by omega) _ (layer_add π hp hM.additive hx1.1 hyC))
      rcases hy with (hy0 | hyP) | hyC
      · obtain ⟨rfl, rfl⟩ := mem_zeroPiece.mp hy0
        rw [add_zero, add_zero]
        exact Or.inr hxC
      · obtain ⟨j2, hj2, hy2⟩ := mem_iUnion₂.mp hyP
        exact Or.inr (layer_anti π M (by omega) _ (layer_add π hp hM.additive hxC hy2.1))
      · exact Or.inr (layer_anti π M (by omega) _ (layer_add π hp hM.additive hxC hyC))
    · rintro ((hx0 | hxP) | hxC)
      · have := (mem_zeroPiece.mp hx0).2
        linarith
      · obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hxP
        rw [Finset.mem_Icc] at hj
        have hjk : (j : ℝ) ≤ (k : ℝ) - 1 := by
          have : j ≤ k - 1 := hj.2
          have h' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]
            simp
          rw [← h']
          exact_mod_cast this
        have := hjx.2.2
        nlinarith
      · exact inclusion π M η ht hxC
  have hinc := CoreJia.prefixMass_increment (layer π M s) hud
  have hLu : prefixMass (layer π M s) u ≤ prefixMass (cutSource π M s k c u) u := by
    rw [← prefixMass_inter_Icc]
    refine prefixMass_mono_set (X := fun h => layer π M s h ∩ Icc 0 u)
      (Y := cutSource π M s k c u) (fun h x hx => ?_) u
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      layer_anti π M (by simp) h hx.1, by simpa using hx.2⟩))
  have hu2 : u ≤ τ / 2 := by nlinarith
  have hb := hN.bound_low B5c hτ hu0 hu2
  have hku' : ((k : ℝ) - 1) * u < τ := hku
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hm : (k : ℝ) * max (u / 5) (max ((2 * u - τ / 4) / 5) (u - τ / 3)) ≤ u := by
    rw [mul_max_of_nonneg _ _ hk0, mul_max_of_nonneg _ _ hk0]
    interval_cases k <;> simp only [Nat.cast_ofNat] at hku' ⊢ <;>
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hchain : prefixMass (layer π M s) d ≤
      max (u / 5) (max ((2 * u - τ / 4) / 5) (u - τ / 3)) + (d - u) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hchain hk0
  rw [mul_add, mul_sub] at hmul
  show (k : ℝ) * prefixMass (layer π M s) d ≤ _
  linarith


/-! ## `U_{H,β}(d) ≥ 1/10` on `[2/5, 1/2]` -/

/-- `{0} ∪ ⋃_{j≤5} [j a, j b] ∪ [6a, ∞)` with `a = 1/6 + δ`, `b = 1/5 - δ`. -/
def tenthSource (δ : ℝ) : Set ℝ :=
  {0} ∪ (⋃ j ∈ Finset.Icc (1 : ℕ) 5, Icc ((j : ℝ) * (1 / 6 + δ)) ((j : ℝ) * (1 / 5 - δ))) ∪
    Ici (6 * (1 / 6 + δ))

theorem tenth_admissible (β : H) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) :
    Erdos361.Final.TargetAdmissible (fun _ : H => tenthSource δ) β := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ x hx
    rcases hx with (hx0 | hxP) | hxI
    · rw [mem_singleton_iff.mp hx0]
    · obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hxP
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [hjx.1]
    · have := mem_Ici.mp hxI
      linarith
  · intro _
    exact (isClosed_singleton.union (isClosed_biUnion_finset fun j _ => isClosed_Icc)).union
      isClosed_Ici
  · exact Or.inl (Or.inl rfl)
  · intro _ _ x y hx hy
    have hxn : 0 ≤ x := by
      rcases hx with (hx0 | hxP) | hxI
      · rw [mem_singleton_iff.mp hx0]
      · obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hxP
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith [hjx.1]
      · have := mem_Ici.mp hxI; linarith
    have hyn : 0 ≤ y := by
      rcases hy with (hy0 | hyP) | hyI
      · rw [mem_singleton_iff.mp hy0]
      · obtain ⟨j, hj, hjy⟩ := mem_iUnion₂.mp hyP
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith [hjy.1]
      · have := mem_Ici.mp hyI; linarith
    rcases hx with (hx0 | hxP) | hxI
    · rw [mem_singleton_iff.mp hx0, zero_add]
      exact hy
    rcases hy with (hy0 | hyP) | hyI
    · rw [mem_singleton_iff.mp hy0, add_zero]
      exact Or.inl (Or.inr hxP)
    · obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp hxP
      obtain ⟨j, hj, hjy⟩ := mem_iUnion₂.mp hyP
      rw [Finset.mem_Icc] at hi hj
      by_cases hij : i + j ≤ 5
      · refine Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i + j, Finset.mem_Icc.mpr ⟨by omega, hij⟩, ?_⟩))
        push_cast
        constructor <;> nlinarith [hix.1, hix.2, hjy.1, hjy.2]
      · refine Or.inr (mem_Ici.mpr ?_)
        have h6 : (6 : ℝ) ≤ (i : ℝ) + j := by exact_mod_cast (by omega : 6 ≤ i + j)
        nlinarith [hix.1, hjy.1]
    · have := mem_Ici.mp hyI
      exact Or.inr (mem_Ici.mpr (by linarith))
    · have := mem_Ici.mp hxI
      exact Or.inr (mem_Ici.mpr (by linarith))
  · rintro ((h1 | hP) | hI)
    · norm_num at h1
    · obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hP
      rw [Finset.mem_Icc] at hj
      have h5 : (j : ℝ) ≤ 5 := by exact_mod_cast hj.2
      nlinarith [hjx.2]
    · have := mem_Ici.mp hI
      linarith

theorem tenth_mass {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) (hd1 : 2 / 5 ≤ d) :
    1 / 10 - 6 * δ ≤ intervalMass (tenthSource δ) d := by
  set a := 1 / 6 + δ with ha
  set b := 1 / 5 - δ with hb
  have hsub : Icc a b ∪ Icc (2 * a) (2 * b) ⊆ tenthSource δ ∩ Icc 0 d := by
    rintro x (hx | hx)
    · refine ⟨Or.inl (Or.inr (mem_iUnion₂.mpr ⟨1, by simp, by simp only [Nat.cast_one, one_mul]; exact hx⟩)), ?_, ?_⟩ <;>
        linarith [hx.1, hx.2]
    · refine ⟨Or.inl (Or.inr (mem_iUnion₂.mpr ⟨2, by simp, ?_⟩)), ?_, ?_⟩
      · push_cast
        exact hx
      all_goals linarith [hx.1, hx.2]
  have hdisj : Disjoint (Icc a b) (Icc (2 * a) (2 * b)) :=
    Set.disjoint_left.mpr fun x hx hx' => by linarith [hx.2, hx'.1]
  have hvol : volume (Icc a b ∪ Icc (2 * a) (2 * b)) =
      ENNReal.ofReal (b - a) + ENNReal.ofReal (2 * b - 2 * a) := by
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
  unfold intervalMass
  have hle := measure_mono (μ := volume) hsub
  rw [hvol] at hle
  have hfin : volume (tenthSource δ ∩ Icc 0 d) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by simp)
  have := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at this
  linarith

theorem prefixMass_const (S : Set ℝ) (d : ℝ) :
    prefixMass (fun _ : H => S) d = intervalMass S d := by
  have : Nonempty H := ⟨0⟩
  have hc : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold prefixMass
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

/-- `U_{H,β}(d) ≥ E(d) = 1/10` on `[2/5,1/2]`, for every finite abelian `H` and target. -/
theorem one_tenth_le_ordinarySup (β : H) (hd1 : 2 / 5 ≤ d) (hd2 : d ≤ 1 / 2) :
    1 / 10 ≤ Erdos361.Final.ordinarySup β d := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ := min (ε / 6) (1 / 120)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 / 60 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hle : prefixMass (fun _ : H => tenthSource δ) d ≤ Erdos361.Final.ordinarySup β d :=
    le_csSup (Erdos361.Final.ordinaryValues_bdd β (by linarith))
      (Or.inr ⟨_, tenth_admissible β hδ0 hδ1, rfl⟩)
  rw [prefixMass_const] at hle
  have hm := tenth_mass (d := d) hδ0 hδ1 hd1
  have : 6 * δ ≤ ε := by have := min_le_left (ε / 6) (1 / 120); linarith
  linarith

/-! ## Assembly -/


end CoreJiaR7Counted
end
end
