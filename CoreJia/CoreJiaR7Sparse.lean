module
public import Mathlib.Tactic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Data.Nat.Factorization.Basic
public import CoreJiaR7DenseRows
public import CoreJia.MixedGrowth

@[expose] public section


/-!
# Round 7: the sparse branch `b ≤ d/2`

* `qt` — QT (Pro turn 6, §1): for any surjection `π : G →+ H` and any relative
  source `M`, `e + j ≤ max (2 R⁺_{H,πη}(d)) b`. No B5, no primality.
* the sparse conductor, GLOBAL-PAIR and the round-4 support counting (MAIN-H)
  for `2R < b ≤ d/2`, using HALF-RANK (`half_row`, relative to `B5Cap H`).
* `sparse_branch_le_relSup` and, with the dense branch, `stable_value_le`.

Integration patch G44G45 (2026-12-16): `SparseRows` moved here from `CoreJiaR7SparseCert`;
`sparse_branch_le_relSup`, `value_le_relSup`, `relSup_le_quotient` and `stable_of_B5` (which
use the p = 5/7 certificates) moved to `CoreJiaR7SparseCert`.
-/

namespace CoreJiaR7

/-- Sparse-branch rows (round 4): HALF-RANK and GLOBAL-PAIR with their guards. -/
structure SparseRows (p : ℕ) (d b : ℝ) (L V : ℕ → ℝ) (I R : ℕ) : Prop where
  L0 : L 0 = b
  L_nonneg : ∀ i, 0 ≤ L i
  V_nonneg : ∀ i, 0 ≤ V i
  L_zero : ∀ i, I < i → L i = 0
  V_zero : ∀ r, R < r → V r = 0
  Lmon : ∀ i, L (i + 1) ≤ L i
  contain : ∀ i, V i ≤ L i
  half : ∀ r s, r ≤ R → p - 1 ≤ r + 2 * s → L s ≤ 3 * d / 4 - 3 / 20
  gpair : ∀ r s, r ≤ R → s ≤ I → p - 1 ≤ r + s → V r + L s ≤ (17 * d - 16 * b - 3) / 6
  w1 : 2 / 5 ≤ d
  w2 : d ≤ 167 / 400
  b1 : 1 / 5 < b
  b2 : b ≤ d / 2

end CoreJiaR7

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open scoped Pointwise
open Erdos361.W0Contract

namespace CoreJiaR7Counted
open Classical

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-! ## QT, ordinary form -/

theorem mem_layer_zero_iff (π : G →+ H) (S : G → Set ℝ) (h : H) (t : ℝ) :
    t ∈ layer π S 0 h ↔ ∃ g, π g = h ∧ t ∈ S g := by
  constructor
  · intro ht
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < (fiberPts π S t h).card from ht)
    exact ⟨g, (Finset.mem_filter.mp hg).2⟩
  · rintro ⟨g, hg, hS⟩
    exact Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, hS⟩⟩

/-- `D_i + D_0 ⊆ D_i` by translating one fibre (no primality). -/
theorem layer_add_zero (π : G →+ H) {S : G → Set ℝ}
    (hS : ∀ g g' s t, s ∈ S g → t ∈ S g' → s + t ∈ S (g + g'))
    {i : ℕ} {h h' : H} {t u : ℝ} (ht : t ∈ layer π S i h) (hu : u ∈ layer π S 0 h') :
    t + u ∈ layer π S i (h + h') := by
  obtain ⟨b0, hπb, hub⟩ := (mem_layer_zero_iff π S h' u).mp hu
  have emb : Function.Injective (fun a : G => a + b0) := add_left_injective b0
  have hsub : (fiberPts π S t h).map ⟨_, emb⟩ ⊆ fiberPts π S (t + u) (h + h') := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨_, hπa, hta⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hS _ _ _ _ hta hub⟩
    show π (a + b0) = h + h'
    rw [map_add, hπa, hπb]
  have := Finset.card_le_card hsub
  rw [Finset.card_map] at this
  exact le_trans ht this

def qtSource (π : G →+ H) (M : G → Set ℝ) (i : ℕ) (h : H) : Set ℝ :=
  zeroPiece h ∪ layer π M i h

theorem qtSource_rel (π : G →+ H) {M : G → Set ℝ} (hM : CoreJiaR7.RelSource M) (i : ℕ) :
    CoreJiaR7.RelSource (qtSource π M i) where
  nonneg := fun h x hx => by
    rcases hx with hx | hx
    · exact le_of_eq (mem_zeroPiece.mp hx).2.symm
    · exact layer_nonneg π hM.nonneg hx
  closed := fun h => (zeroPiece_closed h).union (layer_closed π hM.closed i h)
  origin := Or.inl (mem_zeroPiece.mpr ⟨rfl, rfl⟩)
  additive := fun g g' s t hs ht => by
    rcases hs with hs | hs
    · obtain ⟨rfl, rfl⟩ := mem_zeroPiece.mp hs
      simpa using ht
    rcases ht with ht | ht
    · obtain ⟨rfl, rfl⟩ := mem_zeroPiece.mp ht
      rw [add_zero, add_zero]
      exact Or.inr hs
    · exact Or.inr (layer_add_zero π hM.additive hs (layer_anti π M (Nat.zero_le i) _ ht))

/-- Complementary fibres of total size `> |ker π|` cover the target fibre. -/
theorem complement_safe (π : G →+ H) {M : G → Set ℝ} {η : G}
    (hA : Erdos361.Final.TargetAdmissible M η) {i j : ℕ}
    (hij : i + j + 1 = Nat.card π.ker) {h : H} {t : ℝ} (ht : t ∈ layer π M j h)
    (ht1 : t < 1) : 1 - t ∉ qtSource π M i (π η - h) := by
  rintro (h0 | hC)
  · have := (mem_zeroPiece.mp h0).2
    linarith
  · set A := fiberPts π M t h
    set B := fiberPts π M (1 - t) (π η - h)
    have hAc : j + 1 ≤ A.card := ht
    have hBc : i + 1 ≤ B.card := hC
    set F := Finset.univ.filter (fun g => π g = π η - h)
    have hfib : F.card ≤ Nat.card π.ker := card_fiber_le π (π η - h)
    have hsub1 : A.image (fun a => η - a) ⊆ F := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hπa, _⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_sub, hπa]⟩
    have hsub2 : B ⊆ F := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
    have hcardimg : (A.image (fun a => η - a)).card = A.card :=
      Finset.card_image_of_injective _ sub_right_injective
    obtain ⟨x, hx1, hx2⟩ : ∃ x, x ∈ A.image (fun a => η - a) ∧ x ∈ B := by
      by_contra hn
      push Not at hn
      have hdisj : Disjoint (A.image (fun a => η - a)) B := Finset.disjoint_left.mpr hn
      have hU := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      rw [Finset.card_union_of_disjoint hdisj] at hU
      omega
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
    have hta := (Finset.mem_filter.mp ha).2.2
    have hb := (Finset.mem_filter.mp hx2).2.2
    have := hA.additive _ _ _ _ hta hb
    rw [show t + (1 - t) = 1 by ring, show a + (η - a) = η by abel] at this
    exact hA.avoids this

variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

theorem qt_pair (hA : Erdos361.Final.TargetAdmissible M η) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {i j : ℕ} (hij : i + j + 1 = Nat.card π.ker) (hle : i ≤ j) :
    L π M d i + L π M d j ≤ max (2 * CoreJiaR7.relSup (π η) d) (L π M d 0) := by
  have hM : CoreJiaR7.RelSource M := ⟨hA.nonnegative, hA.closed, hA.origin, hA.additive⟩
  rcases (L_nonneg (π := π) (M := M) (d := d) j).eq_or_lt with hj0 | hjpos
  · rw [← hj0, add_zero]
    exact le_max_of_le_right (L_anti (Nat.zero_le i))
  · apply le_max_of_le_left
    have hsafe : ∀ h, layer π M j h ∩ Icc 0 d ⊆ CoreJiaR7.safe (qtSource π M i) (π η) h :=
      fun h t ht => ⟨Or.inr (layer_anti π M hle h ht.1),
        complement_safe π hA hij ht.1 (by linarith [ht.2.2])⟩
    have hJ : L π M d j ≤ prefixMass (CoreJiaR7.safe (qtSource π M i) (π η)) d := by
      unfold L
      rw [← prefixMass_inter_Icc]
      exact prefixMass_mono_set hsafe d
    have hNm : L π M d i ≤ prefixMass (qtSource π M i) d :=
      prefixMass_mono_set (fun h x hx => Or.inr hx) d
    have hval : (prefixMass (qtSource π M i) d +
        prefixMass (CoreJiaR7.safe (qtSource π M i) (π η)) d) / 2 ≤
        CoreJiaR7.relSup (π η) d :=
      le_csSup (CoreJiaR7.relValues_bdd _ hd0)
        (Or.inr ⟨qtSource π M i, qtSource_rel π hM i, by linarith, rfl⟩)
    linarith

/-- **QT, ordinary form** (Pro turn 6, (1.1)). -/
theorem qt_ordinary (hπ : Function.Surjective π) (hA : Erdos361.Final.TargetAdmissible M η)
    (hd0 : 0 ≤ d) (hd1 : d < 1) :
    prefixMass M d ≤ max (CoreJiaR7.relSup (π η) d) (L π M d 0 / 2) := by
  set N := Nat.card π.ker
  have hN : 0 < N := Nat.card_pos
  have hex := exact π hπ (S := M) (fun g => (hA.closed g).measurableSet) d
  have hpair : ∀ i ∈ Finset.range N, L π M d i + L π M d (N - 1 - i) ≤
      max (2 * CoreJiaR7.relSup (π η) d) (L π M d 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases le_total i (N - 1 - i) with h | h
    · exact qt_pair hA hd0 hd1 (by omega) h
    · rw [add_comm]
      exact qt_pair hA hd0 hd1 (by omega) h
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun i => L π M d i) N,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hex' : ∑ i ∈ Finset.range N, L π M d i = (N : ℝ) * prefixMass M d := hex
  rw [hex'] at hsum
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 2 * prefixMass M d ≤ max (2 * CoreJiaR7.relSup (π η) d) (L π M d 0) := by
    by_contra hn
    push Not at hn
    nlinarith
  rcases max_cases (2 * CoreJiaR7.relSup (π η) d) (L π M d 0) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rw [h1] at h2
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

/-! ## QT, relative form via the double cover -/

theorem inner_compact {X : G → Set ℝ} (hX : ∀ g, MeasurableSet (X g)) (d : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : G → Set ℝ, (∀ g, K g ⊆ X g ∩ Icc 0 d) ∧ (∀ g, IsCompact (K g)) ∧
      prefixMass X d - ε ≤ CoreJia.RealFiniteGrowth.mass K := by
  have hfin : ∀ g, volume (X g ∩ Icc 0 d) ≠ ⊤ := fun g => CoreJia.intervalMass_finite _ _
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  choose K hK using fun g => ((hX g).inter measurableSet_Icc).exists_isCompact_lt_add (hfin g) hε'
  refine ⟨K, fun g => (hK g).1, fun g => (hK g).2.1, ?_⟩
  have hfK : ∀ g, volume (K g) ≠ ⊤ := fun g =>
    measure_ne_top_of_subset (hK g).1 (hfin g)
  have hpt : ∀ g, (volume (X g ∩ Icc 0 d)).toReal ≤ (volume (K g)).toReal + ε := by
    intro g
    have h1 := (hK g).2.2
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfK g, ENNReal.ofReal_ne_top⟩) h1.le
    rwa [ENNReal.toReal_add (hfK g) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h2
  have hc : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  unfold prefixMass intervalMass CoreJia.RealFiniteGrowth.mass
  have hs := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset G)) => hpt g)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [sub_le_iff_le_add, div_le_iff₀ hc]
  rw [div_add' _ _ _ hc.ne', div_mul_cancel₀ _ hc.ne']
  linarith

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sum_zmod2 (F : ZMod 2 → ℝ) : ∑ c, F c = F 0 + F 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide)]

/-- **QT** (Pro turn 6, (1.4)): `e + j ≤ max (2 R⁺_{H,πη}(d)) b`. -/
theorem qt (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M) (hd0 : 0 ≤ d)
    (hd1 : d < 1) :
    prefixMass M d + prefixMass (CoreJiaR7.safe M η) d ≤
      max (2 * CoreJiaR7.relSup (π η) d) (L π M d 0) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K, hKsub, hKc, hKm⟩ := inner_compact (X := CoreJiaR7.safe M η)
    (fun g => safe_measurable hM g) d hε
  set I : G → Set ℝ := CoreJia.RealFiniteGrowth.sumset K M with hIdef
  have hIc : ∀ g, IsClosed (I g) := fun g =>
    isClosed_iUnion_of_finite fun g1 => (hM.closed (g - g1)).add_left_of_isCompact (hKc g1)
  have hIJ : ∀ g x, x ∈ I g → x ∈ CoreJiaR7.safe M η g := by
    intro g x hx
    obtain ⟨g1, a, ha, m, hm, rfl⟩ := mem_iUnion.mp hx
    have := CoreJiaR7.safe_add hM (hKsub g1 ha).1 hm
    rwa [show g1 + (g - g1) = g by abel] at this
  have hIM : ∀ g x, x ∈ I g → x ∈ M g := fun g x hx => (hIJ g x hx).1
  have hIadd : ∀ g g' x y, x ∈ I g → y ∈ M g' → x + y ∈ I (g + g') := by
    intro g g' x y hx hy
    obtain ⟨g1, a, ha, m, hm, rfl⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨g1, a, ha, m + y, ?_, by ring⟩
    have := hM.additive _ _ _ _ hm hy
    rwa [show g - g1 + g' = g + g' - g1 by abel] at this
  have hKI : ∀ g, K g ⊆ I g := fun g x hx =>
    mem_iUnion.mpr ⟨g, x, hx, 0, by simpa using hM.origin, by ring⟩
  -- the double cover on `G × C₂`
  set Mt : G × ZMod 2 → Set ℝ := fun x => if x.2 = 0 then M x.1 else I x.1 with hMtdef
  have hMt0 : ∀ g, Mt (g, 0) = M g := fun g => by simp [hMtdef]
  have hMt1 : ∀ g, Mt (g, 1) = I g := fun g => by simp [hMtdef]
  have hMtsub : ∀ x t, t ∈ Mt x → t ∈ M x.1 := by
    rintro ⟨g, c⟩ t ht
    rcases zmod2_cases c with rfl | rfl
    · rwa [hMt0] at ht
    · rw [hMt1] at ht
      exact hIM g t ht
  have hadm : Erdos361.Final.TargetAdmissible Mt (η, 1) := by
    refine ⟨fun x t ht => hM.nonneg _ _ (hMtsub x t ht), ?_, ?_, ?_, ?_⟩
    · rintro ⟨g, c⟩
      rcases zmod2_cases c with rfl | rfl
      · rw [hMt0]; exact hM.closed g
      · rw [hMt1]; exact hIc g
    · show (0 : ℝ) ∈ Mt (0, 0)
      rw [hMt0]
      exact hM.origin
    · rintro ⟨g, c⟩ ⟨g', c'⟩ s t hs ht
      rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases c' with rfl | rfl
      · rw [hMt0] at hs ht
        show s + t ∈ Mt (g + g', 0 + 0)
        rw [zero_add, hMt0]
        exact hM.additive _ _ _ _ hs ht
      · rw [hMt0] at hs
        rw [hMt1] at ht
        show s + t ∈ Mt (g + g', 0 + 1)
        rw [zero_add, hMt1, add_comm s t, add_comm g g']
        exact hIadd _ _ _ _ ht hs
      · rw [hMt1] at hs
        rw [hMt0] at ht
        show s + t ∈ Mt (g + g', 1 + 0)
        rw [add_zero, hMt1]
        exact hIadd _ _ _ _ hs ht
      · rw [hMt1] at hs ht
        show s + t ∈ Mt (g + g', 1 + 1)
        rw [show (1 : ZMod 2) + 1 = 0 by decide, hMt0]
        exact hM.additive _ _ _ _ (hIM _ _ hs) (hIM _ _ ht)
    · show (1 : ℝ) ∉ Mt (η, 1)
      rw [hMt1]
      intro h1
      exact CoreJiaR7.target_not_safe hM η (hIJ η 1 h1)
  set πt : G × ZMod 2 →+ H := π.comp (AddMonoidHom.fst G (ZMod 2))
  have hπt : Function.Surjective πt := fun h => by
    obtain ⟨g, hg⟩ := hπ h
    exact ⟨(g, 0), hg⟩
  have hord := qt_ordinary (π := πt) hπt hadm hd0 hd1
  have hlab : πt (η, 1) = π η := rfl
  rw [hlab] at hord
  have hL0 : L πt Mt d 0 = L π M d 0 := by
    unfold L
    congr 1
    funext h
    ext t
    rw [mem_layer_zero_iff, mem_layer_zero_iff]
    constructor
    · rintro ⟨⟨g, c⟩, hg, ht⟩
      exact ⟨g, hg, hMtsub (g, c) t ht⟩
    · rintro ⟨g, hg, ht⟩
      exact ⟨(g, 0), hg, by rw [hMt0]; exact ht⟩
  rw [hL0] at hord
  -- mass of the double cover
  have hmass : prefixMass Mt d = (prefixMass M d + prefixMass I d) / 2 := by
    unfold prefixMass
    rw [Fintype.sum_prod_type]
    simp only [sum_zmod2, hMt0, hMt1]
    rw [Finset.sum_add_distrib, Fintype.card_prod, ZMod.card]
    push_cast
    field_simp
  have hKI' : CoreJia.RealFiniteGrowth.mass K ≤ prefixMass I d := by
    unfold CoreJia.RealFiniteGrowth.mass prefixMass intervalMass
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro g _
    exact ENNReal.toReal_mono (CoreJia.intervalMass_finite _ _)
      (measure_mono (fun x hx => ⟨hKI g hx, (hKsub g hx).2⟩))
  rw [hmass] at hord
  rcases max_cases (CoreJiaR7.relSup (π η) d) (L π M d 0 / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rw [h1] at hord
  · have : max (2 * CoreJiaR7.relSup (π η) d) (L π M d 0) ≥ 2 * CoreJiaR7.relSup (π η) d :=
      le_max_left _ _
    linarith
  · have : max (2 * CoreJiaR7.relSup (π η) d) (L π M d 0) ≥ L π M d 0 := le_max_right _ _
    linarith

/-! ## The sparse conductor -/


theorem V_top_zero_of_cond {T : ℝ} (hcond : ∀ h, Ici T ⊆ layer π M 0 h) (hTd : T + d < 1) :
    V π M η d (Nat.card π.ker - 1) = 0 := by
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

theorem exists_nonempty_of_mass_pos {K : H → Set ℝ}
    (hpos : 0 < CoreJia.RealFiniteGrowth.mass K) : ∃ h, (K h).Nonempty := by
  by_contra hn
  push Not at hn
  have : CoreJia.RealFiniteGrowth.mass K = 0 := by
    unfold CoreJia.RealFiniteGrowth.mass
    simp [hn]
  linarith

/-- A proper subgroup of a group of order prime to 6 has index at least 5. -/
theorem five_mul_card_le (hH6 : Nat.Coprime (Fintype.card H) 6) {K : AddSubgroup H}
    (hK : K ≠ ⊤) : 5 * Nat.card K ≤ Fintype.card H := by
  have hidx := K.index_mul_card
  have hdvd : K.index ∣ Nat.card H := K.index_dvd_card
  have hne1 : K.index ≠ 1 := fun h => hK (AddSubgroup.index_eq_one.mp h)
  have hcard : Nat.card H = Fintype.card H := Nat.card_eq_fintype_card
  rw [hcard] at hidx hdvd
  have hcop : Nat.Coprime K.index 6 := Nat.Coprime.coprime_dvd_left hdvd hH6
  have hpos : 0 < K.index := Nat.pos_of_ne_zero (fun h => by
    rw [h, zero_mul] at hidx
    exact Fintype.card_ne_zero hidx.symm)
  have h5 : 5 ≤ K.index := by
    by_contra hlt
    push Not at hlt
    interval_cases h : K.index <;> simp_all <;> norm_num at hcop
  rw [← hidx]
  exact Nat.mul_le_mul_right _ h5

/-! ## GLOBAL-PAIR -/


/-! ## Sparse branch, both branches, and STABLE-p -/

/-- Indices `I`, `R` of the highest positive ordinary and safe counted layers. -/
theorem top_indices (hπ : Function.Surjective π) (hM : CoreJiaR7.RelSource M)
    (hL0 : 0 < L π M d 0) (hj : 0 < prefixMass (CoreJiaR7.safe M η) d) :
    ∃ I R : ℕ, I ≤ Nat.card π.ker - 1 ∧ R ≤ Nat.card π.ker - 1 ∧
      (∀ i, I < i → L π M d i = 0) ∧ (∀ r, R < r → V π M η d r = 0) ∧
      0 < L π M d I ∧ 0 < V π M η d R := by
  set p := Nat.card π.ker
  have hp0 : 0 < p := Nat.card_pos
  refine ⟨Nat.findGreatest (fun i => 0 < L π M d i) (p - 1),
    Nat.findGreatest (fun r => 0 < V π M η d r) (p - 1), Nat.findGreatest_le _,
    Nat.findGreatest_le _, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hip : i ≤ p - 1
    · exact le_antisymm (not_lt.mp (Nat.findGreatest_is_greatest hi hip)) (L_nonneg i)
    · exact L_zero_of_ge (by omega)
  · intro r hr
    by_cases hrp : r ≤ p - 1
    · exact le_antisymm (not_lt.mp (Nat.findGreatest_is_greatest hr hrp)) (V_nonneg r)
    · exact V_zero_of_ge (by omega)
  · exact Nat.findGreatest_spec (P := fun i => 0 < L π M d i) (Nat.zero_le _) hL0
  · have hex : ∃ r, r ≤ p - 1 ∧ 0 < V π M η d r := by
      by_contra hn
      push Not at hn
      have hsum := exact (S := CoreJiaR7.safe M η) π hπ (safe_measurable hM) d
      have hle : ∑ i ∈ Finset.range p, prefixMass (layer π (CoreJiaR7.safe M η) i) d ≤ 0 :=
        Finset.sum_nonpos fun i hi => hn i (by rw [Finset.mem_range] at hi; omega)
      have : (0 : ℝ) < p := by exact_mod_cast hp0
      nlinarith
    obtain ⟨r0, hr0, hr0V⟩ := hex
    exact Nat.findGreatest_spec (P := fun r => 0 < V π M η d r) hr0 hr0V

/-- The pullback direction `R⁺_H ≤ R⁺_G` (any surjection, any target). -/
theorem relSup_quotient_le (hπ : Function.Surjective π) (η : G) {d : ℝ} (hd0 : 0 ≤ d) :
    CoreJiaR7.relSup (π η) d ≤ CoreJiaR7.relSup η d := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨M', hM', hj, rfl⟩)
  · exact le_csSup (CoreJiaR7.relValues_bdd _ hd0) (Or.inl rfl)
  · set Mg : G → Set ℝ := fun g => M' (π g) with hMg
    have hMgs : CoreJiaR7.RelSource Mg :=
      ⟨fun g t ht => hM'.nonneg _ _ ht, fun g => hM'.closed _,
        by simpa [hMg] using hM'.origin,
        fun g h s t hs ht => by simpa [hMg, map_add] using hM'.additive _ _ _ _ hs ht⟩
    have hsafe : CoreJiaR7.safe Mg η = fun g => CoreJiaR7.safe M' (π η) (π g) := by
      funext g
      ext t
      simp [CoreJiaR7.safe, hMg, map_sub]
    have e1 : prefixMass Mg d = prefixMass M' d := CoreJiaR7.prefixMass_comp π hπ M' d
    have e2 : prefixMass (CoreJiaR7.safe Mg η) d = prefixMass (CoreJiaR7.safe M' (π η)) d := by
      rw [hsafe]
      exact CoreJiaR7.prefixMass_comp π hπ _ d
    exact le_csSup (CoreJiaR7.relValues_bdd _ hd0)
      (Or.inr ⟨Mg, hMgs, by rw [e2]; exact hj, by rw [e1, e2]⟩)

end CoreJiaR7Counted


