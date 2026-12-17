module
public import Shortcut.W8LOW.Low.Union
public import Shortcut.W8LOW.Low.FullCost

@[expose] public section


/-! # W8LOW: lem:cj-d23-indexrank (index–rank inequality)

`H` with `σ ∈ H` and index `I`; minimality is the hypothesis `hmin` (every `K ≥ H` with `ν ∉ K` and smaller
index is not half-full). With `A` the active classes (`r = |A|`) and the deficiency
`def(y) = 1 - I·sc(y;d)/d`, lem:cj-d23-fullcost (`full_cost`) applied to `(A, def, a/d)` gives
`I·score ≤ max((rd - a)/2, (r-1)d/2 + I·sc(0))`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace Shortcut.W8LOW.Low

open Erdos361.Final

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- deficiency `def_H(y) = 1 - I·sc_H(y;d)/d` -/
def dfc (Ω : Q → Set ℝ) (d : ℝ) (H : AddSubgroup Q) (y : Q ⧸ H) : ℝ := 1 - H.index * sc Ω H y d / d

open scoped Classical in
/-- the active classes -/
def actSet (Ω : Q → Set ℝ) (d : ℝ) (H : AddSubgroup Q) : Finset (Q ⧸ H) :=
  Finset.univ.filter (Active Ω d H)

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

open scoped Classical

theorem mem_actSet {y : Q ⧸ H} : y ∈ actSet Ω d H ↔ Active Ω d H y := by
  classical
  simp [actSet]

theorem zero_active (C : Clock Ω ν σ a d) : Active Ω d H 0 :=
  ⟨0, by rw [mem_lab]; rfl, 0, C.adm.origin, C.ha.le.trans C.had⟩

/-- inactive classes have no area -/
theorem sc_inactive {y : Q ⧸ H} (hy : ¬ Active Ω d H y) : sc Ω H y d = 0 := by
  unfold sc
  rw [Finset.sum_eq_zero, zero_div]
  intro g hg
  have : Ω g ∩ Icc 0 d = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨hx, _, hxd⟩; exact hy ⟨g, hg, x, hx, hxd⟩
  simp [this]

theorem dfc_nonneg (C : Clock Ω ν σ a d) (y : Q ⧸ H) : 0 ≤ dfc Ω d H y := by
  have hd : 0 < d := C.ha.trans_le C.had
  have h := classarea_i_zero (Ω := Ω) H y d
  rw [max_eq_right hd.le] at h
  unfold dfc
  rw [sub_nonneg, div_le_one hd]; exact h

/-- early points of `C(s)` -/
theorem early_pt (C : Clock Ω ν σ a d) {s : ℝ} (hs : 0 < s) {y : Q ⧸ H}
    (hy : y ∈ Cset (actSet Ω d H) (dfc Ω d H) s) : ∃ g ∈ lab H y, ∃ e ∈ Ω g, 0 ≤ e ∧ e < s * d := by
  classical
  have hd : 0 < d := C.ha.trans_le C.had
  unfold Cset at hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact ⟨0, by rw [mem_lab]; rfl, 0, C.adm.origin, le_rfl, mul_pos hs hd⟩
  · obtain ⟨hyA, hys⟩ := Finset.mem_filter.1 hy
    have hyA' := mem_actSet.1 (Finset.mem_of_mem_erase hyA)
    by_cases hs1 : s ≤ 1
    · have hdef : d - H.index * sc Ω H y d < s * d := by
        unfold dfc at hys
        rw [sub_lt_comm, lt_div_iff₀ hd] at hys; linarith
      obtain ⟨g, hg, x, hx, hx0, hxs⟩ := classarea_v H y hd.le hs1 hdef
      exact ⟨g, hg, x, hx, hx0.le, hxs⟩
    · obtain ⟨g, hg, e, he, hed⟩ := hyA'
      exact ⟨g, hg, e, he, C.adm.nonnegative _ _ he, by nlinarith⟩

/-- condition (a) of full_cost (`s + s' ≤ 1`) -/
theorem cost_a (C : Clock Ω ν σ a d) (s s' : ℝ) (hs : 0 < s) (hs' : 0 < s') (h1 : s + s' ≤ 1) :
    Cset (actSet Ω d H) (dfc Ω d H) s + Cset (actSet Ω d H) (dfc Ω d H) s' ⊆ actSet Ω d H := by
  classical
  intro z hz
  obtain ⟨y, hy, y', hy', rfl⟩ := Finset.mem_add.1 hz
  obtain ⟨g, hg, e, he, he0, hes⟩ := early_pt C hs hy
  obtain ⟨g', hg', e', he', he0', hes'⟩ := early_pt C hs' hy'
  have hd : 0 < d := C.ha.trans_le C.had
  rw [mem_actSet]
  refine ⟨g + g', ?_, e + e', C.adm.additive _ _ _ _ he he', by nlinarith⟩
  rw [mem_lab] at hg hg' ⊢
  rw [QuotientAddGroup.mk_add, hg, hg']

/-- the nontrivial part of the stabilizer -/
theorem exists_ne_zero_of_stab {G : Type*} [AddCommGroup G] [DecidableEq G] {W : Finset G} (hW : W.Nonempty)
    (hst : W.addStab ≠ {0}) : ∃ p ∈ W.addStab, p ≠ 0 := by
  by_contra hno
  push Not at hno
  apply hst
  ext p
  simp only [Finset.mem_singleton]
  exact ⟨hno p, fun h => h ▸ hW.zero_mem_addStab⟩

theorem mem_addStab_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {W : Finset G} (hW : W.Nonempty) (p : G) :
    p ∈ W.addStab ↔ p ∈ AddAction.stabilizer G (W : Set G) := by
  rw [← Finset.mem_coe, Finset.coe_addStab hW]; rfl

/-- **case `ν̄ ∈ Stab(V+U)`** (proof of indexrank (b), second case): `|V| + |U| ≤ |V+U| + 1`. -/
theorem stab_in (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (h3 : 3 * d ≤ 1 + 2 * a)
    (s s' : ℝ) (hs : 0 < s) (hs' : 0 < s') (hss : s ≤ s') (h1 : s + s' ≤ 1)
    (hνP : (ν : Q ⧸ H) ∈ (Cset (actSet Ω d H) (dfc Ω d H) s + Cset (actSet Ω d H) (dfc Ω d H) s').addStab) :
    (Cset (actSet Ω d H) (dfc Ω d H) s).card + (Cset (actSet Ω d H) (dfc Ω d H) s').card ≤
      (Cset (actSet Ω d H) (dfc Ω d H) s + Cset (actSet Ω d H) (dfc Ω d H) s').card + 1 := by
  classical
  have hd : 0 < d := C.ha.trans_le C.had
  set V := Cset (actSet Ω d H) (dfc Ω d H) s
  set U := Cset (actSet Ω d H) (dfc Ω d H) s'
  set W := V + U
  have h0V : (0 : Q ⧸ H) ∈ V := Finset.mem_insert_self _ _
  have h0U : (0 : Q ⧸ H) ∈ U := Finset.mem_insert_self _ _
  have h0W : (0 : Q ⧸ H) ∈ W := Finset.mem_add.2 ⟨0, h0V, 0, h0U, add_zero 0⟩
  have hWne : W.Nonempty := ⟨0, h0W⟩
  set P := W.addStab
  have hmemP : ∀ p, p ∈ P ↔ p ∈ AddAction.stabilizer (Q ⧸ H) (W : Set (Q ⧸ H)) := mem_addStab_iff hWne
  have hPW : ∀ p ∈ P, ∀ w ∈ W, p + w ∈ W := fun p hp w hw => (Finset.mem_addStab' hWne).1 hp hw
  have hVP : ∀ y ∈ V, y ≠ 0 → y ∉ P := by
    intro y hyV hy0 hyP
    have hy' : y ∈ (actSet Ω d H).erase 0 ∧ dfc Ω d H y < s := by
      have := Finset.mem_insert.1 hyV
      rcases this with h | h
      · exact absurd h hy0
      · exact Finset.mem_filter.1 h
    have hs12 : s ≤ 1 / 2 := by linarith
    set β := 2 * d * s - a / 2
    have hβd : β ≤ d := by simp only [β]; nlinarith [C.ha]
    have hdef : 2 * d - 2 * (H.index * sc Ω H y d) - a / 2 < β := by
      have := hy'.2; unfold dfc at this
      rw [sub_lt_comm, lt_div_iff₀ hd] at this; simp only [β]; nlinarith
    obtain ⟨v, hv0, hvβ, hvs⟩ := classarea_iv C.adm C.ha C.least H y C.had hβd hdef
    have hsub : (ν : Q ⧸ H) - (y + y) ∈ P := by
      rw [hmemP] at hνP hyP ⊢
      exact sub_mem hνP (add_mem hyP hyP)
    have hW2 : (ν : Q ⧸ H) - (y + y) ∈ W := by
      have := hPW _ hsub 0 h0W; rwa [add_zero] at this
    obtain ⟨k, hk, k', hk', hkk⟩ := Finset.mem_add.1 hW2
    obtain ⟨g, hg, e, he, he0, hes⟩ := early_pt C hs hk
    obtain ⟨g', hg', e', he', he0', hes'⟩ := early_pt C hs' hk'
    have hγ : ((ν - (g + g') : Q) : Q ⧸ H) = y + y := by
      rw [mem_lab] at hg hg'
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, hg, hg', hkk]; abel
    have p1 : d * s ≤ d * s' := mul_le_mul_of_nonneg_left hss hd.le
    have p2 : d * (s + s') ≤ d * 1 := mul_le_mul_of_nonneg_left h1 hd.le
    have hvβ' : v ≤ 2 * d * s - a / 2 := hvβ
    have hst2 := classstrips_ii C.adm C.ha C.root hσH y y (C.adm.additive _ _ _ _ he he') hγ
      (t := v) (u := v) (by nlinarith)
    have hI := index_pos H
    have : a / H.index = 2 * (a / (2 * H.index)) := by field_simp
    linarith
  -- counting
  have hk : (V + P).card + (U + P).card ≤ W.card + P.card := Finset.add_kneser V U
  have h0P : (0 : Q ⧸ H) ∈ P := hWne.zero_mem_addStab
  have hVsub : (V.erase 0) ∪ P ⊆ V + P := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact Finset.mem_add.2 ⟨x, Finset.mem_of_mem_erase h, 0, h0P, add_zero x⟩
    · exact Finset.mem_add.2 ⟨0, h0V, x, h, zero_add x⟩
  have hdisj : Disjoint (V.erase 0) P := by
    rw [Finset.disjoint_left]
    intro x hx hxP
    exact hVP x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) hxP
  have hc1 := Finset.card_le_card hVsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem h0V] at hc1
  have hc2 : U.card ≤ (U + P).card :=
    Finset.card_le_card (fun x hx => Finset.mem_add.2 ⟨x, hx, 0, h0P, add_zero x⟩)
  have hV1 : 1 ≤ V.card := Finset.card_pos.2 ⟨0, h0V⟩
  omega

/-- the preimage in `Q` of the stabilizer of `W ⊆ Q/H` -/
def stabPre (W : Finset (Q ⧸ H)) : AddSubgroup Q :=
  (AddAction.stabilizer (Q ⧸ H) (W : Set (Q ⧸ H))).comap (QuotientAddGroup.mk' H)

theorem mem_stabPre {W : Finset (Q ⧸ H)} (hW : W.Nonempty) (g : Q) :
    g ∈ stabPre W ↔ (g : Q ⧸ H) ∈ W.addStab := by
  rw [mem_addStab_iff hW]; rfl

theorem le_stabPre {W : Finset (Q ⧸ H)} (hW : W.Nonempty) : H ≤ stabPre W := by
  intro h hh
  rw [mem_stabPre hW, (QuotientAddGroup.eq_zero_iff h).2 hh]
  exact hW.zero_mem_addStab

theorem stabPre_per {W : Finset (Q ⧸ H)} (hW : W.Nonempty) (g g' : Q) (hg : (g : Q ⧸ H) ∈ W)
    (hgg : -g + g' ∈ stabPre W) : (g' : Q ⧸ H) ∈ W := by
  have h1 := (Finset.mem_addStab' hW).1 ((mem_stabPre hW _).1 hgg) hg
  rwa [vadd_eq_add, ← QuotientAddGroup.mk_add, show -g + g' + g = g' by abel] at h1

/-- `[Q : K] · |Stab W| = [Q : H]` for the preimage `K` -/
theorem stabPre_index {W : Finset (Q ⧸ H)} (hW : W.Nonempty) :
    (stabPre W).index * W.addStab.card = H.index := by
  have hK : (Nat.card (stabPre W) : ℝ) = W.addStab.card * Nat.card H := by
    have := sum_classes W.addStab (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_lab] at this
    rw [this, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact mem_stabPre hW g
  have h1 : ((stabPre W).index : ℝ) * Nat.card (stabPre W) = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card, ← (stabPre W).index_mul_card]; push_cast; ring
  have h2 : (H.index : ℝ) * Nat.card H = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card, ← H.index_mul_card]; push_cast; ring
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have : ((stabPre W).index : ℝ) * W.addStab.card = H.index := by
    rw [hK] at h1
    have := h1.trans h2.symm
    have : ((stabPre W).index : ℝ) * W.addStab.card * Nat.card H = H.index * Nat.card H := by
      rw [← this]; ring
    exact mul_right_cancel₀ hH.ne' this
  exact_mod_cast this

/-- deficiency sum from a sliding bound -/
theorem sum_dfc_of_slide (C : Clock Ω ν σ a d) (W : Finset (Q ⧸ H))
    (hu : (H.index : ℝ) * ∑ y ∈ W, sc Ω H y d ≤ W.card * (d / 2 - a / 4)) :
    (W.card : ℝ) * (1 / 2 + a / d / 4) ≤ ∑ y ∈ W, dfc Ω d H y := by
  have hd : 0 < d := C.ha.trans_le C.had
  have hsum : ∑ y ∈ W, dfc Ω d H y = W.card - (H.index * ∑ y ∈ W, sc Ω H y d) / d := by
    unfold dfc
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    simp
  rw [hsum]
  have : (H.index * ∑ y ∈ W, sc Ω H y d) / d ≤ W.card * (d / 2 - a / 4) / d :=
    div_le_div_of_nonneg_right hu hd.le
  have e : (W.card : ℝ) * (d / 2 - a / 4) / d = W.card * (1 / 2 - a / d / 4) := by
    field_simp
  rw [e] at this
  nlinarith

/-- condition (b) of full_cost, for `s ≤ s'` -/
theorem cost_b (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (h3 : 3 * d ≤ 1 + 2 * a)
    (hmin : ∀ K : AddSubgroup Q, H ≤ K → ν ∉ K → K.index < H.index → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k)
    (s s' : ℝ) (hs : 0 < s) (hs' : 0 < s') (hss : s ≤ s') (h1 : s + s' ≤ 1)
    (hst : (Cset (actSet Ω d H) (dfc Ω d H) s + Cset (actSet Ω d H) (dfc Ω d H) s').addStab ≠ {0}) :
    ((Cset (actSet Ω d H) (dfc Ω d H) s + Cset (actSet Ω d H) (dfc Ω d H) s').card : ℝ) * (1 / 2 + a / d / 4) ≤
        ∑ y ∈ Cset (actSet Ω d H) (dfc Ω d H) s + Cset (actSet Ω d H) (dfc Ω d H) s', dfc Ω d H y ∨
      (Cset (actSet Ω d H) (dfc Ω d H) s).card + (Cset (actSet Ω d H) (dfc Ω d H) s').card ≤
        (Cset (actSet Ω d H) (dfc Ω d H) s + Cset (actSet Ω d H) (dfc Ω d H) s').card + 1 := by
  classical
  set W := Cset (actSet Ω d H) (dfc Ω d H) s + Cset (actSet Ω d H) (dfc Ω d H) s'
  have hWne : W.Nonempty := ⟨0, Finset.mem_add.2 ⟨0, Finset.mem_insert_self _ _, 0, Finset.mem_insert_self _ _,
    add_zero 0⟩⟩
  by_cases hνP : (ν : Q ⧸ H) ∈ W.addStab
  · exact Or.inr (stab_in C hσH h3 s s' hs hs' hss h1 hνP)
  · left
    have hνK : ν ∉ stabPre W := by rw [mem_stabPre hWne]; exact hνP
    have hlt : (stabPre W).index < H.index := by
      have hidx := stabPre_index hWne
      obtain ⟨p, hp, hp0⟩ := exists_ne_zero_of_stab hWne hst
      have h2 : 2 ≤ W.addStab.card := by
        have : ({0, p} : Finset (Q ⧸ H)) ⊆ W.addStab := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hWne.zero_mem_addStab
          · rw [Finset.mem_singleton.1 hx]; exact hp
        have := Finset.card_le_card this
        rwa [Finset.card_pair (Ne.symm hp0)] at this
      have hIpos : 0 < H.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
      have hKpos : 0 < (stabPre W).index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
      nlinarith
    exact sum_dfc_of_slide C W (union_slide C (le_stabPre hWne) W hWne (stabPre_per hWne)
      (hmin _ (le_stabPre hWne) hνK hlt))

/-- **lem:cj-d23-indexrank**. `H ∋ σ` of index `I`, minimal in the sense of `hmin`, `3d ≤ 1 + 2a`. Then
`I·Σ_y sc_H(y;d) ≤ max((rd - a)/2, (r-1)d/2 + I·sc_H(0;d)) ≤ (r+1)d/2 - a`, `r` the number of active classes. -/
theorem indexrank (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (h3 : 3 * d ≤ 1 + 2 * a)
    (hmin : ∀ K : AddSubgroup Q, H ≤ K → ν ∉ K → K.index < H.index → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k) :
    (H.index : ℝ) * ∑ y : Q ⧸ H, sc Ω H y d ≤
        max (((actSet Ω d H).card * d - a) / 2) ((((actSet Ω d H).card : ℝ) - 1) * d / 2 +
          H.index * sc Ω H 0 d) ∧
      max (((actSet Ω d H).card * d - a) / 2) ((((actSet Ω d H).card : ℝ) - 1) * d / 2 +
          H.index * sc Ω H 0 d) ≤ (((actSet Ω d H).card : ℝ) + 1) * d / 2 - a := by
  classical
  have hd : 0 < d := C.ha.trans_le C.had
  set A := actSet Ω d H
  set r := A.card
  -- the score is carried by the active classes
  have hscore : ∑ y : Q ⧸ H, sc Ω H y d = ∑ y ∈ A, sc Ω H y d := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (Active Ω d H)]
    have : ∑ y ∈ Finset.univ.filter (fun y => ¬ Active Ω d H y), sc Ω H y d = 0 :=
      Finset.sum_eq_zero fun y hy => sc_inactive (Finset.mem_filter.1 hy).2
    rw [this, add_zero]
    rfl
  have hsumdef : ∑ y ∈ A, dfc Ω d H y = r - (H.index * ∑ y ∈ A, sc Ω H y d) / d := by
    unfold dfc
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    simp [r]
  have h0A : (0 : Q ⧸ H) ∈ A := mem_actSet.2 (zero_active C)
  have hsc0 := classarea_i_a C.least H (0 : Q ⧸ H) d
  rw [max_eq_right (by linarith [C.had])] at hsc0
  refine ⟨?_, ?_⟩
  · rw [hscore]
    set S := (H.index : ℝ) * ∑ y ∈ A, sc Ω H y d
    by_cases hlt : ∑ y ∈ A, dfc Ω d H y < ((A.card : ℝ) + a / d) / 2
    · -- full cost
      have hfc := full_cost A h0A (dfc Ω d H) (dfc_nonneg C) (a / d) (div_nonneg C.ha.le hd.le)
        (fun s s' hs hs' h1 => cost_a C s s' hs hs' h1.le)
        (fun s s' hs hs' h1 hst => by
          rcases le_total s s' with hss | hss
          · exact cost_b C hσH h3 hmin s s' hs hs' hss h1.le hst
          · have := cost_b C hσH h3 hmin s' s hs' hs hss (by linarith)
              (by rwa [add_comm] at hst)
            rw [add_comm (Cset _ _ s'), add_comm ((Cset _ _ s').card)] at this
            exact this)
        hlt
      apply le_max_of_le_right
      rw [hsumdef] at hfc
      unfold dfc at hfc
      have : S / d ≤ (r : ℝ) - ((r : ℝ) - 1) / 2 - 1 + H.index * sc Ω H 0 d / d := by
        simp only [S, r] at hfc ⊢; linarith
      rw [div_le_iff₀ hd] at this
      have e : ((r : ℝ) - ((r : ℝ) - 1) / 2 - 1 + H.index * sc Ω H 0 d / d) * d =
          ((r : ℝ) - 1) * d / 2 + H.index * sc Ω H 0 d := by field_simp; ring
      linarith
    · push Not at hlt
      apply le_max_of_le_left
      rw [hsumdef] at hlt
      have : S / d ≤ (r : ℝ) - ((r : ℝ) + a / d) / 2 := by simp only [S, r] at hlt ⊢; linarith
      rw [div_le_iff₀ hd] at this
      have e : ((r : ℝ) - ((r : ℝ) + a / d) / 2) * d = ((r : ℝ) * d - a) / 2 := by field_simp; ring
      linarith
  · apply max_le
    · nlinarith [C.had]
    · linarith


end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.indexrank
