module
public import Erdos361.Paper.ScalarBound
public import Erdos361.Paper.ScalarWindow

@[expose] public section


/-!
# The completed two-layer family (E361_Unified §6, the case `3τ ≤ L + a`)

`cmpl S ν` keeps the part `t ≤ 1/2` of a family and fills `t > 1/2` by reflection about `(1, ν)`.
For `M` (layer 0) and its safe part `J` (layer 1) over `ZMod 2` with target label `1` the result is
a clocked completed family as soon as `3τ ≤ 1 + 2a`, hence `F(d) + T(d) ≤ 2 S(d)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open Erdos361.W0Contract Erdos361.W0Foundations

namespace Erdos361.Paper.Scalar

/-! ### Reflection completion -/

section cmpl
variable {Q : Type*} [AddCommGroup Q]

/-- Completion by reflection about `(1, ν)`. -/
def cmpl (S : Q → Set ℝ) (ν g : Q) : Set ℝ :=
  {t | (t ≤ 1 / 2 ∧ t ∈ S g) ∨ (1 / 2 < t ∧ 1 - t ∉ S (ν - g))}

variable {S : Q → Set ℝ} {ν : Q}

theorem cmpl_low {g : Q} {t : ℝ} (ht : t ≤ 1 / 2) : t ∈ cmpl S ν g ↔ t ∈ S g := by
  simp only [cmpl, mem_ofPred_eq, not_lt.2 ht, ht, false_and, true_and, or_false]

theorem cmpl_high {g : Q} {t : ℝ} (ht : 1 / 2 < t) : t ∈ cmpl S ν g ↔ 1 - t ∉ S (ν - g) := by
  simp only [cmpl, mem_ofPred_eq, not_le.2 ht, ht, false_and, true_and, false_or]

theorem cmpl_comp [Fintype Q] (h0 : ∀ g t, t ∈ S g → 0 ≤ t) (hm : ∀ g, MeasurableSet (S g))
    (ho : (0 : ℝ) ∈ S 0) (ha : ∀ g h x y, x ∈ S g → y ∈ S h → x + y ∈ S (g + h))
    (h1 : (1 : ℝ) ∉ S ν) : Comp (cmpl S ν) ν := by
  have key : ∀ g h x y, x ≤ 1 / 2 → x ∈ S g → y ∈ cmpl S ν h → x + y ∈ cmpl S ν (g + h) := by
    intro g h x y hx hxS hy
    have hx0 := h0 g x hxS
    by_cases hy2 : y ≤ 1 / 2
    · have hyS := (cmpl_low hy2).1 hy
      have hs := ha g h x y hxS hyS
      by_cases hxy : x + y ≤ 1 / 2
      · exact (cmpl_low hxy).2 hs
      · refine (cmpl_high (not_le.1 hxy)).2 fun hc => h1 ?_
        have := ha _ _ _ _ hs hc
        rwa [add_sub_cancel, add_sub_cancel] at this
    · have hy2 := not_le.1 hy2
      have hyS := (cmpl_high hy2).1 hy
      refine (cmpl_high (by linarith)).2 fun hc => hyS ?_
      have := ha _ _ _ _ hxS hc
      have e1 : x + (1 - (x + y)) = 1 - y := by ring
      have e2 : g + (ν - (g + h)) = ν - h := by abel
      rwa [e1, e2] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro g t (⟨-, h⟩ | ⟨h, -⟩)
    · exact h0 g t h
    · linarith
  · intro g
    have hl : MeasurableSet (Iic (1 / 2 : ℝ) ∩ S g) := measurableSet_Iic.inter (hm g)
    have hh : MeasurableSet (Ioi (1 / 2 : ℝ) ∩ {t : ℝ | 1 - t ∉ S (ν - g)}) :=
      measurableSet_Ioi.inter ((hm (ν - g)).preimage (measurable_const.sub measurable_id)).compl
    exact hl.union hh
  · exact (cmpl_low (by norm_num)).2 ho
  · intro g h x y hx hy
    by_cases hx2 : x ≤ 1 / 2
    · exact key g h x y hx2 ((cmpl_low hx2).1 hx) hy
    by_cases hy2 : y ≤ 1 / 2
    · rw [add_comm x, add_comm g]
      exact key h g y x hy2 ((cmpl_low hy2).1 hy) hx
    have hx2 := not_le.1 hx2
    have hy2 := not_le.1 hy2
    exact (cmpl_high (by linarith)).2 fun hc => by linarith [h0 _ _ hc]
  · rw [cmpl_high (by norm_num)]
    simpa using ho
  · intro g t ht0 ht1 hh
    rcases lt_or_gt_of_ne hh with h | h
    · rw [cmpl_high (by linarith), cmpl_low h.le]
      simp
    · rw [cmpl_low (by linarith), cmpl_high h, not_not]

theorem cmpl_full (h0 : ∀ g t, t ∈ S g → 0 ≤ t) (g : Q) {t : ℝ} (ht : 1 < t) : t ∈ cmpl S ν g :=
  (cmpl_high (by linarith)).2 fun hc => by linarith [h0 _ _ hc]

theorem cmpl_mass [Fintype Q] {d : ℝ} (hd : d ≤ 1 / 2) :
    prefixMass (cmpl S ν) d = prefixMass S d := by
  have he (g : Q) : cmpl S ν g ∩ Icc 0 d = S g ∩ Icc 0 d := by
    ext t
    exact ⟨fun h => ⟨(cmpl_low (h.2.2.trans hd)).1 h.1, h.2⟩,
      fun h => ⟨(cmpl_low (h.2.2.trans hd)).2 h.1, h.2⟩⟩
  simp only [prefixMass, intervalMass, he]

end cmpl

/-- Reflection for all times, when the family is full after time 1. -/
theorem reflection_all {Q : Type*} [Fintype Q] [AddCommGroup Q] {X : Q → Set ℝ} {ν : Q}
    (hX : Comp X ν) (hf : ∀ g t, 1 < t → t ∈ X g) (t : ℝ) :
    prefixMass X (1 - t) - prefixMass X t = 1 / 2 - t := by
  have hi (r : ℝ) (hr : 0 ≤ r) : prefixMass X (1 + r) = 1 / 2 + r := by
    have h := hX.slice 1 (1 + r)
    have hc : (∫ t in (1 : ℝ)..1 + r, W0MeasuredFibers.density X t) =
        ∫ _t in (1 : ℝ)..1 + r, (1 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro t ht
      simp only [W0MeasuredFibers.density, W0MeasuredFibers.occupancy,
        indicator_of_mem (hf _ t ht.1), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact div_self (card_pos' (Q := Q)).ne'
    rw [hc, hX.mass_one] at h
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    linarith
  rcases lt_or_ge t 0 with h0 | h0
  · rw [mass_nonpos X h0.le, sub_eq_add_neg 1 t, hi (-t) (by linarith)]
    ring
  rcases le_or_gt t 1 with h1 | h1
  · exact hX.reflection h0 h1
  · have := hi (t - 1) (by linarith)
    rw [add_sub_cancel] at this
    rw [mass_nonpos X (by linarith), this]
    ring

/-! ### The two layers -/

/-- Layer 0 is `M`, layer 1 is `J`. -/
def layers (M J : Set ℝ) (g : ZMod 2) : Set ℝ := if g = 0 then M else J

/-- The data of §6: a source, its safe part with `1 ∈ M`, the least positive time. -/
structure Src (M J : Set ℝ) (a τ : ℝ) : Prop where
  closed : IsClosed M
  nonneg : ∀ t ∈ M, 0 ≤ t
  zero : (0 : ℝ) ∈ M
  one : (1 : ℝ) ∈ M
  add : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M
  safe : ∀ t, t ∈ J ↔ t ∈ M ∧ 1 - t ∉ M
  a_pos : 0 < a
  a_mem : a ∈ M
  least : ∀ t ∈ M, 0 < t → a ≤ t
  τ_le : ∀ t ∈ J, τ ≤ t
  τ_near : ∀ ε > 0, ∃ b ∈ J, b < τ + ε

namespace Src
variable {M J : Set ℝ} {a τ : ℝ} (h : Src M J a τ)
include h

theorem sub : J ⊆ M := fun t ht => ((h.safe t).1 ht).1

theorem addJ {x y : ℝ} (hx : x ∈ J) (hy : y ∈ M) : x + y ∈ J := by
  rw [h.safe] at hx ⊢
  refine ⟨h.add _ hx.1 _ hy, fun hc => hx.2 ?_⟩
  have := h.add _ hy _ hc
  convert this using 1; ring

theorem one_not : (1 : ℝ) ∉ J := fun hc => ((h.safe 1).1 hc).2 (by simpa using h.zero)

theorem zero_not : (0 : ℝ) ∉ J := fun hc => ((h.safe 0).1 hc).2 (by simpa using h.one)

theorem a_le_τ : a ≤ τ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, hb, hbτ⟩ := h.τ_near ε hε
  have hbM := h.sub hb
  have hb0 : b ≠ 0 := fun e => h.zero_not (e ▸ hb)
  linarith [h.least b hbM (lt_of_le_of_ne (h.nonneg b hbM) hb0.symm)]

theorem measJ : MeasurableSet J := by
  have : J = M ∩ {t : ℝ | 1 - t ∉ M} := by ext t; exact h.safe t
  rw [this]
  exact h.closed.measurableSet.inter
    (h.closed.measurableSet.preimage (measurable_const.sub measurable_id)).compl

/-- The original pair `(M, J)`. -/
theorem wpair : WPair M J where
  measA := h.closed.measurableSet
  measB := h.measJ
  nonneg := h.nonneg
  sub := h.sub
  zero := h.zero
  addA := h.add
  addB _ hx _ hy := h.addJ hx hy
  avoid := h.one_not

theorem comp : Comp (cmpl (layers M J) 1) 1 := by
  apply cmpl_comp
  · intro g t
    fin_cases g
    · exact h.nonneg t
    · exact fun ht => h.nonneg t (h.sub ht)
  · intro g
    fin_cases g
    · exact h.closed.measurableSet
    · exact h.measJ
  · exact h.zero
  · intro g g' x y
    fin_cases g <;> fin_cases g'
    · exact fun hx hy => h.add _ hx _ hy
    · exact fun hx hy => by rw [add_comm x]; exact h.addJ hy hx
    · exact fun hx hy => h.addJ hx hy
    · exact fun hx hy => h.add _ (h.sub hx) _ (h.sub hy)
  · exact h.one_not

theorem layers_nonneg : ∀ (g : ZMod 2) t, t ∈ layers M J g → 0 ≤ t := by
  intro g t ht
  fin_cases g
  · exact h.nonneg t ht
  · exact h.nonneg t (h.sub ht)

/-- The completed pair. -/
theorem cpair : WPair (cmpl (layers M J) 1 0) (cmpl (layers M J) 1 1) where
  measA := h.comp.meas 0
  measB := h.comp.meas 1
  nonneg := h.comp.nonneg 0
  sub := by
    intro t ht
    by_cases h2 : t ≤ 1 / 2
    · exact (cmpl_low h2).2 (h.sub ((cmpl_low h2).1 ht))
    · rw [not_le] at h2
      refine (cmpl_high h2).2 fun hc => (cmpl_high h2).1 ht (h.sub hc)
  zero := h.comp.origin
  addA x hx y hy := h.comp.add 0 0 x y hx hy
  addB x hx y hy := h.comp.add 1 0 x y hx hy
  avoid := h.comp.avoid

omit h in
theorem _root_.Erdos361.Paper.Scalar.mass_two (X : ZMod 2 → Set ℝ) (t : ℝ) :
    prefixMass X t = (intervalMass (X 0) t + intervalMass (X 1) t) / 2 := by
  have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := rfl
  simp [prefixMass, this]

/-- The window case `3τ ≤ 1 + 2a`: the completed family is clocked. -/
theorem clocked (ha2 : a ≤ 1 / 2) (hτ2 : τ < 1 / 2) (h3 : 3 * τ ≤ 1 + 2 * a) :
    Clocked (cmpl (layers M J) 1) 1 a := by
  refine { toComp := h.comp, pos := h.a_pos, half := ha2, root := ⟨0, (cmpl_low ha2).2 h.a_mem⟩,
           least := ?_, full := fun g t ht => cmpl_full h.layers_nonneg g ht, window := ?_ }
  · intro g t ht ht0
    by_cases h2 : t ≤ 1 / 2
    · have := (cmpl_low h2).1 ht
      fin_cases g
      · exact h.least t this ht0
      · exact h.least t (h.sub this) ht0
    · linarith [not_le.1 h2]
  intro s σ hsσ hs0 hs2 x y hx hy hxy
  set A := cmpl (layers M J) 1 0 with hA
  set B := cmpl (layers M J) 1 1 with hB
  have hP : WPair A B := h.cpair
  have hsA : s ∈ A := by
    fin_cases σ
    · exact hsσ
    · exact hP.sub hsσ
  have hs1 : a ≤ s := h.least s ((cmpl_low hs2).1 hsA) hs0
  have hτ0 : 0 < τ := h.a_pos.trans_le h.a_le_τ
  -- `h` vanishes up to `τ`
  have hz (t : ℝ) (ht : t ≤ τ) : wnd B s t = 0 := by
    have hm : intervalMass B t = 0 := by
      have hsub : B ∩ Icc 0 t ⊆ {τ} := by
        intro r hr
        have := (cmpl_low (by linarith [hr.2.2])).1 hr.1
        exact le_antisymm (hr.2.2.trans ht) (h.τ_le r this)
      have : volume (B ∩ Icc 0 t) = 0 :=
        le_antisymm ((measure_mono hsub).trans_eq (measure_singleton _)) zero_le
      simp [intervalMass, this]
    have := intervalMass_mono B (show t - s ≤ t by linarith)
    have := intervalMass_nonneg B (t - s)
    unfold wnd
    linarith
  have hnear (ε : ℝ) (hε : 0 < ε) : ∃ b ∈ B, b < τ + ε := by
    obtain ⟨b, hb, hbτ⟩ := h.τ_near (min ε (1 / 2 - τ)) (lt_min hε (by linarith))
    have h1 := min_le_left ε (1 / 2 - τ)
    have h2 := min_le_right ε (1 / 2 - τ)
    exact ⟨b, (cmpl_low (by linarith)).2 hb, by linarith⟩
  have hJ {u x y : ℝ} (hu : τ ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : u + x + y ≤ 1 + s) :
      wnd B s u + wnd A s x + wnd A s y ≤ s := by
    have h1 := hP.window hs0 hsA hnear hu hx (by linarith)
    have h2 := hP.window hs0 hsA hnear (u := u + x) (by linarith) hy hL
    linarith [wnd_le B hs0.le (u + x + y)]
  have hle (t : ℝ) : wnd B s t ≤ wnd A s t := by
    rw [wnd_eq hP.measB (fun t ht => hP.nonneg t (hP.sub ht)) hs0.le,
      wnd_eq hP.measA hP.nonneg hs0.le]
    exact ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt (by simp)).ne
      (measure_mono (inter_subset_inter_left _ hP.sub))
  -- the last pair when all three times are below `τ`
  have hlow {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : t + u + v = 1 + s)
      (hvτ : v ≤ τ) : wnd A s t + wnd A s u ≤ s + τ - v := by
    have hB0 := wnd_nonneg B hs0.le τ
    rcases le_total (τ - v) t with hc | hc
    · have := hJ le_rfl (x := t - (τ - v)) (by linarith) hu (by linarith)
      linarith [wnd_up A s (show t - (τ - v) ≤ t by linarith)]
    · have := hJ le_rfl (x := 0) (y := u - (τ - v - t)) le_rfl (by linarith) (by linarith)
      linarith [wnd_up A s (show 0 ≤ t from ht),
        wnd_up A s (show u - (τ - v - t) ≤ u by linarith)]
  have triple {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : t + u + v = 1 + s) :
      (wnd A s t + wnd B s t) + (wnd A s u + wnd B s u) + (wnd A s v + wnd B s v) ≤ 2 * s := by
    have two : ∀ {t u v : ℝ}, 0 ≤ t → 0 ≤ u → 0 ≤ v → t + u + v = 1 + s → τ ≤ t → τ ≤ u →
        (wnd A s t + wnd B s t) + (wnd A s u + wnd B s u) + (wnd A s v + wnd B s v) ≤ 2 * s := by
      intro t u v ht hu hv hsum h1 h2
      linarith [hJ h1 hu hv (by linarith), hJ h2 ht hv (by linarith), hle v]
    have one : ∀ {t u v : ℝ}, 0 ≤ t → 0 ≤ u → 0 ≤ v → t + u + v = 1 + s → τ ≤ t → u ≤ τ → v ≤ τ →
        (wnd A s t + wnd B s t) + (wnd A s u + wnd B s u) + (wnd A s v + wnd B s v) ≤ 2 * s := by
      intro t u v ht hu hv hsum h1 h2 h3
      linarith [hJ h1 hu hv (by linarith), hz u h2, hz v h3, wnd_le A hs0.le t]
    rcases le_total τ t with h1 | h1 <;> rcases le_total τ u with h2 | h2 <;>
      rcases le_total τ v with h3' | h3'
    · exact two ht hu hv hsum h1 h2
    · exact two ht hu hv hsum h1 h2
    · linarith [two ht hv hu (by linarith) h1 h3']
    · exact one ht hu hv hsum h1 h2 h3'
    · linarith [two hu hv ht (by linarith) h2 h3']
    · linarith [one hu ht hv (by linarith) h2 h1 h3']
    · linarith [one hv ht hu (by linarith) h3' h1 h2]
    · linarith [hlow ht hu hv hsum h3', hlow ht hv hu (by linarith) h2,
        hlow hu hv ht (by linarith) h1, hz t h1, hz u h2, hz v h3']
  have hg (t : ℝ) : prefixMass (cmpl (layers M J) 1) t - prefixMass (cmpl (layers M J) 1) (t - s) =
      (wnd A s t + wnd B s t) / 2 := by
    rw [mass_two, mass_two]; unfold wnd; ring
  have hT := triple hx hy (v := 1 + s - (x + y)) (by linarith) (by ring)
  have r1 := reflection_all h.comp (fun g t => cmpl_full h.layers_nonneg g) (1 + s - (x + y))
  have r2 := reflection_all h.comp (fun g t => cmpl_full h.layers_nonneg g) (1 - (x + y))
  have e1 : 1 - (1 + s - (x + y)) = x + y - s := by ring
  have e2 : 1 - (1 - (x + y)) = x + y := by ring
  have hv := hg (1 + s - (x + y))
  have e3 : 1 + s - (x + y) - s = 1 - (x + y) := by ring
  rw [e1] at r1
  rw [e2] at r2
  rw [e3] at hv
  rw [hg x, hg y]
  linarith

/-- §6, the window case. -/
theorem window_case {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (hτd : τ < d)
    (h3 : 3 * τ ≤ 1 + 2 * a) : intervalMass M d + intervalMass J d ≤ 2 * envelope d := by
  have hc := h.clocked (by linarith [h.a_le_τ]) (by linarith) h3
  have hb := hc.bound hd hd2
  rw [cmpl_mass hd2, mass_two] at hb
  have e0 : layers M J 0 = M := rfl
  have e1 : layers M J 1 = J := rfl
  rw [e0, e1] at hb
  linarith

end Src

end Erdos361.Paper.Scalar
end
