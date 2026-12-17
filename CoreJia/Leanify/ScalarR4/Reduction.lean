module
public import Leanify.ScalarR4.Source
public import Leanify.ScalarR4.Envelope
public import Leanify.B5.Defs

@[expose] public section


/-!
# ScalarR4 · Reduction: `ScalarRelM1S` from the three anchor statements

UNIFIED_PROOF §7.  An *anchor* `(d₀, B₀)` is the statement
`∀ M, T(d₀) > 0 → F(d₀) + T(d₀) ≤ B₀`.  The three anchors of the round-4 package are
`(23/60, 1/6)`, `(59/140, 1/5)`, `(37/84, 3/14)`.

* left plateau: `d ≤ d₀`, `T(d) > 0` ⇒ `V(d) ≤ V(d₀) ≤ B₀` (monotonicity);
* right line:  `d₀ ≤ d ≤ 1/2`, `T(d) > 0` ⇒ `V(d) ≤ B₀ + 2(d - d₀)`, using
  - `T(d₀) > 0`: anchor + 1-Lipschitz `F`, `T`;
  - `T(d₀) = 0` (late birth): an actual safe point `j ∈ (d₀, d]` and `birth_bound`,
    `V(d) ≤ 2d - d₀ - (j+1)/6 ≤ 2d - (7d₀+1)/6`, which is `≤ B₀ + 2(d-d₀)` as soon as
    `(5d₀-1)/6 ≤ B₀` (margins `1/72, 13/840, 1/72`).

The minimum of the three plateau/line pairs is `B(d)`, and `B ≤ 2E` from the bands
`M₃, M₅, M₇, M₂` (`Envelope.lean`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open CoreJiaR7 Erdos361.W0Contract

/-- An anchor statement at `(d₀, B₀)`. -/
def Anchor (d0 B0 : ℝ) : Prop :=
  ∀ M : Unit → Set ℝ, RelSource M → 0 < Tm M d0 → Fm M d0 + Tm M d0 ≤ B0

/-- **Named Prop (anchor 23/60).** Package `anchor_23_60/THEOREM.md`. -/
def Anchor23_60 : Prop := Anchor (23 / 60) (1 / 6)
/-- **Named Prop (anchor 59/140).** Package `anchor_59_140/THEOREM.md`. -/
def Anchor59_140 : Prop := Anchor (59 / 140) (1 / 5)
/-- **Named Prop (anchor 37/84).** Package `anchor_37_84/THEOREM.md`. -/
def Anchor37_84 : Prop := Anchor (37 / 84) (3 / 14)

/-- Left plateau. -/
theorem plateau {d0 B0 : ℝ} (hA : Anchor d0 B0) {M : Unit → Set ℝ} (hM : RelSource M)
    {d : ℝ} (hd : d ≤ d0) (hT : 0 < Tm M d) : Fm M d + Tm M d ≤ B0 := by
  have h1 : Fm M d ≤ Fm M d0 := intervalMass_mono _ hd
  have h2 : Tm M d ≤ Tm M d0 := intervalMass_mono _ hd
  linarith [hA M hM (lt_of_lt_of_le hT h2)]

/-- Right line, including late birth. -/
theorem propagate {d0 B0 : ℝ} (hA : Anchor d0 B0) (h13 : 1 / 3 ≤ d0)
    (hmargin : (5 * d0 - 1) / 6 ≤ B0) {M : Unit → Set ℝ} (hM : RelSource M)
    {d : ℝ} (hd : d0 ≤ d) (hd2 : d ≤ 1 / 2) (hT : 0 < Tm M d) :
    Fm M d + Tm M d ≤ B0 + 2 * (d - d0) := by
  by_cases h0 : 0 < Tm M d0
  · have := hA M hM h0
    have h1 : Fm M d ≤ Fm M d0 + (d - d0) := intervalMass_lip _ hd
    have h2 : Tm M d ≤ Tm M d0 + (d - d0) := intervalMass_lip _ hd
    linarith
  · have hT0 : Tm M d0 = 0 := le_antisymm (not_lt.mp h0) (intervalMass_nonneg _ _)
    obtain ⟨j, hjJ, hj0, hjd⟩ := exists_mem_of_lt (safe M 0 ()) (d0 := d0) (d := d)
      (by change Tm M d0 < Tm M d; rw [hT0]; exact hT)
    have hb := birth_bound hM hjJ (by linarith) (by linarith)
    have h1 : Fm M d ≤ Fm M j + (d - j) := intervalMass_lip _ hjd
    have h2 : Tm M d ≤ Tm M j + (d - j) := intervalMass_lip _ hjd
    have h3 : Tm M j ≤ Tm M d0 + (j - d0) := intervalMass_lip _ hj0.le
    linarith

/-- The three anchors give `V ≤ 2E` on `[1/3,1/2]` whenever `T(d) > 0`. -/
theorem score_le_two_envelope (h23 : Anchor23_60) (h59 : Anchor59_140) (h37 : Anchor37_84)
    {M : Unit → Set ℝ} (hM : RelSource M) {d : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2)
    (hT : 0 < Tm M d) : Fm M d + Tm M d ≤ 2 * envelope d := by
  rcases le_total d (23 / 60) with ha | ha
  · -- `[1/3, 23/60]`: `1/6` (`M₃`)
    linarith [plateau h23 hM ha hT, envelope_ge_M3 hd1]
  rcases le_total d (2 / 5) with hb | hb
  · -- `[23/60, 2/5]`: `2d - 3/5` (`M₅`)
    have := propagate h23 (by norm_num) (by norm_num) hM ha hd2 hT
    have hE := envelope_ge_M5 hd1
    rw [min_eq_left hb] at hE
    linarith
  rcases le_total d (59 / 140) with hc | hc
  · -- `[2/5, 59/140]`: `1/5` (`M₅`)
    have hE := envelope_ge_M5 hd1
    rw [min_eq_right hb] at hE
    linarith [plateau h59 hM hc hT]
  rcases le_total d (3 / 7) with hdd | hdd
  · -- `[59/140, 3/7]`: `2d - 9/14` (`M₇`)
    have := propagate h59 (by norm_num) (by norm_num) hM hc hd2 hT
    have hE := envelope_ge_M7 (d := d) (by linarith)
    rw [min_eq_left hdd] at hE
    linarith
  rcases le_total d (37 / 84) with he | he
  · -- `[3/7, 37/84]`: `3/14` (`M₇`)
    linarith [plateau h37 hM he hT, Leanify.Exit3.envelope_ge_three_28 hdd]
  · -- `[37/84, 1/2]`: `2d - 2/3` (`M₂`)
    have := propagate h37 (by norm_num) (by norm_num) hM he hd2 hT
    linarith [Leanify.Exit3.envelope_ge_sub_third hd1 hd2]

theorem envelope_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ envelope d :=
  (intervalMass_nonneg (gamma 0) d).trans (Leanify.Exit3.le_envelope hd)

/-- **Phase A reduction.** `ScalarRelM1S` from the three named anchor Props. -/
theorem scalarRelM1S_of_anchors (h23 : Anchor23_60) (h59 : Anchor59_140)
    (h37 : Anchor37_84) : Leanify.B5.ScalarRelM1S := by
  intro d hd1 hd2
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (hx | ⟨M, hM, hT, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hx]; exact envelope_nonneg (by linarith)
  · simp only [prefixMass_unit] at hT ⊢
    have := score_le_two_envelope h23 h59 h37 hM hd1 hd2 hT
    unfold Fm Tm at this
    linarith

/-- The three remaining named inputs, bundled. -/
def AnchorInputs : Prop := Anchor23_60 ∧ Anchor59_140 ∧ Anchor37_84

/-- **Deliverable (conditional on the three anchor Props).** -/
theorem scalarRelM1S (h : AnchorInputs) : Leanify.B5.ScalarRelM1S :=
  scalarRelM1S_of_anchors h.1 h.2.1 h.2.2

end Leanify.ScalarR4
