module
public import Shortcut.W8LOW.Low.Slope
public import Shortcut.W8LOW.Low.Norm
public import Shortcut.W8LOW.WL.Word

@[expose] public section


/-!
# `lem:cj-familyword` / `lem:cj-winquot` (e) at model level: the familyword avoidance `hfam`

If `ν ∈ jA(t) + ⟨σ⟩` with `(j+2)t ≤ 1+a`, the points realising it form a word of time `≤ jt` with letters
`≤ t`; by `lem:cj-wordlaw` + `prop:cj-windowlaw` (copied as `WL.CoreJiaRankWordClock.word_minimum_bound`) the
grade lift has mass `≤ S(d) ≤ bound(X)`, so the model is paid. Hence an unpaid model satisfies `FamAvoid` for all
legal `(j,t)`.

We use the hypothesis `hz0` (time `0` only in the bottom layer at label `0`, a clause of `def:cj-reduced`), so the
zero-time quotient of lem:cj-wordpay (lem:w0-quotient) is not needed.
-/

set_option autoImplicit false

noncomputable section

open Set Finset
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract
open Shortcut.W8LOW.WL.CoreJiaRankWordClock

section Gen
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

/-- a point of `jA(t)` is the label of a word of `j` letters with times in `[0,t]` -/
theorem mem_repl_sum (t : ℝ) : ∀ (j : ℕ) (g : Q), g ∈ ((List.replicate j t).map (At Ω)).sum →
    ∃ w : List (ℝ × Q), w.length = j ∧ (∀ p ∈ w, p.1 ∈ Ω p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ t) ∧ label w = g
  | 0, g, hg => by
    simp only [List.replicate_zero, List.map_nil, List.sum_nil, Finset.mem_zero] at hg
    exact ⟨[], rfl, by simp, by simp [hg]⟩
  | j + 1, g, hg => by
    simp only [List.replicate_succ, List.map_cons, List.sum_cons] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hg
    obtain ⟨w, hl, hw, hlab⟩ := mem_repl_sum t j y hy
    unfold At at hx
    obtain ⟨s, hs, hs0, hst⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨(s, x) :: w, by simp [hl], ?_, by simp [hlab]⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hs, hs0, hst⟩
    · exact hw p hp

theorem time_le (w : List (ℝ × Q)) {t : ℝ} (h : ∀ p ∈ w, p.1 ≤ t) : time w ≤ w.length * t := by
  induction w with
  | nil => simp
  | cons p w ih =>
    simp only [time_cons, List.length_cons]
    have := h p (by simp)
    have := ih (fun z hz => h z (by simp [hz]))
    push_cast
    linarith

/-- **lem:cj-familyword** for an admissible family with zero time only at label `0`: if `ν ∈ jA(t)+⟨σ⟩` and
`(j+2)t ≤ 1+a`, then `μ(Ω;d) ≤ S(d)` for `0 < d ≤ 1/2` -/
theorem familyword {ν σ : Q} (hΩ : TargetAdmissible Ω ν) (hz : ∀ g : Q, (0 : ℝ) ∈ Ω g → g = 0)
    {a : ℝ} (ha : 0 < a) (hσ : a ∈ Ω σ) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x)
    {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (hjt : (j + 2) * t ≤ 1 + a) (hν : ¬ FamAvoid Ω σ ν j t)
    {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) : prefixMass Ω d ≤ envelope d := by
  unfold FamAvoid at hν
  push Not at hν
  obtain ⟨g, hg, c, hc, hgc⟩ := Finset.mem_add.mp hν
  obtain ⟨w, hl, hw, hlab⟩ := mem_repl_sum t j g hg
  rw [mem_cyc] at hc
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hc
  refine word_minimum_bound hΩ hz ha hσ hleast w (fun p hp => (hw p hp).1) (v := t)
    (fun p hp => (hw p hp).2.2) k (by rw [hlab, hk, hgc]) ?_ hd hd2
  have := time_le w (fun p hp => (hw p hp).2.2)
  rw [hl] at this
  linarith

end Gen

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

/-- zero time in the grade lift only at the origin, from the reduced-model clause -/
theorem lift_hz (X : Model q ℓ) (hz0 : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0) :
    ∀ x : ZMod q × ZMod ℓ, (0 : ℝ) ∈ lift X x → x = 0 := by
  rintro ⟨g, y⟩ h
  obtain ⟨h1, h2⟩ := hz0 _ _ h
  rw [ZMod.val_eq_zero] at h1
  exact Prod.ext h2 h1

/-- **lem:cj-winquot (e)** at model level: an unpaid model (zero time only at the origin) satisfies the
familyword avoidance `hfam` of `Low.model_sys` / `Low.unirec_paid` -/
theorem hfam_of_unpaid (X : Model q ℓ) (hu : ¬ X.Paid) (hz0 : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0)
    {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ)
    (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) :
    ∀ (j : ℕ) (t : ℝ), 0 ≤ t → (j + 2) * t ≤ 1 + a → FamAvoid (lift X) (ρ, 0) (X.eta, -1) j t := by
  intro j t ht hjt
  by_contra hν
  have hK := lift_clock X ha had hρ hleast
  have h := familyword hK.adm (lift_hz X hz0) ha hK.root hK.least ht hjt hν X.positive X.half
  rw [prefixMass_lift] at h
  exact hu (h.trans (env_le_bound X))

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.familyword
#print axioms Shortcut.W8LOW.Low.hfam_of_unpaid
