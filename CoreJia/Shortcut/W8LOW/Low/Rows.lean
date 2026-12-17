module
public import Shortcut.W8LOW.Low.Class

@[expose] public section


/-! # W8LOW: lem:cj-d23-classrows (a)–(g) and lem:cj-d23-threeword on an arbitrary finite Abelian group

Standing hypotheses (`Clock`): `Ω` target-admissible on `Q` with target `ν`, first clock `(a,σ)` (`a > 0` is the
least positive time, `a ∈ Ω_σ`), `a ≤ d`; `H ≤ Q` with `σ ∈ H`, `I = [Q:H]`.

* birth `β_y = inf ({d} ∪ {x ∈ (0,d] : x ∈ Ω_g, g ∈ y})` (`birth`),
* half time `θ_y = inf ({d} ∪ {v ∈ (0,d] : str(y;v) > a/(2I)})` (`half`),
* class score `φ_y = I·sc(y;d)` (`phi`), end occupancy `o_y = I·str(y;d)/a` (`occ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set

namespace Shortcut.W8LOW.Low

open Erdos361.Final

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- standing hypotheses of §8.7: admissible family with first clock `(a, σ)` and `a ≤ d` -/
structure Clock (Ω : Q → Set ℝ) (ν σ : Q) (a d : ℝ) : Prop where
  adm : TargetAdmissible Ω ν
  ha : 0 < a
  had : a ≤ d
  root : a ∈ Ω σ
  least : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x

section Defs
variable (Ω : Q → Set ℝ) (a d : ℝ) (H : AddSubgroup Q)

/-- active class: some label has a point in `[0,d]` -/
def Active (y : Q ⧸ H) : Prop := ∃ g ∈ lab H y, ∃ e ∈ Ω g, e ≤ d

/-- half-full class -/
def HalfFull (y : Q ⧸ H) : Prop := ∃ v, 0 < v ∧ v ≤ d ∧ a / (2 * H.index) < str Ω a H y v

def birthSet (y : Q ⧸ H) : Set ℝ := insert d {x | 0 < x ∧ x ≤ d ∧ ∃ g ∈ lab H y, x ∈ Ω g}

/-- birth `β_y` -/
def birth (y : Q ⧸ H) : ℝ := sInf (birthSet Ω d H y)

def halfSet (y : Q ⧸ H) : Set ℝ := insert d {v | 0 < v ∧ v ≤ d ∧ a / (2 * H.index) < str Ω a H y v}

/-- half time `θ_y` -/
def half (y : Q ⧸ H) : ℝ := sInf (halfSet Ω a d H y)

/-- class score `φ_y = I·sc_H(y;d)` -/
def phi (y : Q ⧸ H) : ℝ := H.index * sc Ω H y d

/-- end occupancy `o_y = I·str_H(y;d)/a` -/
def occ (y : Q ⧸ H) : ℝ := H.index * str Ω a H y d / a

end Defs

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

theorem birthSet_bdd (hd : 0 ≤ d) (y : Q ⧸ H) : BddBelow (birthSet Ω d H y) :=
  ⟨0, fun x hx => hx.elim (fun h => h ▸ hd) (fun h => h.1.le)⟩

theorem halfSet_bdd (hd : 0 ≤ d) (y : Q ⧸ H) : BddBelow (halfSet Ω a d H y) :=
  ⟨0, fun x hx => hx.elim (fun h => h ▸ hd) (fun h => h.1.le)⟩

theorem birth_le (hd : 0 ≤ d) (y : Q ⧸ H) : birth Ω d H y ≤ d :=
  csInf_le (birthSet_bdd hd y) (mem_insert _ _)

theorem le_birth (C : Clock Ω ν σ a d) (y : Q ⧸ H) : a ≤ birth Ω d H y :=
  le_csInf ⟨d, mem_insert _ _⟩ fun x hx =>
    hx.elim (fun h => h ▸ C.had) (fun ⟨h0, _, g, _, hx⟩ => C.least g x hx h0)

theorem birth_le_of (hd : 0 ≤ d) {y : Q ⧸ H} {g : Q} (hg : g ∈ lab H y) {x : ℝ} (hx : x ∈ Ω g)
    (h0 : 0 < x) (hxd : x ≤ d) : birth Ω d H y ≤ x :=
  csInf_le (birthSet_bdd hd y) (Or.inr ⟨h0, hxd, g, hg, hx⟩)

theorem half_le (hd : 0 ≤ d) (y : Q ⧸ H) : half Ω a d H y ≤ d :=
  csInf_le (halfSet_bdd hd y) (mem_insert _ _)

/-- (P1), positive form: below `d` the birth is approached by positive points. -/
theorem birth_approx (hd : 0 ≤ d) (y : Q ⧸ H) {ε : ℝ} (hε : 0 < ε) (hle : birth Ω d H y + ε ≤ d) :
    ∃ g ∈ lab H y, ∃ x ∈ Ω g, 0 < x ∧ x ≤ d ∧ x < birth Ω d H y + ε := by
  obtain ⟨x, hxS, hx⟩ := exists_lt_of_csInf_lt (s := birthSet Ω d H y) ⟨d, mem_insert _ _⟩
    (show sInf (birthSet Ω d H y) < birth Ω d H y + ε by unfold birth; linarith)
  rcases hxS with rfl | ⟨h0, hxd, g, hg, hxΩ⟩
  · linarith
  · exact ⟨g, hg, x, hxΩ, h0, hxd, hx⟩

/-- (P1) for an active class. -/
theorem birth_approx' (hd : 0 ≤ d) {y : Q ⧸ H} (hy : Active Ω d H y) {ε : ℝ} (hε : 0 < ε)
    (hn : ∀ g x, x ∈ Ω g → 0 ≤ x) :
    ∃ g ∈ lab H y, ∃ x ∈ Ω g, 0 ≤ x ∧ x ≤ d ∧ x < birth Ω d H y + ε := by
  by_cases hle : birth Ω d H y + ε ≤ d
  · obtain ⟨g, hg, x, hx, h0, hxd, hlt⟩ := birth_approx hd y hε hle
    exact ⟨g, hg, x, hx, h0.le, hxd, hlt⟩
  · obtain ⟨g, hg, e, he, hed⟩ := hy
    exact ⟨g, hg, e, he, hn g e he, hed, by linarith⟩

/-- (P2): the half time of a half-full class is approached by half-full witnesses. -/
theorem half_approx (hd : 0 ≤ d) {y : Q ⧸ H} (hy : HalfFull Ω a d H y) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, 0 < v ∧ v ≤ d ∧ a / (2 * H.index) < str Ω a H y v ∧ v < half Ω a d H y + ε := by
  by_cases hle : half Ω a d H y + ε ≤ d
  · obtain ⟨x, hxS, hx⟩ := exists_lt_of_csInf_lt (s := halfSet Ω a d H y) ⟨d, mem_insert _ _⟩
      (show sInf (halfSet Ω a d H y) < half Ω a d H y + ε by unfold half; linarith)
    rcases hxS with rfl | ⟨h0, hxd, hs⟩
    · linarith
    · exact ⟨x, h0, hxd, hs, hx⟩
  · obtain ⟨v, h0, hvd, hs⟩ := hy
    exact ⟨v, h0, hvd, hs, by linarith⟩

/-- below the half time the strip is at most `a/(2I)` -/
theorem str_le_of_lt_half (hd : 0 ≤ d) (y : Q ⧸ H) {s : ℝ} (hs0 : 0 < s) (hs : s < half Ω a d H y) :
    str Ω a H y s ≤ a / (2 * H.index) := by
  by_contra hc
  push Not at hc
  have := csInf_le (halfSet_bdd (a := a) (Ω := Ω) hd y)
    (Or.inr ⟨hs0, (hs.trans_le (half_le hd y)).le, hc⟩)
  unfold half at hs
  linarith

/-- class area below `d` is at most `max(0, v - β_y)` -/
theorem area_birth (hd : 0 ≤ d) (y : Q ⧸ H) {v : ℝ} (hvd : v ≤ d) :
    (H.index : ℝ) * sc Ω H y v ≤ max 0 (v - birth Ω d H y) :=
  classarea_i H y fun g hg x hx h0 hxv => birth_le_of hd hg hx h0 (hxv.trans hvd)

/-! ### (a)–(g) -/


/-- two classes with `β_y + β_w < d` have positive points summing below `d + 2ε` -/
theorem birth_pair (C : Clock Ω ν σ a d) (y w : Q ⧸ H) (hlt : birth Ω d H y + birth Ω d H w < d) {ε : ℝ}
    (hε : 0 < ε) (hε' : birth Ω d H y + birth Ω d H w + 2 * ε ≤ d) :
    ∃ g ∈ lab H (y + w), ∃ x ∈ Ω g, 0 < x ∧ x ≤ d ∧ x < birth Ω d H y + birth Ω d H w + 2 * ε := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hy := le_birth (H := H) C y
  have hw := le_birth (H := H) C w
  obtain ⟨g, hg, s, hs, hs0, _, hsl⟩ := birth_approx (Ω := Ω) hd y hε (by linarith [C.ha])
  obtain ⟨g', hg', t, ht, ht0, _, htl⟩ := birth_approx (Ω := Ω) hd w hε (by linarith [C.ha])
  refine ⟨g + g', ?_, s + t, C.adm.additive _ _ _ _ hs ht, by linarith, by linarith, by linarith⟩
  rw [mem_lab] at hg hg' ⊢
  rw [QuotientAddGroup.mk_add, hg, hg']

/-- **classrows (a)**, subadditivity of births -/
theorem rows_a2 (C : Clock Ω ν σ a d) (y w : Q ⧸ H) :
    birth Ω d H (y + w) ≤ birth Ω d H y + birth Ω d H w := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  by_cases hlt : birth Ω d H y + birth Ω d H w < d
  · apply le_of_forall_pos_lt_add
    intro ε hε
    set δ := min (ε / 3) ((d - (birth Ω d H y + birth Ω d H w)) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ ε / 3 := min_le_left _ _
    have hδ2 : δ ≤ (d - (birth Ω d H y + birth Ω d H w)) / 2 := min_le_right _ _
    obtain ⟨g, hg, x, hx, h0, hxd, hxl⟩ := birth_pair C y w hlt hδ (by linarith)
    have := birth_le_of hd hg hx h0 hxd
    linarith
  · push Not at hlt
    exact (birth_le hd _).trans hlt

/-- **classrows (a)**, last part: `0 ≤ φ_y ≤ d - β_y` -/
theorem rows_a3 (C : Clock Ω ν σ a d) (y : Q ⧸ H) :
    0 ≤ phi Ω d H y ∧ phi Ω d H y ≤ d - birth Ω d H y := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (sc_nonneg H y d), ?_⟩
  have := area_birth (Ω := Ω) hd y le_rfl
  rwa [max_eq_right (by linarith [birth_le (Ω := Ω) (H := H) hd y])] at this

/-- every half-full witness `v` has `v > β_y + a/2` -/
theorem witness_gt (C : Clock Ω ν σ a d) (y : Q ⧸ H) {v : ℝ} (hvd : v ≤ d)
    (hs : a / (2 * H.index) < str Ω a H y v) : birth Ω d H y + a / 2 < v := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hI := index_pos H
  have h1 : a / 2 < (H.index : ℝ) * str Ω a H y v := by
    have := mul_lt_mul_of_pos_left hs hI
    rwa [show (H.index : ℝ) * (a / (2 * H.index)) = a / 2 by field_simp] at this
  have h2 := sc_sub_sc C.adm C.ha.le H y v
  have h3 := area_birth (Ω := Ω) hd y hvd
  have h4 : 0 ≤ (H.index : ℝ) * sc Ω H y (v - a) := mul_nonneg hI.le (sc_nonneg H y _)
  have h5 : (H.index : ℝ) * str Ω a H y v ≤ max 0 (v - birth Ω d H y) := by
    rw [← h2, mul_sub]; linarith
  rcases le_total (v - birth Ω d H y) 0 with h | h
  · rw [max_eq_left h] at h5; linarith [C.ha]
  · rw [max_eq_right h] at h5; linarith

/-- `β_y ≤ θ_y` -/
theorem birth_le_half (C : Clock Ω ν σ a d) (y : Q ⧸ H) : birth Ω d H y ≤ half Ω a d H y := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  apply le_csInf ⟨d, mem_insert _ _⟩
  intro x hx
  rcases hx with rfl | ⟨_, hxd, hs⟩
  · exact birth_le hd y
  · have := witness_gt C y hxd hs; linarith [C.ha]

/-- **classrows (b)**: `θ_y ≤ d`, and `β_y + a/2 ≤ θ_y` for a half-full class -/
theorem rows_b (C : Clock Ω ν σ a d) (y : Q ⧸ H) :
    half Ω a d H y ≤ d ∧ (HalfFull Ω a d H y → birth Ω d H y + a / 2 ≤ half Ω a d H y) := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  refine ⟨half_le hd y, fun hy => ?_⟩
  apply le_csInf ⟨d, mem_insert _ _⟩
  intro x hx
  rcases hx with rfl | ⟨_, hxd, hs⟩
  · obtain ⟨v, _, hvd, hs⟩ := hy
    have := witness_gt C y hvd hs; linarith
  · exact (witness_gt C y hxd hs).le

/-- the half-slide bound up to the half time: `I·sc(y;θ_y) ≤ (θ_y - β_y)/2 + a/4` -/
theorem area_half (C : Clock Ω ν σ a d) (y : Q ⧸ H) :
    (H.index : ℝ) * sc Ω H y (half Ω a d H y) ≤ (half Ω a d H y - birth Ω d H y) / 2 + a / 4 := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  set θ := half Ω a d H y
  set β := birth Ω d H y
  have hβθ : β ≤ θ := birth_le_half C y
  have hθd : θ ≤ d := half_le hd y
  have hβa : a ≤ β := le_birth C y
  set F : ℝ → ℝ := fun v => (H.index : ℝ) * sc Ω H y v
  -- the slide below `θ`
  have hbelow : ∀ v', β ≤ v' → v' < θ → F v' ≤ (v' - β) / 2 + a / 4 := by
    intro v' hβv hv'
    apply slide_half F C.ha (b := β) (y := v')
    · intro v hv; exact area_birth hd y (by linarith)
    · intro v hβv' hvv
      have h1 := sc_sub_sc C.adm C.ha.le H y v
      have h2 := str_le_of_lt_half (Ω := Ω) (a := a) hd y (show 0 < v by linarith [C.ha]) (by linarith)
      have h3 : (H.index : ℝ) * str Ω a H y v ≤ a / 2 := by
        calc (H.index : ℝ) * str Ω a H y v ≤ H.index * (a / (2 * H.index)) := by
              gcongr
          _ = a / 2 := by field_simp [(index_pos H).ne']
      show (H.index : ℝ) * sc Ω H y v - H.index * sc Ω H y (v - a) ≤ a / 2
      rw [← mul_sub, h1]; exact h3
    · exact hβv
    · exact le_rfl
  rcases hβθ.lt_or_eq with hlt | heq
  · apply le_of_forall_pos_le_add
    intro ε hε
    set δ := min ε (θ - β)
    have hδ : 0 < δ := lt_min hε (by linarith)
    have h1 := hbelow (θ - δ) (by linarith [min_le_right ε (θ - β)]) (by linarith)
    have h2 := classarea_ii C.adm H y (show θ - δ ≤ θ by linarith)
    have : δ ≤ ε := min_le_left _ _
    show F θ ≤ _
    simp only [F] at h1 ⊢
    nlinarith
  · have := area_birth (Ω := Ω) hd y hθd
    rw [← heq, sub_self, max_self] at this
    rw [← heq]; linarith [C.ha]

/-- **classrows (c)**: `2φ_y + β_y + θ_y ≤ 2d + a/2` -/
theorem rows_c (C : Clock Ω ν σ a d) (y : Q ⧸ H) :
    2 * phi Ω d H y + birth Ω d H y + half Ω a d H y ≤ 2 * d + a / 2 := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have h1 := area_half C y
  have h2 := classarea_ii C.adm H y (half_le (Ω := Ω) (a := a) hd y)
  unfold phi
  nlinarith

/-- **classrows (d)**: a class that is not half-full has `φ_y ≤ d/2 - a/4` and `φ_y ≤ o_y d`. -/
theorem rows_d (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (y : Q ⧸ H) (hy : ¬ HalfFull Ω a d H y) :
    phi Ω d H y ≤ d / 2 - a / 4 ∧ phi Ω d H y ≤ occ Ω a d H y * d := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hI := index_pos H
  have hs : ∀ v, 0 < v → v ≤ d → str Ω a H y v ≤ a / (2 * H.index) := by
    intro v h0 hv; by_contra hc; push Not at hc; exact hy ⟨v, h0, hv, hc⟩
  refine ⟨classarea_iii' C.adm C.ha C.least H y C.had hs, ?_⟩
  set o := occ Ω a d H y
  have hoa : o * a = H.index * str Ω a H y d := by
    simp only [o, occ]; field_simp [C.ha.ne']
  have ho0 : 0 ≤ o := div_nonneg (mul_nonneg hI.le (str_nonneg H y d)) C.ha.le
  have ho1 : o ≤ 1 := by
    have h := hs d (by linarith [C.ha, C.had]) le_rfl
    have : (H.index : ℝ) * str Ω a H y d ≤ a / 2 := by
      calc (H.index : ℝ) * str Ω a H y d ≤ H.index * (a / (2 * H.index)) := by gcongr
        _ = a / 2 := by field_simp
    have : o * a ≤ 1 * a := by rw [hoa]; linarith [C.ha]
    exact le_of_mul_le_mul_right this C.ha
  apply classrows_d (fun v => (H.index : ℝ) * sc Ω H y v) C.ha ho0 ho1 (le_birth C y) (birth_le hd y)
  · intro v hv; exact area_birth hd y hv
  · intro v hβv hvd
    have h1 := sc_sub_sc C.adm C.ha.le H y v
    have h2 := classstrips_i C.adm C.ha.le C.root hσH y hvd
    show (H.index : ℝ) * sc Ω H y v - H.index * sc Ω H y (v - a) ≤ o * a
    rw [← mul_sub, h1, hoa]
    exact mul_le_mul_of_nonneg_left h2 hI.le

/-- **classrows (e)**: if `y + w` is not active then `β_y + β_w ≥ d`. -/
theorem rows_e (C : Clock Ω ν σ a d) (y w : Q ⧸ H) (hyw : ¬ Active Ω d H (y + w)) :
    d ≤ birth Ω d H y + birth Ω d H w := by
  by_contra hlt
  push Not at hlt
  obtain ⟨g, hg, x, hx, _, hxd, _⟩ := birth_pair C y w hlt (ε := (d - (birth Ω d H y + birth Ω d H w)) / 2)
    (by linarith) (by linarith)
  exact hyw ⟨g, hg, x, hx, hxd⟩

/-- a point `x ∈ Ω_g` shifts lengths: `|Ω_h ∩ (b,c]| ≤ |Ω_{h+g} ∩ (b+x, c+x]|` -/
theorem shift_pt {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν) {g : Q} {x : ℝ} (hx : x ∈ Ω g) (h : Q)
    (b c : ℝ) : (volume (Ω h ∩ Ioc b c)).toReal ≤ (volume (Ω (h + g) ∩ Ioc (b + x) (c + x))).toReal := by
  have hsub : (fun t => t + x) '' (Ω h ∩ Ioc b c) ⊆ Ω (h + g) ∩ Ioc (b + x) (c + x) := by
    rintro _ ⟨t, ⟨ht, hb, hc⟩, rfl⟩
    exact ⟨hΩ.additive _ _ _ _ ht hx, by linarith, by linarith⟩
  have hv : volume ((fun t => t + x) '' (Ω h ∩ Ioc b c)) = volume (Ω h ∩ Ioc b c) := by
    rw [image_add_right, measure_preimage_add_right]
  apply ENNReal.toReal_mono (vol_Ioc_ne_top _ _)
  rw [← hv]; exact measure_mono hsub

/-- translating a class by a label -/
theorem sum_lab_add {H : AddSubgroup Q} (y : Q ⧸ H) (g : Q) (f : Q → ℝ) :
    ∑ h ∈ lab H y, f (h + g) = ∑ h ∈ lab H (y + (g : Q ⧸ H)), f h := by
  apply Finset.sum_nbij' (fun h => h + g) (fun h => h - g)
  · intro h hh
    rw [mem_lab] at hh ⊢
    rw [QuotientAddGroup.mk_add, hh]
  · intro h hh
    rw [mem_lab] at hh ⊢
    rw [QuotientAddGroup.mk_sub, hh]; abel
  · intro h _; simp
  · intro h _; simp
  · intro h _; rfl

/-- a point `v ∈ Ω_g` (`g ∈ y`) moves strips: `str(z;u) ≤ str(z+y; u+v)` -/
theorem str_shift (C : Clock Ω ν σ a d) (z y : Q ⧸ H) {g : Q} (hg : g ∈ lab H y) {v : ℝ} (hv : v ∈ Ω g)
    (u : ℝ) : str Ω a H z u ≤ str Ω a H (z + y) (u + v) := by
  unfold str
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mem_lab] at hg
  calc ∑ h ∈ lab H z, (volume (win Ω a u h)).toReal
      ≤ ∑ h ∈ lab H z, (volume (Ω (h + g) ∩ Ioc (u + v - a) (u + v))).toReal := by
        apply Finset.sum_le_sum; intro h _
        have := shift_pt C.adm hv h (u - a) u
        unfold win
        rwa [show u - a + v = u + v - a by ring] at this
    _ = ∑ h ∈ lab H (z + y), (volume (win Ω a (u + v) h)).toReal := by
        rw [sum_lab_add z g (fun h => (volume (Ω h ∩ Ioc (u + v - a) (u + v))).toReal), hg]; rfl

/-- **classrows (f)**: if `z` is half-full and `z + y` is not, then `θ_z + β_y ≥ d`. -/
theorem rows_f (C : Clock Ω ν σ a d) (z y : Q ⧸ H) (hz : HalfFull Ω a d H z)
    (hzy : ¬ HalfFull Ω a d H (z + y)) : d ≤ half Ω a d H z + birth Ω d H y := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  by_contra hlt
  push Not at hlt
  set ε := (d - (half Ω a d H z + birth Ω d H y)) / 3
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨u, hu0, _, hus, hul⟩ := half_approx hd hz hε
  have hθ0 : 0 ≤ half Ω a d H z := le_trans (le_trans C.ha.le (le_birth C z)) (birth_le_half C z)
  obtain ⟨g, hg, v, hv, hv0, _, hvl⟩ := birth_approx (Ω := Ω) hd y hε (by simp only [ε]; linarith)
  apply hzy
  refine ⟨u + v, by linarith, by simp only [ε] at hul hvl; linarith, ?_⟩
  exact lt_of_lt_of_le hus (str_shift C z y hg hv u)

/-- points of active classes add up: for a list of active classes there is a point of the sum class
with time at most `Σ β + len·ε`. -/
theorem list_point (C : Clock Ω ν σ a d) {ε : ℝ} (hε : 0 < ε) :
    ∀ l : List (Q ⧸ H), (∀ y ∈ l, Active Ω d H y) →
      ∃ γ : Q, ∃ e ∈ Ω γ, (γ : Q ⧸ H) = l.sum ∧ e ≤ (l.map (birth Ω d H)).sum + l.length * ε
  | [], _ => ⟨0, 0, C.adm.origin, by simp, by simp⟩
  | y :: l, hl => by
    have hd : 0 ≤ d := C.ha.le.trans C.had
    obtain ⟨γ, e, he, hγ, hel⟩ := list_point C hε l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    obtain ⟨g, hg, x, hx, _, _, hxl⟩ := birth_approx' hd (hl y List.mem_cons_self) hε C.adm.nonnegative
    refine ⟨g + γ, x + e, C.adm.additive _ _ _ _ hx he, ?_, ?_⟩
    · rw [mem_lab] at hg
      rw [QuotientAddGroup.mk_add, hg, hγ, List.sum_cons]
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith

/-- **classrows (g)**: `z, w` half-full, `y_1..y_k` active, `z + w + Σ y_i = ν̄` ⇒
`θ_z + θ_w + Σ β_{y_i} ≥ 1 + a`. -/
theorem rows_g (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (z w : Q ⧸ H) (hz : HalfFull Ω a d H z)
    (hw : HalfFull Ω a d H w) (l : List (Q ⧸ H)) (hl : ∀ y ∈ l, Active Ω d H y)
    (hsum : z + w + l.sum = (ν : Q ⧸ H)) :
    1 + a ≤ half Ω a d H z + half Ω a d H w + (l.map (birth Ω d H)).sum := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  by_contra hlt
  push Not at hlt
  set S := half Ω a d H z + half Ω a d H w + (l.map (birth Ω d H)).sum
  set ε := (1 + a - S) / (l.length + 3)
  have hL : (0 : ℝ) < l.length + 3 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hL
  have hεL : ((l.length : ℝ) + 2) * ε < 1 + a - S := by
    have : ((l.length : ℝ) + 3) * ε = 1 + a - S := by simp only [ε]; field_simp
    nlinarith
  obtain ⟨vz, _, _, hsz, hvz⟩ := half_approx hd hz hε
  obtain ⟨vw, _, _, hsw, hvw⟩ := half_approx hd hw hε
  obtain ⟨γ, e, he, hγ, hel⟩ := list_point C hε l hl
  have hy : ((ν - γ : Q) : Q ⧸ H) = z + w := by
    rw [QuotientAddGroup.mk_sub, hγ, ← hsum]; abel
  have hst := classstrips_ii C.adm C.ha C.root hσH z w he hy (t := vz) (u := vw) (by nlinarith)
  have hI := index_pos H
  have : a / H.index = 2 * (a / (2 * H.index)) := by field_simp
  linarith

/-- **lem:cj-d23-threeword**: for `d ≤ 1/3`, `ν̄ ∉ Z + Z + A` (`Z` half-full, `A` active classes). -/
theorem threeword (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (hd3 : d ≤ 1 / 3) (z w y : Q ⧸ H)
    (hz : HalfFull Ω a d H z) (hw : HalfFull Ω a d H w) (hy : Active Ω d H y) :
    z + w + y ≠ (ν : Q ⧸ H) := by
  intro hsum
  obtain ⟨vz, hvz0, hvzd, hsz⟩ := hz
  obtain ⟨vw, hvw0, hvwd, hsw⟩ := hw
  obtain ⟨g, hg, e, he, hed⟩ := hy
  rw [mem_lab] at hg
  have hy' : ((ν - g : Q) : Q ⧸ H) = z + w := by
    rw [QuotientAddGroup.mk_sub, hg, ← hsum]; abel
  have hst := classstrips_ii C.adm C.ha C.root hσH z w he hy' (t := vz) (u := vw) (by linarith [C.ha])
  have hI := index_pos H
  have : a / H.index = 2 * (a / (2 * H.index)) := by field_simp
  linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.rows_a2
#print axioms Shortcut.W8LOW.Low.rows_c
#print axioms Shortcut.W8LOW.Low.rows_d
#print axioms Shortcut.W8LOW.Low.rows_f
#print axioms Shortcut.W8LOW.Low.rows_g
#print axioms Shortcut.W8LOW.Low.threeword
