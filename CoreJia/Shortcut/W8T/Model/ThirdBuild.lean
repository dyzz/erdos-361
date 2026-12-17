module
public import Shortcut.W8T.Model.ThirdQuot
public import Shortcut.W8T.Model.ThirdFin

@[expose] public section


/-! # The strip system of an admissible family (`prop:cj-third-large`, `ℓ > 7`): `TH ⇒ TS ⇒ False` -/

set_option autoImplicit false

noncomputable section
open Finset
open scoped Classical

namespace Shortcut.W8T.Model
open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8 Shortcut.W8T.R8All

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {a d : ℝ} {σ ν μ : Q} {U : ℝ}

theorem cast_le_of {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h

namespace TH
variable (T : TH Ω a d σ ν μ U)
include T

/-- `k` equal indices `j` are legal -/
theorem rep_time {j k : ℕ} (hj : j < ⌊U⌋₊) (hl : k = 3 ∨ ((k : ℝ) - hst) * U - 1 ≤ k * j) :
    k * tm a (d / a) j ≤ 1 + a := by
  have h := T.times (W := List.replicate k j) (fun i hi => (List.eq_of_mem_replicate hi) ▸ hj) (by
    rcases hl with h | h
    · left; simp [h]
    · right; simpa using h)
  simpa using h

/-- window cap at a legal time -/
theorem cap {k : ℕ} {PD : ℚ × ℚ} (hP : pureT k = some PD) {t : ℝ} (ht : 0 ≤ t) (htd : t ≤ d)
    (hkt : k * t ≤ 1 + a) : wq Ω a t ≤ (PD.1 : ℝ) := by
  obtain ⟨C, hC, hdom⟩ := coef_dom
  obtain ⟨-, hk3, hk30⟩ := pureT_eq hP
  rcases ht.eq_or_lt with h | h
  · rw [← h, wq_zero T.adm]; exact_mod_cast (pureT_nonneg hP).1
  · exact (field_capP T.adm T.ha T.hσ T.hμ hC T.hX hk3 (by omega) h htd hkt).trans
      (cast_le_of (hdom k PD hP).1)

theorem fam {k : ℕ} (hk3 : 3 ≤ k) {t : ℝ} (ht : 0 ≤ t) (hkt : k * t ≤ 1 + a) : FamAvoid Ω σ ν (k - 2) t := by
  refine T.hfam (k - 2) t ht ?_
  rw [show ((k - 2 : ℕ) : ℝ) + 2 = k by rw [Nat.cast_sub (by omega)]; push_cast; ring]
  exact hkt

/-- last strip: `w_{n-1} ≤ δ D_k` -/
theorem capD {j k : ℕ} {PD : ℚ × ℚ} (hj : j + 1 = ⌊U⌋₊) (hP : pureT k = some PD)
    (hl : k = 3 ∨ ((k : ℝ) - hst) * U - 1 ≤ k * j) :
    wq Ω a (tm a (d / a) j) ≤ (PD.2 : ℝ) * (U - ⌊U⌋₊) := by
  obtain ⟨C, hC, hdom⟩ := coef_dom
  obtain ⟨-, hk3, hk30⟩ := pureT_eq hP
  have hD0 : (0 : ℝ) ≤ (PD.2 : ℝ) := by exact_mod_cast (pureT_nonneg hP).2
  have hfl := T.floor_le
  have ha := T.ha
  have ht0 := tm_nonneg (u := d / a) ha j
  rcases le_total (tm a (d / a) j) a with h | h
  · rw [(field_zero T.adm ha T.least h).1]; exact mul_nonneg hD0 (by linarith)
  · have hf := field_capD T.adm ha T.least T.hμ hC T.hX hk3 (by omega) h
      (T.fam hk3 ht0 (T.rep_time (by omega) hl))
    refine (hf.1.trans hf.2).trans ?_
    have hjR : (j : ℝ) + 1 = ⌊U⌋₊ := by exact_mod_cast hj
    have e : tm a (d / a) j / a = max 0 (d / a - j) := by unfold tm; field_simp
    have h1 : 1 ≤ tm a (d / a) j / a := by rwa [one_le_div ha]
    have h2 : tm a (d / a) j / a - 1 ≤ U - ⌊U⌋₊ := by
      rw [e]
      have : max 0 (d / a - (j : ℝ)) ≤ U - j := max_le (by linarith) (by linarith [T.hU])
      linarith
    calc (C.d k : ℝ) * (tm a (d / a) j / a - 1) ≤ PD.2 * (tm a (d / a) j / a - 1) :=
          mul_le_mul_of_nonneg_right (cast_le_of (hdom k PD hP).2) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hD0

/-- truncation of the time to `(1+a)/l` -/
theorem trunc {j k l : ℕ} {PD PD' : ℚ × ℚ} (hj : j < ⌊U⌋₊) (hP : pureT k = some PD) (hP' : pureT l = some PD')
    (hkl : k < l) (hl : k = 3 ∨ ((k : ℝ) - hst) * U - 1 ≤ k * j) :
    wq Ω a (tm a (d / a) j) ≤ (PD'.1 : ℝ) + (PD.2 : ℝ) * max 0 ((1 - hst / l) * U - j - 1 / l) := by
  obtain ⟨C, hC, hdom⟩ := coef_dom
  obtain ⟨-, hk3, hk30⟩ := pureT_eq hP
  have hD0 : (0 : ℝ) ≤ (PD.2 : ℝ) := by exact_mod_cast (pureT_nonneg hP).2
  have ha := T.ha
  have hd := T.hd
  have ht0 := tm_nonneg (u := d / a) ha j
  have htd := tm_le ha hd.le j
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hX0 : (0 : ℝ) ≤ (PD.2 : ℝ) * max 0 ((1 - hst / l) * U - j - 1 / l) :=
    mul_nonneg hD0 (le_max_left _ _)
  rcases le_or_gt (l * tm a (d / a) j) (1 + a) with h | h
  · linarith [T.cap hP' ht0 htd h]
  · set s : ℝ := (1 + a) / l with hs
    have hst' : s < tm a (d / a) j := by rw [hs, div_lt_iff₀ hl0]; linarith
    have hs0 : 0 < s := by positivity
    have h1 := T.cap hP' hs0.le (hst'.le.trans htd) (by rw [hs]; field_simp; exact le_rfl)
    have h2 := (field_slope T.adm ha T.hμ hC T.hX hk3 (by omega) ht0 hst'.le
      (T.fam hk3 ht0 (T.rep_time hj hl))).1
    have hgap : 0 ≤ tm a (d / a) j / a - s / a := by
      rw [← sub_div]; exact div_nonneg (by linarith) ha.le
    have h3 : (C.d k : ℝ) * (tm a (d / a) j / a - s / a) ≤ PD.2 * (tm a (d / a) j / a - s / a) :=
      mul_le_mul_of_nonneg_right (cast_le_of (hdom k PD hP).2) hgap
    have htpos : 0 < tm a (d / a) j := hs0.trans hst'
    have hpos : 0 < d / a - j := by
      by_contra hc
      unfold tm at htpos
      rw [max_eq_left (by linarith), mul_zero] at htpos
      exact lt_irrefl _ htpos
    have e : tm a (d / a) j / a = d / a - j := by
      unfold tm; rw [max_eq_right hpos.le]; field_simp
    have h4 : tm a (d / a) j / a - s / a ≤ (1 - hst / l) * U - j - 1 / l := by
      have hr := T.relax l (by omega)
      have hr' := div_le_div_of_nonneg_right hr hl0.le
      have e1 : ((l : ℝ) - 1 / d) * (d / a) / l = d / a - 1 / (a * l) := by field_simp
      have e2 : ((l : ℝ) - hst) * U / l = (1 - hst / l) * U := by field_simp
      have e3 : s / a = 1 / (a * l) + 1 / l := by rw [hs]; field_simp
      rw [e1, e2] at hr'
      rw [e, e3]; linarith
    have h5 := mul_le_mul_of_nonneg_left (h4.trans (le_max_right 0 _)) hD0
    linarith

/-- **the strip system** -/
theorem toTS : TS ⌊U⌋₊ (U - ⌊U⌋₊) (fun j => wq Ω a (a * (d / a - j))) := by
  have ew : ∀ j : ℕ, wq Ω a (a * (d / a - j)) = wq Ω a (tm a (d / a) j) :=
    fun j => (wq_tm T.adm T.ha T.least (d / a) j).1
  have eU : (⌊U⌋₊ : ℝ) + (U - ⌊U⌋₊) = U := by ring
  have hu := T.hu2
  have hUu := T.hU
  have hfl := T.floor_le
  refine
    { n2 := Nat.le_floor (by push_cast; linarith)
      d0 := by linarith
      d1 := by linarith [Nat.lt_floor_add_one U]
      w0 := fun j => wq_nonneg T.ha.le _
      w1 := ?_
      mono := ?_
      capP := ?_
      capD := ?_
      trunc := ?_
      word := ?_
      big := ?_ }
  · intro j
    refine (wq_le_cls T.adm T.ha (⊤ : AddSubgroup Q) _).trans ?_
    rw [div_le_one (index_pos _)]
    exact cls_card_le_index _ _
  · intro j hj0 _
    refine wq_mono T.adm T.ha T.hσ (mul_le_mul_of_nonneg_left ?_ T.ha.le)
    have : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
    linarith
  · intro j k PD hj hP hl
    rw [eU] at hl
    simp only [ew]
    exact T.cap hP (tm_nonneg T.ha j) (tm_le T.ha T.hd.le j) (T.rep_time hj hl)
  · intro j k PD hj hP hl
    rw [eU] at hl
    simp only [ew]
    exact T.capD hj hP hl
  · intro j k l PD PD' hj hP hP' hkl hl
    rw [eU] at hl ⊢
    simp only [ew]
    exact T.trunc hj hP hP' hkl hl
  · intro W hW h4 h9 hl
    rw [eU] at hl
    exact T.word hW h4 h9 hl
  · rw [eU, sum_wq_eq T.adm T.ha T.least T.hd.le T.hU]
    exact T.big

theorem false : False := T.toTS.false

end TH
end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.TH.false
