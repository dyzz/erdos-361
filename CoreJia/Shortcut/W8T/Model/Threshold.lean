module
public import Shortcut.W8LOW.Low.ThreeQuot

@[expose] public section


/-!
# `lem:cj-threshold` (threshold and shift), class level

For a `Clock Ω ν σ a d` with `d ≤ 1/3` and `σ ∈ H`, occupancies `o_y = occ`, births `β_y`, half times `θ_y`, class
scores `φ_y`: there is `ξ ∈ (1/3,1/2)` such that, with `K = {y active : o_y > ξ}`, `L = {y active : o_y > 1-2ξ}`,
* `Σ_y φ_y/d ≤ Σ_{y active} G_ξ(y)`, where `G_ξ(y)` is the integrand of the paper's average (`thrTerm`);
* `Z ⊆ K ⊆ L ⊆ A`;
* `ν̄ ≠ z + y + w + γ̄` for `z ∈ Z`, `y ∈ K`, `w ∈ L`, `e ∈ Ω_γ`, `θ_z + 2d + e < 1 + a`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Finset
open scoped Classical

namespace Shortcut.W8T.Model
open Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low

/-! ### the average over `ξ ∈ (1/3, 1/2)` -/

theorem integral_step {p m q A B : ℝ} (h1 : p ≤ m) (h2 : m ≤ q) :
    ∫ t in p..q, (if t < m then A else B) = (m - p) * A + (q - m) * B := by
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun t => if t < m then A else B) volume u v := fun u v => by
    have : Measurable fun t : ℝ => if t < m then A else B :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    refine (intervalIntegrable_const (c := |A| + |B|)).mono_fun this.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := |A| + |B|) (by positivity)]
    split_ifs
    · linarith [abs_nonneg B]
    · linarith [abs_nonneg A]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi p m) (hi m q)]
  congr 1
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => A)]
    · simp
    · have : ∀ᵐ t : ℝ, t ≠ m := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with t ht htm
      rw [uIoc_of_le h1] at htm
      simp [lt_of_le_of_ne htm.2 ht]
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => B)]
    · simp
    · filter_upwards with t htm
      rw [uIoc_of_le h2] at htm
      simp [not_lt.2 htm.1.le]

/-- the integrand: contribution of one class with birth `b`, occupancy `o`, loss `v` (`v = 1-u` on half-full classes,
`0` otherwise) at the threshold `ξ` -/
def thrTerm (x b o v ξ : ℝ) : ℝ :=
  (if ξ < o then (1 - b) / 6 else 0) + (if 1 - 2 * ξ < o then (1 - b) / 3 + x / 4 else x / 36) + v / 2

theorem thrTerm_int (x b o v p q : ℝ) : IntervalIntegrable (thrTerm x b o v) volume p q := by
  have : Measurable (thrTerm x b o v) := by
    unfold thrTerm
    refine ((Measurable.ite measurableSet_Iio measurable_const measurable_const).add
      (Measurable.ite ?_ measurable_const measurable_const)).add measurable_const
    exact measurableSet_lt (by fun_prop) measurable_const
  refine (intervalIntegrable_const (c := |(1 - b) / 6| + (|(1 - b) / 3 + x / 4| + |x / 36|) + |v / 2|)).mono_fun
    this.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := _ + _ + _) (by positivity)]
  unfold thrTerm
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · split_ifs
    · exact le_rfl
    · simp
  · split_ifs
    · linarith [abs_nonneg (x / 36)]
    · linarith [abs_nonneg ((1 - b) / 3 + x / 4)]

/-- non half-full classes: `o(1-b) + x o(1-o) ≤` average -/
theorem thr_low {x b o : ℝ} (hx : 0 ≤ x) (ho0 : 0 ≤ o) (ho : o ≤ 1 / 2) :
    (o * (1 - b) + x * (o * (1 - o))) / 6 ≤ ∫ t in (1 / 3 : ℝ)..(1 / 2), thrTerm x b o 0 t := by
  rcases le_total o (1 / 3) with h | h
  · have e : ∫ t in (1 / 3 : ℝ)..(1 / 2), thrTerm x b o 0 t =
        ∫ t in (1 / 3 : ℝ)..(1 / 2), (if t < (1 - o) / 2 then x / 36 else (1 - b) / 3 + x / 4) := by
      apply intervalIntegral.integral_congr_ae
      have : ∀ᵐ t : ℝ, t ≠ (1 - o) / 2 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with t ht htm
      rw [uIoc_of_le (by norm_num)] at htm
      unfold thrTerm
      rw [if_neg (by linarith [htm.1])]
      rcases lt_or_gt_of_ne ht with h' | h'
      · rw [if_neg (by linarith), if_pos h']; ring
      · rw [if_pos (by linarith), if_neg (by linarith)]; ring
    rw [e, integral_step (by linarith) (by linarith)]
    nlinarith [mul_nonneg hx (sq_nonneg (o - 1 / 6))]
  · have e : ∫ t in (1 / 3 : ℝ)..(1 / 2), thrTerm x b o 0 t =
        ∫ t in (1 / 3 : ℝ)..(1 / 2), (if t < o then (1 - b) / 6 + ((1 - b) / 3 + x / 4)
          else ((1 - b) / 3 + x / 4)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t htm
      rw [uIoc_of_le (by norm_num)] at htm
      unfold thrTerm
      rw [if_pos (show 1 - 2 * t < o by linarith [htm.1])]
      split_ifs <;> ring
    rw [e, integral_step h ho]
    nlinarith [mul_nonneg hx (sq_nonneg (o - 1 / 2))]

/-- half-full classes -/
theorem thr_high {x b o v : ℝ} (ho : 1 / 2 < o) :
    ((1 - b) / 2 + x / 4 + v / 2) / 6 ≤ ∫ t in (1 / 3 : ℝ)..(1 / 2), thrTerm x b o v t := by
  have e : ∫ t in (1 / 3 : ℝ)..(1 / 2), thrTerm x b o v t =
      ∫ t in (1 / 3 : ℝ)..(1 / 2), ((1 - b) / 2 + x / 4 + v / 2) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t htm
    rw [uIoc_of_le (by norm_num)] at htm
    unfold thrTerm
    rw [if_pos (by linarith [htm.2]), if_pos (by linarith [htm.1])]
    ring
  rw [e, intervalIntegral.integral_const, smul_eq_mul]
  apply le_of_eq; ring

/-- some `ξ` does at least as well as the average -/
theorem thr_pick {ι : Type*} (s : Finset ι) (f x b o v : ι → ℝ)
    (h : ∀ i ∈ s, f i / 6 ≤ ∫ t in (1 / 3 : ℝ)..(1 / 2), thrTerm (x i) (b i) (o i) (v i) t) :
    ∃ ξ : ℝ, 1 / 3 < ξ ∧ ξ < 1 / 2 ∧ ∑ i ∈ s, f i ≤ ∑ i ∈ s, thrTerm (x i) (b i) (o i) (v i) ξ := by
  by_contra hno
  push Not at hno
  have hint : IntervalIntegrable (fun t => ∑ i ∈ s, thrTerm (x i) (b i) (o i) (v i) t) volume (1 / 3) (1 / 2) := by
    have := IntervalIntegrable.sum s (f := fun i t => thrTerm (x i) (b i) (o i) (v i) t)
      (μ := volume) (a := 1 / 3) (b := 1 / 2) (fun i _ => thrTerm_int _ _ _ _ _ _)
    convert this using 1
    ext t; simp
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
    (f := fun t => ∑ i ∈ s, f i - ∑ i ∈ s, thrTerm (x i) (b i) (o i) (v i) t) (a := 1 / 3) (b := 1 / 2)
    (intervalIntegrable_const.sub hint) (fun t ht => by linarith [hno t ht.1 ht.2]) (by norm_num)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const,
    intervalIntegral.integral_finsetSum (fun i _ => thrTerm_int _ _ _ _ _ _), smul_eq_mul] at hpos
  have := Finset.sum_le_sum h
  rw [← Finset.sum_div] at this
  linarith

/-! ### class level -/

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {H : AddSubgroup Q}

/-- sharper form of classrows (d): `φ_y ≤ o(d-β) + o(1-o)a` for a class that is not half-full -/
theorem rows_d' (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (y : Q ⧸ H) :
    0 ≤ occ Ω a d H y ∧ phi Ω d H y ≤ occ Ω a d H y * (d - birth Ω d H y) +
      occ Ω a d H y * (1 - occ Ω a d H y) * a := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hI := index_pos H
  set o := occ Ω a d H y with hodef
  have hoa : o * a = H.index * str Ω a H y d := by
    rw [hodef]; unfold occ; field_simp [C.ha.ne']
  have ho0 : 0 ≤ o := div_nonneg (mul_nonneg hI.le (str_nonneg H y d)) C.ha.le
  have ho1 : o ≤ 1 := by
    have h1 := classarea_ii C.adm H y (show d - a ≤ d by linarith [C.ha])
    rw [sc_sub_sc C.adm C.ha.le] at h1
    have : o * a ≤ 1 * a := by rw [hoa]; linarith
    exact le_of_mul_le_mul_right this C.ha
  refine ⟨ho0, ?_⟩
  exact slide (fun v => (H.index : ℝ) * sc Ω H y v) (b := birth Ω d H y) (y := d) C.ha ho0 ho1
    (fun v hv => area_birth hd y hv)
    (fun v _ hvd => by
      have h1 := sc_sub_sc C.adm C.ha.le H y v
      have h2 := classstrips_i C.adm C.ha.le C.root hσH y hvd
      rw [hoa]
      have := mul_le_mul_of_nonneg_left h2 hI.le
      rw [← h1] at this
      linarith) d (birth_le hd y) le_rfl

theorem occ_le_half (C : Clock Ω ν σ a d) (y : Q ⧸ H) (hy : ¬ HalfFull Ω a d H y) : occ Ω a d H y ≤ 1 / 2 := by
  have hI := index_pos H
  have h : str Ω a H y d ≤ a / (2 * H.index) := by
    by_contra hc
    exact hy ⟨d, C.ha.trans_le C.had, le_rfl, not_le.1 hc⟩
  unfold occ
  rw [div_le_iff₀ C.ha]
  calc (H.index : ℝ) * str Ω a H y d ≤ H.index * (a / (2 * H.index)) := mul_le_mul_of_nonneg_left h hI.le
    _ = 1 / 2 * a := by field_simp

/-- normalised loss `v_y = 1 - θ_y/d` -/
def loss (Ω : Q → Set ℝ) (a d : ℝ) (H : AddSubgroup Q) (y : Q ⧸ H) : ℝ := 1 - half Ω a d H y / d

/-- **lem:cj-threshold**, score part -/
theorem threshold (C : Clock Ω ν σ a d) (hσH : σ ∈ H) (s : Finset (Q ⧸ H)) :
    ∃ ξ : ℝ, 1 / 3 < ξ ∧ ξ < 1 / 2 ∧ ∑ y ∈ s, phi Ω d H y / d ≤
      ∑ y ∈ s, thrTerm (a / d) (birth Ω d H y / d) (occ Ω a d H y) (loss Ω a d H y) ξ := by
  have hd : 0 < d := C.ha.trans_le C.had
  apply thr_pick s (fun y => phi Ω d H y / d) (fun _ => a / d) (fun y => birth Ω d H y / d)
    (fun y => occ Ω a d H y) (fun y => loss Ω a d H y)
  intro y _
  by_cases hy : HalfFull Ω a d H y
  · refine le_trans ?_ (thr_high (hy.occ_gt C hσH))
    have := rows_c C y
    have h2 : phi Ω d H y / d ≤ (1 - birth Ω d H y / d) / 2 + a / d / 4 + loss Ω a d H y / 2 := by
      unfold loss
      rw [div_le_iff₀ hd]
      have : ((1 - birth Ω d H y / d) / 2 + a / d / 4 + (1 - half Ω a d H y / d) / 2) * d =
        (d - birth Ω d H y) / 2 + a / 4 + (d - half Ω a d H y) / 2 := by field_simp
      rw [this]; linarith
    linarith
  · have h0 : loss Ω a d H y = 0 := by
      unfold loss; rw [half_eq_of_not C hy, div_self hd.ne', sub_self]
    obtain ⟨ho0, hφ⟩ := rows_d' C hσH y
    simp only [h0]
    refine le_trans ?_ (thr_low (div_nonneg C.ha.le hd.le) ho0 (occ_le_half C y hy))
    have h2 : phi Ω d H y / d ≤ occ Ω a d H y * (1 - birth Ω d H y / d) +
        a / d * (occ Ω a d H y * (1 - occ Ω a d H y)) := by
      rw [div_le_iff₀ hd]
      have : (occ Ω a d H y * (1 - birth Ω d H y / d) +
        a / d * (occ Ω a d H y * (1 - occ Ω a d H y))) * d =
        occ Ω a d H y * (d - birth Ω d H y) + occ Ω a d H y * (1 - occ Ω a d H y) * a := by field_simp
      rw [this]; exact hφ
    linarith

/-- **lem:cj-threshold**, avoidance part -/
theorem threshold_avoid (C : Clock Ω ν σ a d) (hσH : σ ∈ H) {ξ : ℝ} (hξ : 1 / 3 < ξ) {z y w : Q ⧸ H}
    (hz : HalfFull Ω a d H z) (hyA : Active Ω d H y) (hwA : Active Ω d H w)
    (hy : ξ < occ Ω a d H y) (hw : 1 - 2 * ξ < occ Ω a d H w) {γ : Q} {e : ℝ} (he : e ∈ Ω γ)
    (ht : half Ω a d H z + 2 * d + e < 1 + a) : ((ν - γ : Q) : Q ⧸ H) ≠ z + y + w := by
  intro hsum
  have hd : 0 ≤ d := C.ha.le.trans C.had
  obtain ⟨s, hs0, hsd, hss, hsl⟩ := half_approx hd hz (ε := 1 + a - (half Ω a d H z + 2 * d + e)) (by linarith)
  have hI := index_pos H
  have ho : 1 / 2 < (H.index : ℝ) * str Ω a H z s / a := by
    rw [lt_div_iff₀ C.ha]
    calc 1 / 2 * a = H.index * (a / (2 * H.index)) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hss hI
  obtain ⟨g, hg, x, hx, _, hxs⟩ := strip_point (lt_trans (div_pos C.ha (by linarith)) hss)
  have h := classstrips_iii_gen C.adm C.ha C.root hσH he (t1 := s) (t2 := d) (t3 := d) (by linarith) z y w
    (by rw [← hsum, QuotientAddGroup.mk_sub]; abel)
    ⟨g, hg, x, hx, C.adm.nonnegative _ _ hx, hxs⟩ (active_point C hyA) (active_point C hwA) ho
  have h1 := h.1
  unfold occ at hy hw
  linarith

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.threshold
#print axioms Shortcut.W8T.Model.threshold_avoid
