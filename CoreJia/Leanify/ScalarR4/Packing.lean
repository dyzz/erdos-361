module
public import Leanify.ScalarR4.WordSound
public import Leanify.ScalarR4.Anchor23

@[expose] public section


/-!
# ScalarR4 · Packing: the any-generator packing bound (AG)

`ANY_GENERATOR_PACKING.md`.  The only external input is the **packing integral lemma**
(derived in the package from Coffman et al.'s perfect packing theorem), kept here as the named
Prop `PackingIntegral`:

  if a continuous `f ≥ 0` satisfies `Σ f(sᵢ) ≤ b` whenever `sᵢ ≥ 0`, `Σ sᵢ ≤ L`,
  then `∫₀ˣ f ≤ b x² / (2L)` for `0 ≤ x ≤ L`.

From it: for the least generator `a ≤ 1 - 2d`, `F(d) + T(d) ≤ (d+a)²/(1+a)` (`WCtx.ag`), and
at `d = 23/60` every source with `a ≤ 31/1000` pays `1/6` (`a23_packing_of`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set intervalIntegral

namespace Leanify.ScalarR4
open Erdos361.W0Contract

/-- **Named Prop: the packing integral lemma** (Coffman et al.; `round2_audit` of the package). -/
def PackingIntegral : Prop :=
  ∀ (f : ℝ → ℝ) (b L : ℝ), Continuous f → (∀ s, 0 ≤ s → 0 ≤ f s) → 0 < L →
    (∀ l : List ℝ, (∀ s ∈ l, 0 ≤ s) → l.sum ≤ L → (l.map f).sum ≤ b) →
    ∀ x, 0 ≤ x → x ≤ L → ∫ s in (0 : ℝ)..x, f s ≤ b * x ^ 2 / (2 * L)

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

theorem WCtx.P_cont : Continuous (strip M a) :=
  strip_cont W.apos W.Mm W.C.nonneg (W.C.addM W.amem W.apos)
theorem WCtx.Q_cont : Continuous (strip (Jset M) a) :=
  strip_cont W.apos W.Jm W.J0 (W.C.addJ W.amem W.apos)

/-- Sampling: `a F(d) ≤ ∫₀^{d+a} P_a`, and the same for `T`. -/
theorem WCtx.sample (X : Set ℝ) (hX : X = M ∨ X = Jset M) {d : ℝ} (hd : 0 ≤ d) :
    a * intervalMass X d ≤ ∫ s in (0 : ℝ)..(d + a), strip X a s := by
  have hmono : ∀ {u v : ℝ}, u ≤ v → strip X a u ≤ strip X a v := by
    rcases hX with rfl | rfl
    · exact fun h => W.C.P_mono W.amem W.apos h
    · exact fun h => W.C.Q_mono W.amem W.apos h
  have hcont : Continuous (strip X a) := by rcases hX with rfl | rfl; exacts [W.P_cont, W.Q_cont]
  have hsplit : ∀ s, intervalMass X s = intervalMass X (s - a) + strip X a s := by
    rcases hX with rfl | rfl; exacts [W.F_split, W.T_split]
  have hnn : ∀ s, 0 ≤ strip X a s := fun s => strip_nonneg s
  set n := ⌊d / a⌋₊ + 1 with hn
  have hn1 : d - (n : ℝ) * a < 0 := by
    have := Nat.lt_floor_add_one (d / a)
    rw [div_lt_iff₀ W.apos] at this
    rw [hn]; push_cast; linarith
  have hn0 : 0 ≤ d - ((n : ℝ) - 1) * a := by
    have := Nat.floor_le (div_nonneg hd W.apos.le)
    rw [le_div_iff₀ W.apos] at this
    rw [hn]; push_cast; linarith
  have htele := tele hsplit d 0 n
  simp only [zero_add, Nat.cast_zero, zero_mul, sub_zero] at htele
  have hneg : intervalMass X (d - n * a) = 0 := by
    unfold intervalMass
    rw [Icc_eq_empty (by linarith), inter_empty, measure_empty]; rfl
  rw [hneg, sub_zero] at htele
  set s0 := d - ((n : ℝ) - 1) * a with hs0
  set u : ℕ → ℝ := fun k => s0 + k * a with hu
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := strip X a) (a := u) (n := n)
    (fun k _ => (hcont.intervalIntegrable (μ := volume) _ _))
  have hu0 : u 0 = s0 := by simp [hu]
  have hun : u n = d + a := by simp only [hu, hs0]; ring
  rw [hu0, hun] at hadj
  have hpiece : ∀ k, a * strip X a (u k) ≤ ∫ s in u k..u (k + 1), strip X a s := by
    intro k
    have hle : u k ≤ u (k + 1) := by simp only [hu]; push_cast; linarith [W.apos]
    have := intervalIntegral.integral_mono_on hle (intervalIntegrable_const)
      (hcont.intervalIntegrable (μ := volume) _ _) (fun s hs => hmono hs.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : u (k + 1) - u k = a := by simp only [hu]; push_cast; ring
    rw [e] at this
    linarith
  have hreflect : ∑ j ∈ Finset.range n, strip X a (d - j * a) =
      ∑ k ∈ Finset.range n, strip X a (u k) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    congr 1
    have hc : ((n - 1 - k : ℕ) : ℝ) = n - 1 - k := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    simp only [hu, hs0, hc]; ring
  have hsum : a * intervalMass X d ≤ ∫ s in s0..(d + a), strip X a s := by
    rw [← Finset.range_eq_Ico] at htele
    rw [← htele, hreflect, Finset.mul_sum, ← hadj]
    exact Finset.sum_le_sum (fun k _ => hpiece k)
  have hext : ∫ s in s0..(d + a), strip X a s ≤ ∫ s in (0 : ℝ)..(d + a), strip X a s := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s0) (c := d + a)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
    have : 0 ≤ ∫ s in (0 : ℝ)..s0, strip X a s :=
      intervalIntegral.integral_nonneg hn0 (fun s _ => hnn s)
    linarith
  linarith

omit W in
/-- The algebraic core of (I): convexity of the two-profile bound. -/
theorem ag_algebra {A x C a u : ℝ} (ha : 0 < a) (hx : 0 < x) (hxC : x ≤ C / 2) (hu1 : C - x < u)
    (hu2 : u < C) (hAu : A * (2 * u) = a * x ^ 2) :
    A + A / x ^ 2 * (x - C + u) ^ 2 ≤ a * x ^ 2 / C := by
  have hC : 0 < C := by linarith
  have hu : 0 < u := by linarith
  have hid : C * (x - C + u) ^ 2 - 2 * u * x ^ 2 + C * x ^ 2 =
      -(C * ((u - C + x) * (C - u))) - x * ((C - 2 * x) * (C - u)) := by ring
  have h1 : 0 ≤ C * ((u - C + x) * (C - u)) :=
    mul_nonneg hC.le (mul_nonneg (by linarith) (by linarith))
  have h2 : 0 ≤ x * ((C - 2 * x) * (C - u)) :=
    mul_nonneg hx.le (mul_nonneg (by linarith) (by linarith))
  have hψ : C * (x - C + u) ^ 2 - 2 * u * x ^ 2 + C * x ^ 2 ≤ 0 := by rw [hid]; linarith
  have hApos : 0 < A := by
    have : 0 < A * (2 * u) := by rw [hAu]; positivity
    exact pos_of_mul_pos_left this (by positivity) |>.le.lt_of_ne' (by
      intro h; rw [h, zero_mul] at this; exact lt_irrefl 0 this)
  have hx2 : 0 < x ^ 2 := by positivity
  have e1 : A + A / x ^ 2 * (x - C + u) ^ 2 = A * (x ^ 2 + (x - C + u) ^ 2) / x ^ 2 := by
    field_simp
  rw [e1, div_le_div_iff₀ hx2 hC]
  have hψ' : C * (x ^ 2 + (x - C + u) ^ 2) ≤ 2 * u * x ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hψ' hApos.le
  nlinarith

/-- **(AG)** for the least positive generator. -/
theorem WCtx.ag (hpk : PackingIntegral) {d : ℝ} (hτd : τ < d) (hd : d ≤ 1 / 2)
    (ha : a ≤ 1 - 2 * d) :
    intervalMass M d + intervalMass (Jset M) d ≤ (d + a) ^ 2 / (1 + a) := by
  set C := 1 + a with hCdef
  set x := d + a with hxdef
  have hd0 : 0 < d := lt_trans W.C.τpos hτd
  have hx0 : 0 < x := by linarith [W.apos]
  have hxC : x ≤ C / 2 := by linarith
  have hC : 0 < C := by linarith [W.apos]
  set P := strip M a
  set Q := strip (Jset M) a
  have Pc := W.P_cont
  have Qc := W.Q_cont
  set A := ∫ s in (0 : ℝ)..x, P s with hAdef
  set B := ∫ s in (0 : ℝ)..x, Q s with hBdef
  have hsP := W.sample M (Or.inl rfl) hd0.le
  have hsQ := W.sample (Jset M) (Or.inr rfl) hd0.le
  have hPn : ∀ s, 0 ≤ P s := fun s => strip_nonneg s
  have hQP : ∀ s, Q s ≤ P s := fun s =>
    ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)) (measure_mono (inter_subset_inter_left _ (Jset_subset W.C.toMon)))
  have hQ0 : ∀ z, z ≤ τ → Q z ≤ 0 := fun z hz => by
    have := W.strip_J_le_T z; rw [W.T_small hz] at this; exact this
  have hBA : B ≤ A := intervalIntegral.integral_mono_on hx0.le (Qc.intervalIntegrable _ _)
    (Pc.intervalIntegrable _ _) (fun s _ => hQP s)
  -- packing with the empty safe source
  have hA : A ≤ a * x ^ 2 / (2 * (C - τ)) := by
    refine hpk P a (C - τ) Pc (fun s _ => hPn s) (by linarith [W.C.τlt]) (fun l hl hls => ?_) x
      hx0.le (by linarith [W.C.τlt])
    have := W.C.P_word_budget W.amem W.apos l hl
    rw [max_eq_left (by linarith)] at this; linarith
  -- packing at every safe clock `z ≥ τ`
  have hQz : ∀ z, τ ≤ z → z ≤ x → Q z * x ^ 2 ≤ a * x ^ 2 - 2 * A * (C - z) := by
    intro z hz1 hz2
    have hCz : 0 < C - z := by linarith
    have hp := hpk P (a - Q z) (C - z) Pc (fun s _ => hPn s) hCz (fun l hl hls => by
      have := W.C.Q_word_budget W.amem W.apos hz1 (by linarith) l hl
      rw [max_eq_left (by linarith)] at this; linarith) x hx0.le (by linarith)
    rw [le_div_iff₀ (by positivity)] at hp
    nlinarith
  have hxx : 0 < x ^ 2 := by positivity
  have hfin : a * (intervalMass M d + intervalMass (Jset M) d) ≤ a * x ^ 2 / C := by
    rcases le_or_gt A (a * x ^ 2 / (2 * C)) with h1 | h1
    · have : a * x ^ 2 / C = 2 * (a * x ^ 2 / (2 * C)) := by field_simp
      linarith
    have hApos : 0 < A := lt_trans (by have := W.apos; positivity) h1
    have hτC : 2 * τ ≤ C := by linarith [W.C.τlt, W.apos]
    rcases le_or_gt (a * x ^ 2) (2 * A * (C - x)) with h2 | h2
    · -- no safe mass fits before `x`
      have hB0 : B ≤ 0 := by
        have := intervalIntegral.integral_mono_on hx0.le (Qc.intervalIntegrable (μ := volume) 0 x)
          (intervalIntegrable_const (c := (0 : ℝ))) (fun z hz => by
            rcases le_total z τ with hz' | hz'
            · exact hQ0 z hz'
            · have := hQz z hz' hz.2
              nlinarith [hz.2])
        simpa using this
      have : a * x ^ 2 / (2 * (C - τ)) ≤ a * x ^ 2 / C :=
        div_le_div_of_nonneg_left (by have := W.apos; positivity) hC (by linarith)
      linarith
    · -- the triangle bound
      set u := a * x ^ 2 / (2 * A) with hu
      have hAu : A * (2 * u) = a * x ^ 2 := by rw [hu]; field_simp
      have hu1 : C - x < u := by
        rw [hu, lt_div_iff₀ (by positivity)]; linarith
      have hu2 : u < C := by
        rw [hu, div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at h1; linarith
      set z0 := C - u with hz0
      have hz0p : 0 < z0 := by linarith
      have hz0x : z0 < x := by linarith
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := z0) (c := x)
        (Qc.intervalIntegrable (μ := volume) _ _) (Qc.intervalIntegrable (μ := volume) _ _)
      have hlow : ∫ s in (0 : ℝ)..z0, Q s ≤ 0 := by
        have := intervalIntegral.integral_mono_on hz0p.le (Qc.intervalIntegrable (μ := volume) 0 z0)
          (intervalIntegrable_const (c := (0 : ℝ))) (fun z hz => by
            rcases le_total z τ with hz' | hz'
            · exact hQ0 z hz'
            · have := hQz z hz' (by linarith [hz.2])
              nlinarith [hz.2])
        simpa using this
      have hhigh : ∫ s in z0..x, Q s ≤ ∫ s in z0..x, (2 * A / x ^ 2) * (s - z0) := by
        refine intervalIntegral.integral_mono_on hz0x.le (Qc.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _) ?_
        intro z hz
        have hzz : 0 ≤ (2 * A / x ^ 2) * (z - z0) := mul_nonneg (by positivity) (by linarith [hz.1])
        rcases le_total z τ with hz' | hz'
        · exact (hQ0 z hz').trans hzz
        · have := hQz z hz' hz.2
          rw [div_mul_eq_mul_div, le_div_iff₀ hxx]
          nlinarith
      have hint : ∫ s in z0..x, (2 * A / x ^ 2) * (s - z0) = A / x ^ 2 * (x - z0) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
          (fun s => s), integral_id]
        field_simp; ring
      have halg := ag_algebra W.apos hx0 hxC hu1 hu2 hAu
      have hxz : x - z0 = x - C + u := by rw [hz0]; ring
      rw [hint, hxz] at hhigh
      linarith
  have ha0 := W.apos
  rw [le_div_iff₀ hC] at hfin ⊢
  nlinarith

end

end Leanify.ScalarR4

namespace Leanify.ScalarR4

/-- The packing branch of the 23/60 anchor: `a ≤ 31/1000`. -/
theorem a23_packing_of (hpk : PackingIntegral) : A23Packing := by
  intro M τ a W haτ hτd hp hT
  have hag := W.ag hpk hτd (by norm_num) (by linarith)
  unfold Tset
  refine hag.trans ?_
  have ha := W.apos
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg ha.le (sub_nonneg.2 hp)]

end Leanify.ScalarR4
