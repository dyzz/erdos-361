module
public import Shortcut.W8T.PG.Mix
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section


/-! # W8T: the continuous average of Proposition 8.188 (`prop:cj-third-large`, `ℓ > 7`, `U ≥ 59`)

Adapted from CoreJia/Shortcut/G62/PartE/Main.lean (removal list), with G62's `Strips` structure replaced by the
explicit facts the paper uses: `0 ≤ w_j ≤ 1`, `0 ≤ δ < 1`, and the doubled-word bound
`Σ_W w ≤ 1 + (|W|-3)/25` for every legal doubled word `W = L ++ L` (`e = 1` case of the paper's bound; legality:
the index sum is at least `(|W| - h_*)U - 1`, `h_* = 220/67`). Conclusion: `T_0 ≤ pU` (`p = 12/67`), i.e. the
strict `T_0 > pU` is contradicted. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory intervalIntegral Set

namespace Shortcut.W8T.R8All.Tail

/-- `h_*` for `ℓ > 7`. -/
def hs : ℝ := 220/67

/-- The doubled-word bound of the paper (for legal words `L ++ L` with indices `< n`). -/
def DoubledBound (n : ℕ) (δ : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ L : List ℕ, (∀ j ∈ L, j < n) → 4 ≤ (L ++ L).length → (L ++ L).length ≤ 9 →
    ((L ++ L).length - hs) * (n + δ) - 1 ≤ (((L ++ L).sum : ℕ) : ℝ) →
    ((L ++ L).map w).sum ≤ 1 + (((L ++ L).length : ℝ) - 3) / 25

/-- `w`, set to zero from index `n` on. -/
def pad (n : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ := if j < n then w j else 0

/-- The step function `w ⌊U(1-t)⌋`. -/
def stepF (n : ℕ) (U : ℝ) (w : ℕ → ℝ) (t : ℝ) : ℝ := pad n w ⌊U*(1-t)⌋₊

theorem double_sum (L : List ℕ) : (((L++L).sum : ℕ) : ℝ) = 2*((L.sum : ℕ) : ℝ) := by
  rw [List.sum_append]; push_cast; ring

theorem double_word {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} (hD : DoubledBound n δ w) (L : List ℕ)
    (hL : ∀ j ∈ L, j < n) (h2 : 2 ≤ L.length) (h4 : L.length ≤ 4)
    (hleg : (2*(L.length:ℝ) - hs)*(n+δ) - 1 < 2*((L.sum : ℕ) : ℝ)) :
    (L.map w).sum ≤ 1/2 + ((L.length:ℝ) - 3/2)/25 := by
  have hlen : (L++L).length = 2*L.length := by rw [List.length_append]; ring
  have h := hD L hL (by omega) (by omega)
    (by rw [double_sum, hlen, Nat.cast_mul, Nat.cast_ofNat]; linarith)
  rw [List.map_append, List.sum_append, hlen, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith

/-- Dropping the padded letters from a list of times. -/
theorem keep {n : ℕ} {δ : ℝ} (w : ℕ → ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) (hn : 59 ≤ n) (T : List ℝ)
    (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1) : ∃ L : List ℕ, (∀ j ∈ L, j < n) ∧ L.length ≤ T.length ∧
      (T.map (stepF n (n+δ) w)).sum = (L.map w).sum ∧
      (L.length:ℝ)*(n+δ) - ((L.sum : ℕ) : ℝ) ≤ (n+δ)*T.sum + T.length ∧
      T.sum ≤ L.length + ((T.length:ℝ) - L.length)/59 := by
  have hnR : (59:ℝ) ≤ n := by exact_mod_cast hn
  induction T with
  | nil => exact ⟨[], by simp⟩
  | cons t T ih =>
    obtain ⟨L,a1,a2,a3,a4,a5⟩ := ih (fun s hs => hT s (by simp [hs]))
    have ht := hT t (by simp)
    have hpos : 0 ≤ (n+δ)*(1-t) := mul_nonneg (by linarith) (by linarith [ht.2])
    by_cases hj : ⌊(n+δ)*(1-t)⌋₊ < n
    · refine ⟨⌊(n+δ)*(1-t)⌋₊ :: L, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj'
        rcases List.mem_cons.mp hj' with rfl|h
        · exact hj
        · exact a1 j h
      · simpa using a2
      · simp [a3, stepF, pad, hj]
      · have := Nat.lt_floor_add_one ((n+δ)*(1-t))
        simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        nlinarith
      · simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        have := ht.2
        linarith
    · have hfl := (Nat.le_floor_iff hpos).mp (not_lt.mp hj)
      have ht59 : t ≤ 1/59 := by
        by_contra! hc
        nlinarith
      refine ⟨L, a1, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp [a3, stepF, pad, hj]
      · simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        have : 0 ≤ (n+δ)*t := mul_nonneg (by linarith) ht.1
        linarith
      · simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        linarith

/-- `M₃`, `M₄` of the paper: three or four times with `2∑t = 3 + 38/233`. -/
theorem times_bound {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hD : DoubledBound n δ w)
    (hn : 59 ≤ n) (T : List ℝ)
    (hT : ∀ t ∈ T, t ∈ Icc (0:ℝ) 1) (h4 : T.length ≤ 4) (hs2 : 2*T.sum = 3+38/233) :
    (T.map (stepF n (n+δ) w)).sum ≤ 1/2 + ((T.length:ℝ) - 3/2)/25 := by
  obtain ⟨L,a1,a2,a3,a4,a5⟩ := keep w hδ0 hδ1 hn T hT
  have hnR : (59:ℝ) ≤ n := by exact_mod_cast hn
  have h4R : (T.length:ℝ) ≤ 4 := by exact_mod_cast h4
  have a2R : (L.length:ℝ) ≤ T.length := by exact_mod_cast a2
  have hTs : T.sum = 737/466 := by linarith
  have h2 : 2 ≤ L.length := by
    by_contra! hc
    have : (L.length:ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hc
    rw [hTs] at a5
    linarith
  rw [hTs] at a4
  have := double_word hD L a1 h2 (a2.trans h4) (by
    unfold hs
    nlinarith)
  rw [a3]
  linarith

theorem pad_floor_integrable {n : ℕ} {w : ℕ → ℝ} (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1)
    (g : ℝ → ℝ) (hg : Measurable g) (u v : ℝ) :
    IntervalIntegrable (fun y => pad n w ⌊g y⌋₊) volume u v := by
  have hm : Measurable (fun y => pad n w ⌊g y⌋₊) :=
    (measurable_from_top (f := pad n w)).comp (Nat.measurable_floor.comp hg)
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [pad]
  split_ifs
  · rw [Real.norm_of_nonneg (h0 _)]; simpa using h1 _
  · simp

/-- `∫₀¹ f = (∑ w)/U`. -/
theorem integral_stepF {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hδ0 : 0 ≤ δ)
    (hU : 0 < n+δ) :
    (n+δ) * ∫ t in (0:ℝ)..1, stepF n (n+δ) w t = ∑ j ∈ Finset.range n, w j := by
  have hi := pad_floor_integrable (n := n) hw0 hw1 (fun y => y) measurable_id
  have e1 : (n+δ) * ∫ t in (0:ℝ)..1, stepF n (n+δ) w t = ∫ y in (0:ℝ)..(n+δ), pad n w ⌊y⌋₊ := by
    have := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1)
      (fun y => pad n w ⌊y⌋₊) hU.ne' (n+δ)
    simp only [mul_zero, sub_zero, mul_one, sub_self, smul_eq_mul] at this
    have e : ∀ t, stepF n (n+δ) w t = pad n w ⌊(n+δ)-(n+δ)*t⌋₊ := fun t => by
      rw [stepF, mul_sub, mul_one]
    simp only [e]
    rw [this, ← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]
  have e2 : ∫ y in (n:ℝ)..(n+δ), pad n w ⌊y⌋₊ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun y hy => ?_)]
    · simp
    rw [uIcc_of_le (by linarith [hδ0])] at hy
    have : ¬ ⌊y⌋₊ < n := not_lt.mpr (Nat.le_floor hy.1)
    simp [pad, this]
  have e3 : ∫ y in (0:ℝ)..n, pad n w ⌊y⌋₊ = ∑ j ∈ Finset.range n, w j := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ)) (n := n)
      (f := fun y => pad n w ⌊y⌋₊) (μ := volume) (fun k _ => hi _ _)
    simp only [Nat.cast_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hc : ∫ y in (j:ℝ)..((j+1:ℕ):ℝ), pad n w ⌊y⌋₊ = ∫ _y in (j:ℝ)..((j+1:ℕ):ℝ), w j := by
      rw [intervalIntegral.integral_of_le (by simp), intervalIntegral.integral_of_le (by simp),
        ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun y hy => ?_
      have hf : ⌊y⌋₊ = j := by
        rw [Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hy.1)]
        exact ⟨hy.1, by simpa using hy.2⟩
      simp [pad, hf, hj']
    rw [hc]
    simp
  rw [e1, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 n) (hi n (n+δ)), e2, e3, add_zero]

/-- Proposition 8.188 (`ℓ > 7`), continuous average: for `n ≥ 59`, `T_0 = Σ_{j<n} w_j ≤ p U`, `p = 12/67`,
`U = n + δ`. -/
theorem third_large_tail {n : ℕ} {δ : ℝ} {w : ℕ → ℝ} (hn : 59 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hD : DoubledBound n δ w) :
    ∑ j ∈ Finset.range n, w j ≤ 12/67 * (n + δ) := by
  have hnR : (59:ℝ) ≤ n := by exact_mod_cast hn
  have hU : 0 < n+δ := by linarith
  have hmix := PG.mixed_average (l := 38/233) (M₃ := 14/25) (M₄ := 3/5) (f := stepF n (n+δ) w)
    (by norm_num) (by norm_num)
    (pad_floor_integrable hw0 hw1 (fun t => (n+δ)*(1-t)) (by fun_prop))
    (fun x y z hx hy hz h => by
      have := times_bound hδ0 hδ1 hD hn [x,y,z] (by simp [-mem_Icc, hx, hy, hz]) (by simp)
        (by simp only [List.sum_cons, List.sum_nil]; linarith)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at this
      norm_num at this
      linarith)
    (fun x y z t hx hy hz ht h => by
      have := times_bound hδ0 hδ1 hD hn [x,y,z,t] (by simp [-mem_Icc, hx, hy, hz, ht]) (by simp)
        (by simp only [List.sum_cons, List.sum_nil]; linarith)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at this
      norm_num at this
      linarith)
  have hI := integral_stepF hw0 hw1 hδ0 hU
  rw [← hI]
  have : ∫ t in (0:ℝ)..1, stepF n (n+δ) w t ≤ 12/67 := by linarith
  nlinarith

end Shortcut.W8T.R8All.Tail
end

#print axioms Shortcut.W8T.R8All.Tail.third_large_tail
