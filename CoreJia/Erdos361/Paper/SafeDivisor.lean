module
public import Erdos361.Paper.Vacancy
public import Erdos361.Paper.NumBasic

@[expose] public section


/-!
# The divisor bound, for ordinary and safe points at once

* `joint_divisor`: the bound `h_*(d)` for `(μ(M[d]) + μ(J[d]))/2`, when the labels of `M[d]`
  generate.  Both deficits up to the target time are estimated by `vacancy_phi`; `phi_pair_le`
  replaces the two masses by their mean.  The target time `T ≥ 0` is arbitrary.
* `safe_divisor_gen`: the case of safe points.  The ordinary case is `divisor_bound_top` in
  `Paper/Center.lean`.
* `safe_divisor`: the same without the generation hypothesis, in the form `h_*(d) ≤ d/(n+1)`.
* `labels_top_of_failure`, `labels_layer_top`: §10, "源的截断标签生成全群".
* `row_short_low`: §10, "底层独占时的短反射".  Since `safe_divisor_gen` holds for every cutoff, the
  ranges `q = 1`, `1 < q < 2` and `q ≥ 2` of the paper are treated uniformly.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul RelSource safe)
open CoreJiaR7Counted (L V layer)
open Shortcut.W8UP (labels)

namespace Erdos361.Paper

/-! ## Numerical lemmas -/

/-- The two deficits are largest when the masses are equal: for `y ≤ x ≤ 1` and `b = (x + y)/2`,
`Φ_x(1 - x) + Φ_x(1 - y) ≤ 2 Φ_b(1 - b)`.  The two initial terms have the sum `2 (1 - b)`, and each
later pair `(1 - (j+2) x)₊ + (1 - 2b - j x)₊` does not increase with `x`. -/
theorem phi_pair_le {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    Phi x (1 - x) + Phi x (1 - y) ≤ 2 * Phi ((x + y) / 2) (1 - (x + y) / 2) := by
  have hx : 0 < x := hy.trans_le hyx
  obtain ⟨b, hb⟩ : ∃ b, b = (x + y) / 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by linarith
  have hbx : b ≤ x := by linarith
  rw [← hb]
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / b)
  have hNb : 1 ≤ N * b := (div_le_iff₀ hb0).mp hN
  have hNx : N * b ≤ N * x := mul_le_mul_of_nonneg_left hbx (Nat.cast_nonneg N)
  rw [Phi_eq_sum hx (N := N + 1) (by push_cast; linarith),
    Phi_eq_sum hx (N := N + 1) (by push_cast; linarith),
    Phi_eq_sum hb0 (N := N + 1) (by push_cast; linarith),
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  rw [max_eq_right (by linarith : 0 ≤ 1 - x), max_eq_right (by linarith : 0 ≤ 1 - y),
    max_eq_right (by linarith : 0 ≤ 1 - b)]
  have h : ∑ j ∈ Finset.range N, max 0 (1 - x - ((j + 1 : ℕ) : ℝ) * x) +
      ∑ j ∈ Finset.range N, max 0 (1 - y - ((j + 1 : ℕ) : ℝ) * x) ≤
      2 * ∑ j ∈ Finset.range N, max 0 (1 - b - ((j + 1 : ℕ) : ℝ) * b) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := mul_le_mul_of_nonneg_left hbx (Nat.cast_nonneg (α := ℝ) j)
    rw [two_mul]
    push_cast
    exact add_le_add (max_le_max le_rfl (by linarith)) (max_le_max le_rfl (by linarith))
  linarith

/-- `h_*(d) ≤ d/(n+1)` when `n d ≤ 1`, from `(k-n)(k-n-1) ≥ 0`. -/
theorem divisor_line_le {d : ℝ} (hd : 0 < d) {n k : ℕ} (hk : 1 ≤ k) (hn : (n : ℝ) * d ≤ 1) :
    (2 * k * d - 1) / (k * (k + 1)) ≤ d / (n + 1) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (0 : ℝ) ≤ ((k : ℝ) - n) * (k - n - 1) := by
    rcases Nat.lt_or_ge n k with h | h
    · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have : (k : ℝ) ≤ n := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith [mul_nonneg hd.le key, mul_le_mul_of_nonneg_right hn (by linarith : (0 : ℝ) ≤ n + 1)]

/-- The lines `(2j-q)/(j(j+1))` are largest at `j = ⌊q⌋ + 1`. -/
theorem line_le_floor {q : ℝ} (hq : 0 ≤ q) {j : ℕ} (hj : 1 ≤ j) :
    (2 * j - q) / (j * (j + 1)) ≤
      (2 * ((⌊q⌋₊ : ℝ) + 1) - q) / (((⌊q⌋₊ : ℝ) + 1) * ((⌊q⌋₊ : ℝ) + 2)) := by
  have h1 : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq
  have h2 : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
  generalize ⌊q⌋₊ = N at h1 h2 ⊢
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  suffices h : 0 ≤ ((j : ℝ) - (N + 1)) * (2 * j * (N + 1) - q * (j + N + 2)) by nlinarith
  rcases lt_trichotomy j (N + 1) with h | h | h
  · have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp h
    refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ j + N + 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ N + 2) (sub_nonneg.mpr hj')]
  · rw [h]; push_cast; simp
  · have hj' : (N : ℝ) + 2 ≤ j := by exact_mod_cast h
    refine mul_nonneg (by linarith) ?_
    nlinarith [mul_le_mul_of_nonneg_right h2.le (by linarith : (0 : ℝ) ≤ j + N + 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ N + 1) (sub_nonneg.mpr hj')]

/-- The two first-band lines of the envelope: `S(d) ≥ d/(n+3)`, `n = ⌊1/d⌋`. -/
theorem envelope_ge_floor {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    d / ((⌊1 / d⌋₊ : ℝ) + 3) ≤ envelope d := by
  have h1 : (⌊1 / d⌋₊ : ℝ) * d ≤ 1 := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have h2 : 1 < ((⌊1 / d⌋₊ : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have h3 : 1 ≤ ⌊1 / d⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hd).mpr hd1)
  obtain ⟨m, hm⟩ : ∃ m, ⌊1 / d⌋₊ = m + 1 := ⟨⌊1 / d⌋₊ - 1, by omega⟩
  rw [hm] at h1 h2 ⊢
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at h1 h2 ⊢
  have a := Shortcut.W8UP.envelope_first_gamma m (b := d) (d := d)
    ((le_div_iff₀ (by positivity)).mpr (by linarith))
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) le_rfl
  have b := Erdos361.W0SmallCutoff.first_band_lower (m + 1) hd.le
    (by push_cast; exact (div_le_iff₀ (by positivity)).mpr (by linarith))
  push_cast at b
  rcases le_total (d * ((m + 2) * (m + 3))) (m + 4) with h | h
  · refine le_trans ?_ b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · refine le_trans ?_ a
    rw [div_le_iff₀ (by positivity), sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le,
      ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith

/-! ## The divisor bound -/

section Divisor
variable {Q : Type} [AddCommGroup Q] [Fintype Q]

/-- **The joint divisor bound**, when the labels up to `d` generate.  `J ⊆ M` absorbs `M`, has
positive mass, and no point of `J` is complementary to a point of `M` for the target `(T, η)`.
For `J = M` this is the bound for ordinary families (`divisor_bound_top`), for `T = 1` and
`J = J_η(M)` the bound for safe points (`safe_divisor_gen`). -/
theorem joint_divisor {Q : Type*} [AddCommGroup Q] [Fintype Q] {M J : Q → Set ℝ}
    (hM : RelSource M) {η : Q} {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T)
    (hJm : ∀ q, MeasurableSet (J q)) (hJM : ∀ q, J q ⊆ M q)
    (hadd : ∀ g h s t, s ∈ J g → t ∈ M h → s + t ∈ J (g + h))
    (hmiss : ∀ g s, s ∈ J g → T - s ∉ M (η - g)) (hJ : 0 < prefixMass J d)
    (hgen : labels M d = ⊤) :
    ∃ k : ℕ, 1 ≤ k ∧ (prefixMass M d + prefixMass J d) / 2 ≤ (2 * k * d - T) / (k * (k + 1)) := by
  have hMm : ∀ q, MeasurableSet (M q) := fun q => (hM.closed q).measurableSet
  have hle : prefixMass J d ≤ prefixMass M d := CoreJiaR7Counted.prefixMass_mono_set hJM d
  have hx := hJ.trans_le hle
  -- the two deficits up to time `T`
  have h1 := vacancy_phi hM hd hgen hx hMm (fun _ => subset_rfl) hM.additive hx T
  have h2 := vacancy_phi hM hd hgen hx hJm hJM hadd hJ T
  have h3 := CoreJiaR7Counted.reflect_pair hJm hMm hT η
    (fun h a b ha hb _ _ hab => hmiss h a ha (by rwa [show T - a = b by linarith]))
  have h4 := phi_pair_le (div_pos hJ hd) (div_le_div_of_nonneg_right hle hd.le)
    ((div_le_one hd).mpr (CoreJiaR7Counted.prefixMass_le_self M hd.le))
  have eb : (prefixMass M d / d + prefixMass J d / d) / 2 =
      (prefixMass M d + prefixMass J d) / 2 / d := by ring
  rw [eb] at h4
  obtain ⟨b, hb⟩ : ∃ b, b = (prefixMass M d + prefixMass J d) / 2 := ⟨_, rfl⟩
  rw [← hb] at h4 ⊢
  have hb0 : 0 < b := by linarith
  have hbd : b ≤ d := by linarith [CoreJiaR7Counted.prefixMass_le_self M hd.le]
  -- `T ≤ 2 d Φ(1 - b/d) = 2 k d - k (k + 1) b` with `k = ⌊d/b⌋`
  obtain ⟨k, -, hk1, hk⟩ := Num.phi_one_exists (div_pos hb0 hd) ((div_le_one hd).mpr hbd)
  rw [hk] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 hd.le
  have e : d * (2 * (k - b / d * (k * (k + 1) / 2))) = 2 * k * d - b * (k * (k + 1)) := by
    field_simp
  rw [e] at h5
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- `b = d`
    refine ⟨1, le_rfl, ?_⟩
    norm_num at h5 ⊢
    linarith
  · refine ⟨k, hk0, ?_⟩
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- **§6, divisor bound for safe points**, generating case (any positive cutoff). -/
theorem safe_divisor_gen {M : Q → Set ℝ} (hM : RelSource M) {η : Q} {d : ℝ}
    (hd : 0 < d) (hJ : 0 < prefixMass (safe M η) d) (hgen : labels M d = ⊤) :
    ∃ k : ℕ, 1 ≤ k ∧ (prefixMass M d + prefixMass (safe M η) d) / 2 ≤
      (2 * k * d - 1) / (k * (k + 1)) :=
  joint_divisor hM hd zero_le_one (fun g => CoreJiaR7Counted.safe_measurable hM g)
    (CoreJiaR7.safe_subset M η) (fun _ _ _ _ hs ht => CoreJiaR7.safe_add hM hs ht)
    (fun _ _ hs => hs.2) hJ hgen

/-- **§6, divisor bound for safe points**, target among the labels. -/
theorem safe_divisor_mem {M : Q → Set ℝ} (hM : RelSource M) {η : Q} {d : ℝ}
    (hd : 0 < d) (hJ : 0 < prefixMass (safe M η) d) {n : ℕ} (hn : (n : ℝ) * d ≤ 1)
    (hη : η ∈ labels M d) :
    (prefixMass M d + prefixMass (safe M η) d) / 2 ≤ d / ((n + 1) * (labels M d).index) := by
  classical
  set K := labels M d with hK
  let _ : Fintype K := Fintype.ofFinite K
  have hs : ∀ g, (M g ∩ Icc 0 d).Nonempty → g ∈ K := fun g ⟨t, ht, htd⟩ =>
    Shortcut.W8UP.labels_mem ht htd
  have e1 := Shortcut.W8UP.restrict_mass' K hs
  have e2 := Shortcut.W8UP.restrict_mass' K (X := safe M η) (d := d)
    fun g ⟨t, ht, htd⟩ => hs g ⟨t, ht.1, htd⟩
  have hi := Shortcut.W8UP.one_le_index K
  have e3 : (fun k : K => safe M η k) = safe (fun k : K => M k) (⟨η, hη⟩ : K) := by
    funext k; ext t; simp [safe]
  rw [e3] at e2
  obtain ⟨k, hk, h⟩ := safe_divisor_gen (Shortcut.W8UP.restrict_rel hM K)
    (η := (⟨η, hη⟩ : K)) hd (by rw [e2]; positivity) (AddSubgroup.closure_preimage_eq_top _)
  rw [e1, e2] at h
  have h' := h.trans (divisor_line_le hd hk hn)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  rw [le_div_iff₀ hn1] at h'
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Target outside the labels: the index bound. -/
theorem safe_divisor_notMem {M : Q → Set ℝ} {η : Q} {d : ℝ} (hd : 0 ≤ d) :
    (prefixMass M d + prefixMass (safe M η) d) / 2 ≤ d / (labels M d).index := by
  have h1 := CoreJiaOrdinaryThird.support_capacity (Ω := M) (labels M d) hd
    (fun g hg => AddSubgroup.subset_closure hg)
  have h2 : prefixMass (safe M η) d ≤ prefixMass M d :=
    CoreJiaR7Counted.prefixMass_mono_set (CoreJiaR7.safe_subset M η) d
  linarith

/-- **§6, divisor bound for safe points.** -/
theorem safe_divisor {M : Q → Set ℝ} (hM : RelSource M) {η : Q} {d : ℝ}
    (hd : 0 < d) (hJ : 0 < prefixMass (safe M η) d) {n : ℕ} (hn : (n : ℝ) * d ≤ 1) :
    (η ∈ labels M d → (prefixMass M d + prefixMass (safe M η) d) / 2 ≤
      d / ((n + 1) * (labels M d).index)) ∧
    (η ∉ labels M d → (prefixMass M d + prefixMass (safe M η) d) / 2 ≤
      d / (labels M d).index) :=
  ⟨safe_divisor_mem hM hd hJ hn, fun _ => safe_divisor_notMem hd.le⟩

end Divisor

/-! ## §10: the labels of a counterexample generate -/

section Failure
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- §10: the labels up to `d` of a source violating the budget generate `G`. -/
theorem labels_top_of_failure {M : G → Set ℝ} {ν : G} {d B : ℝ}
    (hP : Pays ν d B) (hd : 0 < d) (hd3 : d < 1 / 3) (hM : RelSource M)
    (hJ : 0 < prefixMass (safe M ν) d)
    (hfail : 2 * B < prefixMass M d + prefixMass (safe M ν) d) : labels M d = ⊤ := by
  by_contra hne
  obtain ⟨h1, h2⟩ := safe_divisor hM (η := ν) hd hJ (n := ⌊1 / d⌋₊)
    ((le_div_iff₀ hd).mp (Nat.floor_le (by positivity)))
  by_cases hν : ν ∈ labels M d
  · have hi : (2 : ℝ) ≤ (labels M d).index := by
      have h0 := (labels M d).index_ne_zero_of_finite
      have h1 : (labels M d).index ≠ 1 := fun h => hne (AddSubgroup.index_eq_one.mp h)
      exact_mod_cast (by omega : 2 ≤ (labels M d).index)
    have hn : (1 : ℝ) ≤ ⌊1 / d⌋₊ := by
      exact_mod_cast Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hd).mpr (by linarith))
    have h3 : d / (((⌊1 / d⌋₊ : ℝ) + 1) * (labels M d).index) ≤ d / ((⌊1 / d⌋₊ : ℝ) + 3) :=
      div_le_div_of_nonneg_left hd.le (by positivity) (by nlinarith)
    linarith [h1 hν, envelope_ge_floor hd (by linarith), hP.env]
  · linarith [h2 hν, hP.index _ hν]

/-- Generation passes to the bottom layer of a quotient. -/
theorem labels_layer_top {π : G →+ H} (hπ : Function.Surjective π) {M : G → Set ℝ} {d : ℝ}
    (h : labels M d = ⊤) : labels (layer π M 0) d = ⊤ := by
  rw [eq_top_iff]
  have hle : labels M d ≤ (labels (layer π M 0) d).comap π := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro g ⟨t, ht, htd⟩
    exact Shortcut.W8UP.labels_mem
      ((CoreJiaR7Counted.mem_layer_zero_iff π M (π g) t).mpr ⟨g, rfl, ht⟩) htd
  intro y _
  obtain ⟨g, rfl⟩ := hπ y
  exact hle (h ▸ AddSubgroup.mem_top g)

/-- **§10, short reflection for `q = r/p ≥ 1`** (field `short_low` of `LowRows`).  Only the
generation of the quotient by the bottom layer is used: neither the budget, nor cyclicity, nor
`3 ≤ p`, nor `1 ≤ q` is needed. -/
theorem row_short_low {π : G →+ H} {M : G → Set ℝ} {ν : G} {d : ℝ}
    (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    (hν : InMul (Nat.card π.ker) ν) (hgen : labels (layer π M 0) d = ⊤)
    (hV : 0 < V π M ν d 0) :
    L π M d 0 / d + V π M ν d 0 / d ≤
      2 * (2 * ((⌊1 / d / (Nat.card π.ker : ℝ)⌋₊ : ℝ) + 1) - 1 / d / (Nat.card π.ker : ℝ)) /
        (((⌊1 / d / (Nat.card π.ker : ℝ)⌋₊ : ℝ) + 1) *
          ((⌊1 / d / (Nat.card π.ker : ℝ)⌋₊ : ℝ) + 2)) := by
  obtain ⟨g₁, hg₁⟩ := hν
  have hpR : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp.pos
  set p : ℝ := (Nat.card π.ker : ℝ) with hpdef
  set τ : ℝ := 1 / p with hτdef
  have hτ : 0 < τ := by positivity
  -- the bottom layer in the unit of time `1/p`
  set X : H → Set ℝ := fun h => (fun x => τ * x) ⁻¹' layer π M 0 h with hX
  set Y : H → Set ℝ := fun h => (fun x => τ * x) ⁻¹' layer π (safe M ν) 0 h with hY
  have hXrel : RelSource X := Shortcut.W8UP.scaled_rel (Shortcut.W8UP.layer_rel hM hp) hτ
  have hXm : prefixMass X (d / τ) = L π M d 0 / τ := CoreJiaR7Counted.prefixMass_scaled _ hτ d
  have hYm : prefixMass Y (d / τ) = V π M ν d 0 / τ := CoreJiaR7Counted.prefixMass_scaled _ hτ d
  have hYsafe : ∀ h, Y h ⊆ safe X (π g₁) h := by
    intro h t ht
    refine ⟨CoreJiaR7Counted.layer_mono_source π (CoreJiaR7.safe_subset M ν) 0 h ht, fun hc => ?_⟩
    refine CoreJiaR7Counted.short_point hM hp.pos hg₁ ht ?_
    have hc' : τ * (1 - t) ∈ layer π M 0 (π g₁ - h) := hc
    rwa [mul_sub, mul_one] at hc'
  have hmono := CoreJiaR7Counted.prefixMass_mono_set hYsafe (d / τ)
  rw [hYm] at hmono
  have hgen' : labels X (d / τ) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro h ⟨t, ht, ht0, htd⟩
    refine Shortcut.W8UP.labels_mem (t := t / τ) ?_
      ⟨div_nonneg ht0 hτ.le, div_le_div_of_nonneg_right htd hτ.le⟩
    change τ * (t / τ) ∈ layer π M 0 h
    rwa [mul_div_cancel₀ t hτ.ne']
  obtain ⟨k, hk, h⟩ := safe_divisor_gen hXrel (η := π g₁) (div_pos hd hτ)
    ((div_pos hV hτ).trans_le hmono) hgen'
  rw [hXm] at h
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hline := line_le_floor (q := 1 / d / p) (by positivity) hk
  have h1 : (L π M d 0 / τ + V π M ν d 0 / τ) / 2 ≤ (2 * k * (d / τ) - 1) / (k * (k + 1)) := by
    linarith
  have h2 : L π M d 0 / d + V π M ν d 0 / d ≤ 2 * ((2 * k - 1 / d / p) / (k * (k + 1))) := by
    have e1 : L π M d 0 / d + V π M ν d 0 / d =
        2 * (τ / d) * ((L π M d 0 / τ + V π M ν d 0 / τ) / 2) := by field_simp
    have e2 : 2 * ((2 * k - 1 / d / p) / (k * (k + 1))) =
        2 * (τ / d) * ((2 * k * (d / τ) - 1) / (k * (k + 1))) := by
      rw [hτdef]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [mul_div_assoc]
  linarith

end Failure

end Erdos361.Paper
end
