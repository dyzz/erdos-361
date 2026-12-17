module
public import Erdos361.Paper.Defs
public import Erdos361.W0.EnvelopeLower
public import Erdos361.W0.SmallCutoff

@[expose] public section


/-!
# Numerical basics for the counting sections (§§7, 8, 10, 11, 12)

* `Phi` as a finite sum, its value for `x ≥ 1/2`, `x ≥ 1/3`, upper and lower bounds;
* lower bounds for the budget `W` in terms of `r = 1/d`, from the first band of `U_k` and from the
  corner values of the staircase.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.W0Contract Erdos361.W0Foundations

namespace Erdos361.Paper.Num

/-! ## `Phi` -/

theorem phi_eq_sum {x u : ℝ} (hx : 0 < x) {N : ℕ} (hN : u ≤ N * x) :
    Phi x u = ∑ j ∈ Finset.range N, max 0 (u - (j : ℝ) * x) := by
  unfold Phi
  have hle : ⌈u / x⌉₊ ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hx).mpr hN)
  refine Finset.sum_subset (Finset.range_mono hle) fun j _ hj => ?_
  have hj' : ⌈u / x⌉₊ ≤ j := by simpa using hj
  have := (div_le_iff₀ hx).mp (Nat.ceil_le.mp hj')
  exact max_eq_left (by linarith)

theorem phi_nonneg (x u : ℝ) : 0 ≤ Phi x u := Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- `Φ_x(u) = u₊ + (u-x)₊` for `u ≤ 2x`. -/
theorem phi_two {x u : ℝ} (hx : 0 < x) (h : u ≤ 2 * x) :
    Phi x u = max 0 u + max 0 (u - x) := by
  rw [phi_eq_sum hx (N := 2) (by exact_mod_cast h)]
  simp [Finset.sum_range_succ]

/-- `Φ_x(1-x) = 1 - x` for `x ∈ [1/2,1]`. -/
theorem phi_dense {x : ℝ} (h : 1 / 2 ≤ x) (h1 : x ≤ 1) : Phi x (1 - x) = 1 - x := by
  rw [phi_two (by linarith) (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- `Φ_x(1-x) = 2 - 3x` for `x ∈ [1/3,1/2]`. -/
theorem phi_third {x : ℝ} (h : 1 / 3 ≤ x) (h1 : x ≤ 1 / 2) : Phi x (1 - x) = 2 - 3 * x := by
  rw [phi_two (by linarith) (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- Every partial sum without positive parts is a lower bound. -/
theorem phi_ge {x u : ℝ} (hx : 0 < x) (n : ℕ) :
    n * u - x * (n * (n - 1) / 2) ≤ Phi x u := by
  obtain ⟨N, hN⟩ := exists_nat_ge (u / x)
  have hN' : u ≤ ((max N n : ℕ) : ℝ) * x :=
    ((div_le_iff₀ hx).mp hN).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) hx.le)
  rw [phi_eq_sum hx hN']
  have h1 : ∑ j ∈ Finset.range n, (u - (j : ℝ) * x) = n * u - x * (n * (n - 1) / 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih ((hN.trans' le_rfl) |> fun _ => ?_)]
      · push_cast; ring
      · exact ((div_le_iff₀ hx).mp hN).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) hx.le)
  rw [← h1]
  calc _ ≤ ∑ j ∈ Finset.range n, max 0 (u - (j : ℝ) * x) :=
        Finset.sum_le_sum fun _ _ => le_max_right _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
        fun _ _ _ => le_max_left _ _

/-- `Φ_x(1-x)` is one of the affine functions `n - n(n+1)x/2`. -/
theorem phi_one_exists {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    ∃ n : ℕ, (n : ℝ) * x ≤ 1 ∧ 1 ≤ ((n : ℝ) + 1) * x ∧
      Phi x (1 - x) = n - x * (n * (n + 1) / 2) := by
  set n := ⌊1 / x⌋₊ with hn
  have a1 : (n : ℝ) * x ≤ 1 := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have a2 : 1 ≤ ((n : ℝ) + 1) * x := ((div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (1 / x))).le
  refine ⟨n, a1, a2, ?_⟩
  rw [phi_eq_sum hx (N := n) (by linarith)]
  have : ∀ k : ℕ, k ≤ n → ∑ j ∈ Finset.range k, max 0 (1 - x - (j : ℝ) * x) =
      k - x * (k * (k + 1) / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega), max_eq_right]
      · push_cast; ring
      · have : ((k : ℝ) + 1) * x ≤ n * x :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hx.le
        linarith
  exact this n le_rfl

/-- `Φ_w(1-w) ≤ (n+2)²/(4(n+3))` for `w ≥ 2/(n+3)`. -/
theorem phi_one_le {x : ℝ} (n : ℕ) (hx : 2 / ((n : ℝ) + 3) ≤ x) (h1 : x ≤ 1) :
    Phi x (1 - x) ≤ ((n : ℝ) + 2) ^ 2 / (4 * ((n : ℝ) + 3)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  obtain ⟨k, -, -, hk⟩ := phi_one_exists hx0 h1
  rw [hk, le_div_iff₀ (by positivity)]
  have h2 : 2 ≤ x * ((n : ℝ) + 3) := (div_le_iff₀ hn).mp hx
  have hk0 : (0 : ℝ) ≤ k := by positivity
  nlinarith [sq_nonneg ((n : ℝ) + 2 - 2 * k), mul_nonneg hk0 (by linarith : (0:ℝ) ≤ k + 1),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hk0 (by linarith : (0:ℝ) ≤ k + 1))]

/-! ## Lower bounds for the budget -/

/-- First band of `U_{n+1}`, complete: `r ≤ n+1 ⇒ W ≥ 2r/((n+1)(n+2))`. -/
theorem W_ge_band {r W : ℝ} (hr : 0 < r) (hW : 2 * (r * envelope (1 / r)) ≤ W) (n : ℕ)
    (h : r ≤ (n : ℝ) + 1) : 2 * r / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ W := by
  have h1 := Erdos361.W0SmallCutoff.first_band_lower n (d := 1 / r) (by positivity)
    (one_div_le_one_div_of_le hr h)
  refine le_trans ?_ hW
  have := mul_le_mul_of_nonneg_left h1 hr.le
  calc 2 * r / (((n : ℝ) + 1) * ((n : ℝ) + 2)) = 2 * (r * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) := by
        ring
    _ ≤ _ := by linarith

/-- First band of `U_n`, cut at `d = 1/r`: `n ≤ r ⇒ W ≥ 2 - 2r/(n+1)` (`n ≥ 1`). -/
theorem W_ge_line {r W : ℝ} (hr : 0 < r) (hW : 2 * (r * envelope (1 / r)) ≤ W) (n : ℕ) (hn : 1 ≤ n)
    (h : (n : ℝ) ≤ r) (h' : r ≤ (n : ℝ) + 1) : 2 - 2 * r / ((n : ℝ) + 1) ≤ W := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast at h h' ⊢
  have e1 : 1 / r ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hk h
  have e2 : 1 / ((k : ℝ) + 2) ≤ 1 / r := one_div_le_one_div_of_le hr (by linarith)
  have h1 := Shortcut.W8UP.envelope_first_gamma k (b := 1 / r) (d := 1 / r) e1 e2 le_rfl
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  have e3 : r * (1 / r - 1 / ((k : ℝ) + 2)) = 1 - r / ((k : ℝ) + 2) := by field_simp
  rw [e3] at h2
  have e4 : 2 * r / ((k : ℝ) + 1 + 1) = 2 * (r / ((k : ℝ) + 2)) := by
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; ring
  rw [e4]; linarith

/-- `W ≥ 2/(n+3)` for `n ≤ r ≤ n+1`, `n ≥ 1`. -/
theorem W_ge_const {r W : ℝ} (hW : 2 * (r * envelope (1 / r)) ≤ W) (n : ℕ) (hn : 1 ≤ n)
    (h : (n : ℝ) ≤ r) (h' : r ≤ (n : ℝ) + 1) : 2 / ((n : ℝ) + 3) ≤ W := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := by linarith
  have a := W_ge_band hr hW n h'
  have b := W_ge_line hr hW n hn h h'
  rw [div_le_iff₀ (by positivity)] at a ⊢
  have b' : (2 - W) * ((n : ℝ) + 1) ≤ 2 * r := by
    have : 2 - W ≤ 2 * r / ((n : ℝ) + 1) := by linarith
    exact (le_div_iff₀ (by positivity)).mp this
  nlinarith

theorem envelope_lip {d₁ d₂ : ℝ} (h0 : 0 ≤ d₁) (h : d₁ ≤ d₂) :
    envelope d₂ ≤ envelope d₁ + (d₂ - d₁) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro y ⟨k, rfl⟩
  have h1 : intervalMass (gamma k) d₁ ≤ envelope d₁ :=
    le_csSup (envelope_bddAbove d₁ h0) ⟨k, rfl⟩
  have h2 := intervalMass_lipschitz (gamma k) h
  change intervalMass (gamma k) d₂ ≤ _
  linarith

/-- The first `j` bands of `U_k` (`j ≤ k`): `S(j/k) ≥ j(j+1)/(2k(k+1))`. -/
theorem envelope_bands (k j : ℕ) (hk : 1 ≤ k) (hj : j ≤ k) :
    (j : ℝ) * (j + 1) / (2 * (k * (k + 1))) ≤ envelope ((j : ℝ) / k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have key := Erdos361.W0EnvelopeLower.intervals_le_envelope (n := j) n (d := (j : ℝ) / ((n + 1 : ℕ) : ℝ))
    (by positivity) (fun i => ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 2)) (fun i => ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1))
    (fun i => by positivity)
    (fun i => div_le_div_of_nonneg_left (by positivity) hn (by linarith))
    (fun i => by
      push_cast
      exact div_le_div_of_nonneg_right (by exact_mod_cast i.2) hn.le)
    (fun i => Set.subset_iUnion (fun j : ℕ => Set.Ioo (((j : ℝ) + 1) / ((n : ℝ) + 2))
      (((j : ℝ) + 1) / ((n : ℝ) + 1))) (i : ℕ))
    (by
      have aux : ∀ a b : Fin j, (a : ℕ) < b → Disjoint
          (Set.Ioo (((a : ℕ) + 1 : ℝ) / ((n : ℝ) + 2)) (((a : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)))
          (Set.Ioo (((b : ℕ) + 1 : ℝ) / ((n : ℝ) + 2)) (((b : ℕ) + 1 : ℝ) / ((n : ℝ) + 1))) := by
        intro a b hab
        refine Set.disjoint_left.mpr fun t ht ht' => ?_
        have h1 : ((a : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) ≤ ((b : ℕ) + 1 : ℝ) / ((n : ℝ) + 2) := by
          rw [div_le_div_iff₀ hn hn2]
          have h2 : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hab
          have h3 : ((b : ℕ) : ℝ) ≤ n := by
            have := b.2; have : (b : ℕ) ≤ n := by omega
            exact_mod_cast this
          nlinarith
        linarith [ht.2, ht'.1]
      intro a b hab
      rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h) : (a : ℕ) ≠ b) with h | h
      · exact aux a b h
      · exact (aux b a h).symm)
  refine le_trans (le_of_eq ?_) key
  have e : ∀ i : Fin j, ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) - ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 2) =
      ((i : ℕ) + 1 : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    intro i; field_simp; ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ) + 1) j, sum_range_succ_one]
  push_cast; field_simp; ring

/-- A value `s ≤ S(D)` gives `W ≥ 2 s r` for `r ≤ 1/D` and `W ≥ 2 - 2 (D - s) r` for `r ≥ 1/D`. -/
theorem W_ge_right {r W D s : ℝ} (hr : 0 < r) (hW : 2 * (r * envelope (1 / r)) ≤ W)
    (hs : s ≤ envelope D) (h : D * r ≤ 1) : 2 * (s * r) ≤ W := by
  have : envelope D ≤ envelope (1 / r) := envelope_mono ((le_div_iff₀ hr).mpr h)
  have := mul_le_mul_of_nonneg_left (hs.trans this) hr.le
  linarith

theorem W_ge_left {r W D s : ℝ} (hr : 0 < r) (hW : 2 * (r * envelope (1 / r)) ≤ W)
    (hs : s ≤ envelope D) (h : 1 ≤ D * r) : 2 - 2 * ((D - s) * r) ≤ W := by
  have h1 := envelope_lip (d₁ := 1 / r) (by positivity) ((div_le_iff₀ hr).mpr h)
  have h2 := mul_le_mul_of_nonneg_left (hs.trans h1) hr.le
  have e : r * (envelope (1 / r) + (D - 1 / r)) = r * envelope (1 / r) + D * r - 1 := by
    have : r * (1 / r) = 1 := by field_simp
    linear_combination -this
  rw [e] at h2; linarith [mul_comm s r]

theorem S_one_four : (1 : ℝ) / 20 ≤ envelope (1 / 4) := by
  have := envelope_bands 4 1 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
theorem S_two_seven : (3 : ℝ) / 56 ≤ envelope (2 / 7) := by
  have := envelope_bands 7 2 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
theorem S_three_ten : (3 : ℝ) / 55 ≤ envelope (3 / 10) := by
  have := envelope_bands 10 3 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
theorem S_one_three : (1 : ℝ) / 12 ≤ envelope (1 / 3) := by
  have := envelope_bands 3 1 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
theorem S_two_five : (1 : ℝ) / 10 ≤ envelope (2 / 5) := by
  have := envelope_bands 5 2 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
theorem S_three_seven : (3 : ℝ) / 28 ≤ envelope (3 / 7) := by
  have := envelope_bands 7 3 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
theorem S_one_two : (1 : ℝ) / 6 ≤ envelope (1 / 2) := by
  have := envelope_bands 2 1 (by norm_num) (by norm_num); norm_num at this ⊢; exact this

/-- `W_*` of §§7–8: `2 ≤ r ≤ 3 ⇒ W ≥ max(2 - 2r/3, 5/6 - 11r/72, r/6)`. -/
theorem W_upper {r W : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3) (hW : 2 * (r * envelope (1 / r)) ≤ W) :
    2 - 2 * r / 3 ≤ W ∧ 5 / 6 - 11 * r / 72 ≤ W ∧ r / 6 ≤ W := by
  have hr : 0 < r := by linarith
  have a := W_ge_left hr hW S_one_two (by linarith)
  have b := W_ge_right hr hW S_one_three (by linarith)
  refine ⟨by linarith, ?_, by linarith⟩
  rcases le_total r (7 / 3) with h | h
  · have c := W_ge_right hr hW S_three_seven (by linarith)
    linarith
  · have c := W_ge_left hr hW S_three_seven (by linarith)
    rcases le_total r (5 / 2) with h' | h'
    · have e := W_ge_right hr hW S_two_five (by linarith)
      linarith
    · have e := W_ge_left hr hW S_two_five (by linarith)
      linarith

/-- §§10–12: `3 ≤ r ≤ 4 ⇒ W ≥ max(2 - r/2, (28 - r)/69, 28/79)`. -/
theorem W_three {r W : ℝ} (h2 : 3 ≤ r) (h3 : r ≤ 4) (hW : 2 * (r * envelope (1 / r)) ≤ W) :
    2 - r / 2 ≤ W ∧ (28 - r) / 69 ≤ W ∧ 28 / 79 ≤ W := by
  have hr : 0 < r := by linarith
  have a := W_ge_left hr hW S_one_three (by linarith)
  have b := W_ge_right hr hW S_one_four (by linarith)
  have key : (28 - r) / 69 ≤ W := by
    rcases le_total r (10 / 3) with h | h
    · have c := W_ge_right hr hW S_three_ten (by linarith)
      rcases le_total r (220 / 67) with h' | h' <;> linarith
    · have c := W_ge_left hr hW S_three_ten (by linarith)
      rcases le_total r (7 / 2) with h' | h'
      · have e := W_ge_right hr hW S_two_seven (by linarith)
        rcases le_total r (3080 / 921) with h'' | h'' <;> linarith
      · have e := W_ge_left hr hW S_two_seven (by linarith)
        rcases le_total r (280 / 79) with h'' | h'' <;> linarith
  refine ⟨by linarith, key, ?_⟩
  rcases le_total r (280 / 79) with h | h <;> linarith

end Erdos361.Paper.Num
end
