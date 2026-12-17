module
public import Erdos361.Paper.SafeDivisor
public import Erdos361.Paper.NumBasic
public import Erdos361.Paper.Budget
public import Erdos361.Paper.Window.Final
public import Erdos361.Layered.Upper.Tools

@[expose] public section


/-!
# §10, kernel of order 2: staircase doubling and the half target

* `envelope_double : S(2d) ≤ 4 S(d)`, `stair_double : P_p(2d) ≤ 4 P_p(d)`,
  `stair_reflect : P_p(1-e) + e - 1/2 = P_p(e)`;
* `envelope_upper_window : S(v) ≤ max (v/4) (v-1/3)` on `[1/3,1/2]`;
* `half_target`: a root `ξ` of the target with `ξ ∈ 6G` whose image obeys a doubled budget.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.Final
open CoreJiaR7 (InMul)

namespace Erdos361.Paper

/-! ## Doubling -/

theorem gamma_half (k : ℕ) {t : ℝ} (ht : 2 * t ∈ gamma k) :
    t ∈ gamma (2 * k + 1) ∪ gamma (2 * k + 2) ∪ ⋃ j : ℕ, {((j : ℝ) + 1) / (2 * k + 3)} := by
  obtain ⟨j, h1, h2⟩ := mem_iUnion.mp ht
  have a : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have b : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [div_lt_iff₀ b] at h1
  rw [lt_div_iff₀ a] at h2
  rcases lt_trichotomy t (((j : ℝ) + 1) / (2 * k + 3)) with h | h | h
  · refine Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ?_, ?_⟩))
    · rw [div_lt_iff₀ (by positivity)]; push_cast; linarith
    · push_cast; convert h using 2; ring
  · exact Or.inr (mem_iUnion.mpr ⟨j, h⟩)
  · refine Or.inl (Or.inl (mem_iUnion.mpr ⟨j, ?_, ?_⟩))
    · push_cast; convert h using 2; ring
    · rw [lt_div_iff₀ (by positivity)]; push_cast; linarith

theorem envelope_double {d : ℝ} (hd : 0 ≤ d) : envelope (2 * d) ≤ 4 * envelope d := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro y ⟨k, rfl⟩
  have hle : ∀ k, intervalMass (gamma k) d ≤ envelope d := fun k =>
    le_csSup (envelope_bddAbove d hd) ⟨k, rfl⟩
  have hsc : volume (gamma k ∩ Icc 0 (2 * d)) =
      ENNReal.ofReal 2 * volume ((fun t : ℝ => 2 * t) ⁻¹' (gamma k ∩ Icc 0 (2 * d))) := by
    rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hnull : volume (⋃ j : ℕ, {((j : ℝ) + 1) / (2 * k + 3)}) = 0 :=
    (countable_iUnion fun _ => countable_singleton _).measure_zero _
  have hsub : (fun t : ℝ => 2 * t) ⁻¹' (gamma k ∩ Icc 0 (2 * d)) ⊆
      (gamma (2 * k + 1) ∩ Icc 0 d) ∪ (gamma (2 * k + 2) ∩ Icc 0 d) ∪
        ⋃ j : ℕ, {((j : ℝ) + 1) / (2 * k + 3)} := by
    rintro t ⟨h1, h2, h3⟩
    have hI : t ∈ Icc 0 d := ⟨by linarith, by linarith⟩
    rcases gamma_half k h1 with (h | h) | h
    · exact Or.inl (Or.inl ⟨h, hI⟩)
    · exact Or.inl (Or.inr ⟨h, hI⟩)
    · exact Or.inr h
  have hv : volume ((fun t : ℝ => 2 * t) ⁻¹' (gamma k ∩ Icc 0 (2 * d))) ≤
      volume (gamma (2 * k + 1) ∩ Icc 0 d) + volume (gamma (2 * k + 2) ∩ Icc 0 d) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
    exact measure_union_le _ _
  have f1 := (intervalMass_lt_top (gamma (2 * k + 1)) d).ne
  have f2 := (intervalMass_lt_top (gamma (2 * k + 2)) d).ne
  change (volume (gamma k ∩ Icc 0 (2 * d))).toReal ≤ _
  rw [hsc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f1, f2⟩) hv
  rw [ENNReal.toReal_add f1 f2] at h3
  have h4 := hle (2 * k + 1)
  have h5 := hle (2 * k + 2)
  unfold intervalMass at h4 h5
  linarith

/-- `P_p` with the vanishing last term included, `m = p - 1`. -/
theorem stair_eq_sum {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : d ≤ 1) :
    stair (m + 1) d = (∑ j ∈ Finset.range (m + 1), max 0 (d - (j : ℝ) / m)) / (m + 1 : ℕ) := by
  unfold stair
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Finset.sum_range_succ, div_self hm', max_eq_left (by linarith), add_zero]

theorem stair_reflect {m : ℕ} (hm : 0 < m) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    stair (m + 1) (1 - e) + (e - 1 / 2) = stair (m + 1) e := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [stair_eq_sum hm h1, stair_eq_sum hm (by linarith : 1 - e ≤ 1),
    ← Finset.sum_range_reflect (fun j : ℕ => max 0 (1 - e - (j : ℝ) / m)) (m + 1)]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      max 0 (1 - e - ((m + 1 - 1 - j : ℕ) : ℝ) / m) = max 0 (e - (j : ℝ) / m) - (e - (j : ℝ) / m) := by
    intro j hj
    have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
    rw [Nat.add_sub_cancel, Nat.cast_sub hj', sub_div, div_self hm'.ne']
    rcases le_total 0 (e - (j : ℝ) / m) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hs : ∑ j ∈ Finset.range (m + 1), (e - (j : ℝ) / m) = ((m : ℝ) + 1) * (e - 1 / 2) := by
    have : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (e - (j : ℝ) / m) =
        ((n : ℝ) + 1) * e - n * (n + 1) / 2 / m := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [this m]; field_simp
  rw [hs]
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at this ⊢
  field_simp
  ring

theorem stair_double {m : ℕ} (hm : 0 < m) {d : ℝ} (h1 : 2 * d ≤ 1) :
    stair (m + 1) (2 * d) ≤ 4 * stair (m + 1) d := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [stair_eq_sum hm h1, stair_eq_sum hm (by linarith), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∑ j ∈ Finset.range (m + 1), max 0 (2 * d - (j : ℝ) / m)
      ≤ ∑ j ∈ Finset.range (2 * (m + 1)), max 0 (2 * d - (j : ℝ) / m) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ => le_max_left _ _
    _ ≤ _ := by
        generalize m + 1 = n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
          have e1 : 2 * d - ((2 * n : ℕ) : ℝ) / m = 2 * (d - (n : ℝ) / m) := by push_cast; ring
          have e2 : 2 * d - ((2 * n + 1 : ℕ) : ℝ) / m ≤ 2 * (d - (n : ℝ) / m) := by
            have : (0 : ℝ) < 1 / m := by positivity
            have e : 2 * d - ((2 * n + 1 : ℕ) : ℝ) / m = 2 * (d - (n : ℝ) / m) - 1 / m := by
              push_cast; ring
            linarith
          rw [e1]
          rcases le_total 0 (d - (n : ℝ) / m) with h | h
          · have a1 : max 0 (2 * (d - (n : ℝ) / m)) = 2 * (d - (n : ℝ) / m) :=
              max_eq_right (by linarith)
            have a2 : max 0 (2 * d - ((2 * n + 1 : ℕ) : ℝ) / m) ≤ 2 * (d - (n : ℝ) / m) :=
              max_le (by linarith) e2
            rw [a1, max_eq_right h]; linarith
          · rw [max_eq_left (by linarith : 2 * (d - (n : ℝ) / m) ≤ 0), max_eq_left h,
              max_eq_left (e2.trans (by linarith))]; linarith

/-! ## The staircase on the upper window -/

theorem envelope_upper_window {v : ℝ} (h1 : 1 / 3 ≤ v) (_h2 : v ≤ 1 / 2) :
    envelope v ≤ max (v / 4) (v - 1 / 3) := by
  have c1 := Window.corners_envelope.c4
  have c2 := Window.corners_envelope.c5
  have c3 := Window.corners_envelope.c6
  rcases le_total v (23 / 60) with a | a
  · exact le_max_of_le_left (by linarith [envelope_mono a])
  rcases le_total v (2 / 5) with b | b
  · exact le_max_of_le_left (by linarith [Num.envelope_lip (by norm_num) a])
  rcases le_total v (59 / 140) with c | c
  · exact le_max_of_le_left (by linarith [envelope_mono c])
  rcases le_total v (3 / 7) with e | e
  · exact le_max_of_le_left (by linarith [Num.envelope_lip (by norm_num) c])
  rcases le_total v (37 / 84) with f | f
  · exact le_max_of_le_left (by linarith [envelope_mono f])
  · exact le_max_of_le_right (by linarith [Num.envelope_lip (by norm_num) f])

/-- Lower bounds of `S` used for `1/6 ≤ d ≤ 1/3`.  Here `S(d) ≥ d/7` for `d > 1/5` and
`S(d) ≥ d/9` for `1/6 ≤ d ≤ 1/5`. -/
theorem envelope_mid {d : ℝ} (h1 : 1 / 6 ≤ d) (h2 : d ≤ 1 / 4) : d - 1 / 9 ≤ 4 * envelope d := by
  have hd : 0 < d := by linarith
  have key : ∀ N : ℕ, 1 / d < N + 1 → d / (N + 3) ≤ envelope d := fun N hN => by
    refine le_trans (div_le_div_of_nonneg_left hd.le (by positivity) ?_)
      (envelope_ge_floor hd (by linarith))
    have : ⌊1 / d⌋₊ ≤ N := Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by
      push_cast; exact hN))
    have : ((⌊1 / d⌋₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    linarith
  rcases le_or_gt d (1 / 5) with h | h
  · have := key 6 (by rw [div_lt_iff₀ hd]; push_cast; linarith)
    norm_num at this; linarith
  · have := key 4 (by rw [div_lt_iff₀ hd]; push_cast; linarith)
    norm_num at this; linarith

theorem envelope_mid' {d : ℝ} (h1 : 1 / 4 ≤ d) (h2 : d ≤ 1 / 3) :
    3 * d / 2 - 1 / 4 ≤ 4 * envelope d ∧ 1 / 6 ≤ 4 * envelope d := by
  have a := envelope_mono h1
  have s4 := Num.S_one_four
  refine ⟨?_, by linarith⟩
  rcases le_total d (3 / 10) with h | h
  · linarith
  · have := envelope_mono h
    have := Num.envelope_lip (by linarith) h2
    linarith [Num.S_three_ten, Num.S_one_three]

/-! ## The half target -/

section Half
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

theorem index_nsmul_mem' {G : Type*} [AddCommGroup G] [Finite G] (J : AddSubgroup G) (x : G) :
    J.index • x ∈ J := by
  have h : J.index • (QuotientAddGroup.mk' J x) = 0 := by
    rw [AddSubgroup.index_eq_card J]; exact card_nsmul_eq_zero'
  rw [← map_nsmul] at h
  exact (QuotientAddGroup.eq_zero_iff _).mp h

theorem mem_of_inMul_index {G : Type*} [AddCommGroup G] [Finite G] {J : AddSubgroup G} {ν : G}
    {n : ℕ} (hn : J.index ∣ n) (h : InMul n ν) : ν ∈ J := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨g, rfl⟩ := h
  rw [mul_nsmul]
  exact J.nsmul_mem (index_nsmul_mem' J g) k

theorem inMul_dvd {G : Type*} [AddCommGroup G] {ν : G} {a b : ℕ} (hab : a ∣ b) (h : InMul b ν) :
    InMul a ν := by
  obtain ⟨k, rfl⟩ := hab
  obtain ⟨g, hg⟩ := h
  exact ⟨k • g, by rw [← mul_nsmul, mul_comm]; exact hg⟩

theorem inMul_mul_coprime {G : Type*} [AddCommGroup G] {ν : G} {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : InMul a ν) (hb : InMul b ν) : InMul (a * b) ν := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr hab
  refine ⟨u • y + w • x, ?_⟩
  have hx' : (a : ℤ) • x = ν := by rw [natCast_zsmul]; exact hx
  have hy' : (b : ℤ) • y = ν := by rw [natCast_zsmul]; exact hy
  have e : ((a * b : ℕ) : ℤ) • (u • y + w • x) = ν := by
    calc ((a * b : ℕ) : ℤ) • (u • y + w • x)
        = (u * a) • ((b : ℤ) • y) + (w * b) • ((a : ℤ) • x) := by
          rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          push_cast
          congr 2 <;> ring
      _ = ν := by rw [hx', hy', ← add_smul, huw, one_smul]
  rw [natCast_zsmul] at e
  exact e

theorem inMul_lcm {G : Type*} [AddCommGroup G] {ν : G} {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : InMul a ν) (hb : InMul b ν) : InMul (Nat.lcm a b) ν := by
  rw [← Nat.factorizationLCMLeft_mul_factorizationLCMRight ha0 hb0]
  exact inMul_mul_coprime (Nat.coprime_factorizationLCMLeft_factorizationLCMRight a b)
    (inMul_dvd (Nat.factorizationLCMLeft_dvd_left a b) ha)
    (inMul_dvd (Nat.factorizationLCMRight_dvd_right a b) hb)

/-- `lcm(1,…,n)`. -/
def lcmUpTo (n : ℕ) : ℕ := (List.range n).foldr (fun i a => Nat.lcm (i + 1) a) 1

theorem lcmUpTo_spec (n : ℕ) : lcmUpTo n ≠ 0 ∧ (∀ i, 0 < i → i ≤ n → i ∣ lcmUpTo n) ∧
    ∀ {G : Type} [AddCommGroup G] (ν : G), (∀ i, 0 < i → i ≤ n → InMul i ν) →
      InMul (lcmUpTo n) ν := by
  have key : ∀ l : List ℕ, (l.foldr (fun i a => Nat.lcm (i + 1) a) 1) ≠ 0 ∧
      (∀ i ∈ l, i + 1 ∣ l.foldr (fun i a => Nat.lcm (i + 1) a) 1) ∧
      ∀ {G : Type} [AddCommGroup G] (ν : G), (∀ i ∈ l, InMul (i + 1) ν) →
        InMul (l.foldr (fun i a => Nat.lcm (i + 1) a) 1) ν := by
    intro l
    induction l with
    | nil => exact ⟨one_ne_zero, by simp, fun ν _ => ⟨ν, one_nsmul ν⟩⟩
    | cons a l ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨Nat.lcm_ne_zero (by omega) h1, ?_, fun ν h => ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact Nat.dvd_lcm_left _ _
        · exact (h2 i hi).trans (Nat.dvd_lcm_right _ _)
      · exact inMul_lcm (by omega) h1 (h a (by simp)) (h3 ν fun i hi => h i (by simp [hi]))
  obtain ⟨h1, h2, h3⟩ := key (List.range n)
  refine ⟨h1, fun i h0 hi => ?_, fun ν h => h3 ν fun i hi => h _ (by omega) ?_⟩
  · have := h2 (i - 1) (List.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel h0] at this
  · have := List.mem_range.mp hi; omega

/-- The root `ξ` of the target: `2ξ = ν`, `ξ ∈ 6G`, the index of every subgroup avoiding `π ξ`
is at least half as large as allowed for `ν`, and prime staircases stay paid. -/
theorem half_target (π : G →+ H) (hπ : Function.Surjective π) {ν : G} {d B : ℝ}
    (hd : 0 < d) (hB0 : 0 < B) (hP : Pays ν d B) (hB : B < d / 4) :
    ∃ ξ : G, 2 • ξ = ν ∧ InMul 6 ξ ∧
      (∀ J : AddSubgroup H, π ξ ∉ J → d ≤ 2 * (J.index : ℝ) * B ∧ 4 ≤ J.index) ∧
      (∀ p : ℕ, p.Prime → p ∣ Fintype.card H → ¬ InMul p (π ξ) → 5 ≤ p ∧ stair p d ≤ B) := by
  set K := ⌈d / B⌉₊ with hK
  have hKd : d ≤ K * B := (div_le_iff₀ hB0).mp (Nat.le_ceil _)
  have hK5 : 5 ≤ K := by
    have : (4 : ℝ) < d / B := by rw [lt_div_iff₀ hB0]; linarith
    have := Nat.lt_ceil.mpr (by exact_mod_cast this : ((4 : ℕ) : ℝ) < d / B)
    omega
  have hall : ∀ i, 0 < i → i ≤ K - 1 → InMul i ν := by
    intro i h0 hi
    refine inMul_of_budget hd h0 hP.index ?_
    have h1 : (i : ℝ) < d / B := Nat.lt_ceil.mp (by omega)
    rw [lt_div_iff₀ (by exact_mod_cast h0)]
    rw [lt_div_iff₀ hB0] at h1; linarith
  obtain ⟨-, hdiv, hmul⟩ := lcmUpTo_spec (K - 1)
  have h12 : 12 ∣ lcmUpTo (K - 1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 4)
      (hdiv 3 (by norm_num) (by omega)) (hdiv 4 (by norm_num) (by omega))
  obtain ⟨g, hg⟩ := hmul ν hall
  obtain ⟨c, hc⟩ := h12
  have hξ2 : 2 • ((6 * c) • g) = ν := by
    rw [← mul_nsmul, ← hg, hc]; congr 1; ring
  have h6 : InMul 6 ((6 * c) • g) := ⟨c • g, by rw [← mul_nsmul, mul_comm]⟩
  refine ⟨(6 * c) • g, hξ2, h6, fun J hJ => ?_, fun p hp hpH hpξ => ?_⟩
  · have hpos : 0 < J.index := Nat.pos_of_ne_zero J.index_ne_zero_of_finite
    have hno : ∀ n, J.index ∣ n → ¬ InMul n (π ((6 * c) • g)) := fun n hn h =>
      hJ (mem_of_inMul_index hn h)
    have hKi : K ≤ 2 * J.index := by
      by_contra hlt
      have h1 : 2 * J.index ∣ lcmUpTo (K - 1) := hdiv _ (by omega) (by omega)
      rw [hc, show 12 * c = 2 * (6 * c) by ring] at h1
      exact hno _ (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1) ⟨π g, (map_nsmul π _ _).symm⟩
    refine ⟨hKd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKi) hB0.le), ?_⟩
    by_contra hlt
    have : J.index ∣ 6 := by
      have : J.index ≤ 3 := by omega
      interval_cases h : J.index <;> norm_num
    exact hno 6 this (CoreJiaR7.inMul_map π h6)
  · have h2 : p ≠ 2 := fun h => hpξ (inMul_dvd (by rw [h]; norm_num) (CoreJiaR7.inMul_map π h6))
    have h3 : p ≠ 3 := fun h => hpξ (inMul_dvd (by rw [h]; norm_num) (CoreJiaR7.inMul_map π h6))
    have h5 : 5 ≤ p := by
      by_contra hlt
      have := hp.two_le
      have : p ≤ 4 := by omega
      interval_cases p <;> first | omega | exact absurd hp (by norm_num)
    refine ⟨h5, hP.prime p hp ?_ fun hν => hpξ ?_⟩
    · rw [CoreJiaR7Counted.card_eq_ker_mul π hπ]; exact hpH.mul_left _
    · obtain ⟨x, hx⟩ := CoreJiaR7.inMul_map π hν
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
      have e : 2 • π ((6 * c) • g) = π ν := by rw [← map_nsmul, hξ2]
      set θ := π ((6 * c) • g)
      refine ⟨(k + 1) • x - θ, ?_⟩
      have e1 : p • ((k + 1) • x) = (p + 1) • θ := by
        rw [← mul_nsmul, mul_comm, mul_nsmul, hx, ← e, ← mul_nsmul]
        congr 1; omega
      rw [smul_sub, e1, succ_nsmul]; abel
end Half

end Erdos361.Paper
end
