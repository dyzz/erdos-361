module
public import Erdos361.Paper.Center
public import Erdos361.Paper.PhaseAverage

@[expose] public section


/-!
# The phase estimate of §8

`row_phase`: if `V_j > 0` and `j + k = m - 1`, then `∑_{i=1}^k L_i ≤ k G` with
`G = max (1 - r/4) ((7 - r)/12)`, the field `phase` of `UpperRows`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource safe relSup)
open CoreJiaR7Counted

namespace Erdos361.Paper

/-! ## A source with a hole between `1 - d` and `2 d` -/

section Hole
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The numerical comparison behind `source_hole_le`. -/
private theorem hole_numeric {u κ : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 2)
    (hκ : κ = 1 ∨ κ = 2 ∨ κ = 3 ∨ 4 ≤ κ) :
    1 - u / 2 + (2 * κ * (u - 1) - u) / (κ * (κ + 1)) ≤ max ((3 - u) / 4) ((6 - u) / 12) := by
  have hκ1 : 1 ≤ κ := by rcases hκ with h | h | h | h <;> linarith
  have hpos : 0 < κ * (κ + 1) := by positivity
  have hA : 0 ≤ (κ - 3) * (κ - 4) := by
    rcases hκ with h | h | h | h
    · subst h; norm_num
    · subst h; norm_num
    · subst h; norm_num
    · exact mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ (κ - 2) * (κ - 3) := by
    rcases hκ with h | h | h | h
    · subst h; norm_num
    · subst h; norm_num
    · subst h; norm_num
    · exact mul_nonneg (by linarith) (by linarith)
  rcases le_total u (3 / 2) with hu | hu
  · refine le_max_of_le_left ?_
    rw [← sub_nonneg]
    have : (3 - u) / 4 - (1 - u / 2 + (2 * κ * (u - 1) - u) / (κ * (κ + 1))) =
        ((3 - 2 * u) * 1 + (u - 1) * (((κ - 3) * (κ - 4)) / 4)) / (κ * (κ + 1)) := by
      field_simp; ring
    rw [this]
    refine div_nonneg (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) hpos.le
  · refine le_max_of_le_right ?_
    rw [← sub_nonneg]
    have : (6 - u) / 12 - (1 - u / 2 + (2 * κ * (u - 1) - u) / (κ * (κ + 1))) =
        ((4 - 2 * u) * ((κ - 3) * (κ - 4) / 8) +
          (2 * u - 3) * ((κ - 2) * (κ - 3) / 3)) / (κ * (κ + 1)) := by
      field_simp; ring
    rw [this]
    refine div_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))) hpos.le

private theorem nat_cases {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) = 1 ∨ (n : ℝ) = 2 ∨ (n : ℝ) = 3 ∨ 4 ≤ (n : ℝ) := by
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with h | h | h | h
  · left; rw [h]; norm_num
  · right; left; rw [h]; norm_num
  · right; right; left; rw [h]; norm_num
  · right; right; right; exact_mod_cast h

/-- A source missing the point `(q, τ)`, `q ≥ 1 - d`, has prefix mass at most `G d`. -/
theorem source_hole_le {C : Q → Set ℝ} (hC : RelSource C)
    (hcop : Nat.Coprime (Fintype.card Q) 6) {τ : Q} {q d : ℝ} (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2)
    (hq : 1 - d ≤ q) (hno : q ∉ C τ) :
    prefixMass C d ≤ d * max (1 - 1 / d / 4) ((7 - 1 / d) / 12) := by
  have hd : 0 < d := by linarith
  have hr2 : 2 ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
  have hr3 : 1 / d ≤ 3 := by rw [div_le_iff₀ hd]; linarith
  rcases le_total (2 * d) q with h2 | h2
  · -- the hole lies after `2 d`
    have hG : d / 3 ≤ d * max (1 - 1 / d / 4) ((7 - 1 / d) / 12) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left (le_max_of_le_right (by linarith)) hd.le
    refine le_trans ?_ hG
    rcases divisor_bound hC hcop hd (by linarith : 0 ≤ q) hno with h | ⟨n, hn, h⟩
    · linarith
    · refine h.trans ?_
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : (0 : ℝ) < n * (n + 1) := by positivity
      rw [div_le_div_iff₀ hpos (by norm_num)]
      have hB : 0 ≤ ((n : ℝ) - 2) * (n - 3) := by
        rcases nat_cases hn with h | h | h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
        · rw [h]; norm_num
        · exact mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg hd.le hB]
  · -- reflect on `[q - d, d]`
    have hm : ∀ g, MeasurableSet (C g) := fun g => (hC.closed g).measurableSet
    have hw := Shortcut.W8UP.reflect_window (X := C) (Y := C) hm hm (a := q - d) (c := d) (τ := q)
      (by linarith) (by ring) τ (fun g s t hs ht _ _ hst => hno (by
        have := hC.additive _ _ _ _ hs ht
        rwa [hst, add_sub_cancel] at this))
    have hs := prefixMass_split C (q - d) d
    have hmain : prefixMass C d ≤ d - q / 2 + prefixMass C (q - d) := by linarith
    set u : ℝ := q / d with hu
    have hqu : q = u * d := by rw [hu]; field_simp
    have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hd]; linarith
    have hu2 : u ≤ 2 := by rw [hu, div_le_iff₀ hd]; linarith
    have hru : 1 / d ≤ u + 1 := by rw [hu, div_add_one hd.ne', div_le_div_iff_of_pos_right hd]; linarith
    have hGu : max ((3 - u) / 4) ((6 - u) / 12) ≤ max (1 - 1 / d / 4) ((7 - 1 / d) / 12) :=
      max_le_max (by linarith) (by linarith)
    have hfin : prefixMass C (q - d) ≤ d * (max ((3 - u) / 4) ((6 - u) / 12) - (1 - u / 2)) := by
      rcases eq_or_lt_of_le (show 0 ≤ q - d by linarith) with h0 | h0
      · have h1 : prefixMass C (q - d) ≤ 0 := by
          rw [← h0]; exact prefixMass_le_self _ le_rfl
        refine h1.trans (mul_nonneg hd.le ?_)
        have : u = 1 := by rw [hu]; rw [div_eq_one_iff_eq hd.ne']; linarith
        rw [this]
        have := le_max_left ((3 - (1 : ℝ)) / 4) ((6 - 1) / 12)
        linarith
      · rcases divisor_bound hC hcop h0 (by linarith : 0 ≤ q) hno with h | ⟨n, hn, h⟩
        · refine h.trans ?_
          rw [hqu, show (u * d - d) / 5 = d * ((u - 1) / 5) by ring]
          refine mul_le_mul_of_nonneg_left ?_ hd.le
          rcases le_total u (3 / 2) with h3 | h3
          · have := le_max_left ((3 - u) / 4) ((6 - u) / 12); linarith
          · have := le_max_right ((3 - u) / 4) ((6 - u) / 12); linarith
        · refine h.trans ?_
          rw [hqu, show (2 * (n : ℝ) * (u * d - d) - u * d) / (n * (n + 1)) =
            d * ((2 * n * (u - 1) - u) / (n * (n + 1))) by ring]
          refine mul_le_mul_of_nonneg_left ?_ hd.le
          linarith [hole_numeric hu1 hu2 (nat_cases hn)]
    calc prefixMass C d ≤ d - q / 2 + d * (max ((3 - u) / 4) ((6 - u) / 12) - (1 - u / 2)) := by
          linarith
      _ = d * max ((3 - u) / 4) ((6 - u) / 12) := by rw [hqu]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGu hd.le

end Hole

/-! ## The phase source -/

section Source
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {ν : G} {d : ℝ}

theorem isClosed_fract_le {a : ℝ} (ha0 : 0 ≤ a) (_ha : a < 1) (c : ℝ) :
    IsClosed {t : ℝ | Int.fract (c * t) ≤ a} := by
  have h0 : IsClosed {x : ℝ | Int.fract x ≤ a} := by
    have he : {x : ℝ | Int.fract x ≤ a}ᶜ = ⋃ n : ℤ, Ioo ((n : ℝ) + a) (n + 1) := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion, mem_Ioo]
      constructor
      · intro h
        refine ⟨⌊x⌋, ?_, Int.lt_floor_add_one x⟩
        have := Int.floor_add_fract x
        linarith
      · rintro ⟨n, h1, h2⟩
        have hn : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, h2⟩
        have := Int.floor_add_fract x
        rw [hn] at this
        linarith
    rw [← isOpen_compl_iff, he]
    exact isOpen_iUnion fun n => isOpen_Ioo
  exact h0.preimage (continuous_const.mul continuous_id)

/-- The phase source: `X_s` at phase at most `s a / k` for `s ≤ k`, and all of `X_{k+1}`. -/
def phaseSource (π : G →+ H) (M : G → Set ℝ) (k : ℕ) (c a : ℝ) (h : H) : Set ℝ :=
  layer π M (k + 1) h ∪
    ⋃ s ∈ Finset.range (k + 1), layer π M s h ∩ {t | Int.fract (c * t) ≤ s * a / k}

omit [Fintype H] in
theorem mem_phaseSource {k : ℕ} {c a : ℝ} {h : H} {t : ℝ} :
    t ∈ phaseSource π M k c a h ↔ t ∈ layer π M (k + 1) h ∨
      ∃ s : ℕ, s ≤ k ∧ t ∈ layer π M s h ∧ Int.fract (c * t) ≤ s * a / k := by
  simp [phaseSource, and_left_comm]

theorem phaseSource_rel (hM : RelSource M) (hp : (Nat.card π.ker).Prime) {k : ℕ} (hk : 0 < k)
    (hkp : k + 1 ≤ Nat.card π.ker - 1) {c a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    RelSource (phaseSource π M k c a) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hadd := fun {i j : ℕ} {h h' : H} {t u : ℝ} (ht : t ∈ layer π M i h) (hu : u ∈ layer π M j h') =>
    layer_add π hp hM.additive ht hu
  have hsa : ∀ s : ℕ, s ≤ k → (s : ℝ) * a / k ≤ a := fun s hs => by
    rw [div_le_iff₀ hk', mul_comm a]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ha0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h t ht
    rcases mem_phaseSource.mp ht with h1 | ⟨s, -, h1, -⟩ <;> exact layer_nonneg π hM.nonneg h1
  · intro h
    refine (C_closed hM _ h).union (isClosed_biUnion_finset fun s hs => (C_closed hM _ h).inter ?_)
    exact isClosed_fract_le (by positivity) ((hsa s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).trans_lt ha1) c
  · exact mem_phaseSource.mpr (Or.inr ⟨0, Nat.zero_le _, C0_origin hM, by simp⟩)
  · intro g h s t hs ht
    rcases mem_phaseSource.mp hs with h1 | ⟨i, hi, h1, h1'⟩
    · refine mem_phaseSource.mpr (Or.inl ?_)
      have ht0 : t ∈ layer π M 0 h := by
        rcases mem_phaseSource.mp ht with h2 | ⟨j, -, h2, -⟩ <;>
          exact layer_anti π M (Nat.zero_le _) h h2
      have := hadd h1 ht0
      rwa [add_zero, min_eq_left hkp] at this
    · rcases mem_phaseSource.mp ht with h2 | ⟨j, hj, h2, h2'⟩
      · refine mem_phaseSource.mpr (Or.inl ?_)
        have := hadd (layer_anti π M (Nat.zero_le i) g h1) h2
        rwa [zero_add, min_eq_left hkp] at this
      · have h3 := hadd h1 h2
        rcases le_or_gt (i + j) k with hij | hij
        · refine mem_phaseSource.mpr (Or.inr ⟨i + j, hij, ?_, ?_⟩)
          · rwa [min_eq_left (by omega)] at h3
          · have hs : Int.fract (c * s) + Int.fract (c * t) ≤ ((i + j : ℕ) : ℝ) * a / k := by
              push_cast
              rw [add_mul, add_div]
              exact add_le_add h1' h2'
            rw [mul_add]
            exact (Int.fract_add_le _ _).trans hs
        · exact mem_phaseSource.mpr (Or.inl (layer_anti π M (by omega) _ h3))

/-- The residual target is missed. -/
theorem phaseSource_hole (hM : RelSource M) (hp : (Nat.card π.ker).Prime) {j k : ℕ} (hk : 0 < k)
    (hjk : j + k + 1 = Nat.card π.ker - 1) {N : ℕ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b < 1) {h : H} {y : ℝ} (hy : y ∈ layer π (safe M ν) j h) (hy1 : y < 1) :
    1 - y ∉ phaseSource π M k ((N + b) / (1 - y)) a (π ν - h) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  intro hc
  rcases mem_phaseSource.mp hc with h1 | ⟨s, hs, -, h1⟩
  · have := Shortcut.W8UP.safe_top hp hM (by omega) hy h1
    refine this ?_
    rw [show (1 : ℝ) - (y + (1 - y)) = 0 by ring, show π ν - (h + (π ν - h)) = 0 by abel]
    exact C0_origin hM
  · rw [div_mul_cancel₀ _ (by linarith : (1 : ℝ) - y ≠ 0), Int.fract_natCast_add,
      Int.fract_eq_self.mpr ⟨by linarith, hb1⟩, le_div_iff₀ hk'] at h1
    have : (s : ℝ) * a ≤ k * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ha0
    nlinarith

/-- The strips `X_i ∩ {phase ∈ ((i-1)a/k, i a/k)}` are disjoint parts of the phase source. -/
theorem strips_le (hM : RelSource M) (k : ℕ) (hk : 0 < k) {c a : ℝ} (ha0 : 0 ≤ a) :
    ∑ i ∈ Finset.range k, prefixMass (fun h => layer π M (i + 1) h ∩
        PhaseMeasure.scaledWindow c (i * a / k) ((i + 1) * a / k)) d ≤
      prefixMass (phaseSource π M k c a) d := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold prefixMass
  rw [← Finset.sum_div, Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => ?_) (Nat.cast_nonneg _)
  unfold intervalMass
  set S : ℕ → Set ℝ := fun i => (layer π M (i + 1) h ∩
    PhaseMeasure.scaledWindow c (i * a / k) ((i + 1) * a / k)) ∩ Icc 0 d with hS
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    (((C_closed hM _ h).measurableSet).inter (PhaseMeasure.scaledWindow_measurable _ _ _)).inter
      measurableSet_Icc
  have hmono : ∀ i j : ℕ, i < j → Disjoint (S i) (S j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun t hi hj => ?_
    have h1 : Int.fract (c * t) < (i + 1) * a / k := hi.1.2.2
    have h2 : (j : ℝ) * a / k < Int.fract (c * t) := hj.1.2.1
    have h3 : ((i : ℝ) + 1) * a / k ≤ j * a / k := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha0) hk'.le
      exact_mod_cast hij
    linarith
  have hdis : (↑(Finset.range k) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hmono i j h
    · exact (hmono j i h).symm
  have hfin : ∀ i ∈ Finset.range k, volume (S i) ≠ ⊤ := fun i _ =>
    measure_ne_top_of_subset (s := Icc 0 d) inter_subset_right (by simp)
  change ∑ i ∈ Finset.range k, (volume (S i)).toReal ≤ _
  rw [← ENNReal.toReal_sum hfin, ← measure_biUnion_finset hdis fun i _ => hSm i]
  refine ENNReal.toReal_mono (measure_ne_top_of_subset (s := Icc 0 d) inter_subset_right (by simp))
    (measure_mono ?_)
  refine iUnion₂_subset fun i hi t ht => ⟨mem_phaseSource.mpr (Or.inr ⟨i + 1, ?_, ht.1.1, ?_⟩), ht.2⟩
  · have := Finset.mem_range.mp hi; omega
  · push_cast; exact ht.1.2.2.le

theorem strip_limit (hM : RelSource M) (k : ℕ) (hk : 0 < k) {a b q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 < q) {i : ℕ} (hi : i < k) :
    Tendsto (fun N : ℕ => prefixMass (fun h => layer π M (i + 1) h ∩
        PhaseMeasure.scaledWindow ((N + b) / q) (i * a / k) ((i + 1) * a / k)) d) atTop
      (𝓝 (a / k * L π M d (i + 1))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hfreq : Tendsto (fun N : ℕ => ((N : ℝ) + b) / q) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const hq
  have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  have h0 : 0 ≤ (i : ℝ) * a / k := by positivity
  have h1 : (i : ℝ) * a / k ≤ (i + 1) * a / k :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ha0) hk'.le
  have h2 : ((i : ℝ) + 1) * a / k ≤ 1 := by
    rw [div_le_one hk']; nlinarith
  have ht (h : H) := PhaseMeasure.tendsto_borel_closed_prefix h0 h1 h2 _ hfreq (layer π M (i + 1) h)
    (C_closed hM _ h).measurableSet d
  have hsum := (tendsto_finsetSum Finset.univ fun h _ => ht h).div_const (Fintype.card H : ℝ)
  have hwidth : ((i : ℝ) + 1) * a / k - i * a / k = a / k := by ring
  have hval : (∑ h, (((i : ℝ) + 1) * a / k - i * a / k) *
      volume.real (layer π M (i + 1) h ∩ Icc 0 d)) / (Fintype.card H : ℝ) =
      a / k * L π M d (i + 1) := by
    rw [hwidth, ← Finset.mul_sum, mul_div_assoc]; rfl
  rw [hval] at hsum
  refine hsum.congr fun N => ?_
  unfold prefixMass intervalMass
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [measureReal_def, inter_right_comm]

/-- **The phase estimate of §8** (field `phase` of `UpperRows`). -/
theorem row_phase (hp : (Nat.card π.ker).Prime) (hM : RelSource M)
    (hcop : Nat.Coprime (Fintype.card H) 6) (hd1 : 1 / 3 ≤ d) (hd2 : d ≤ 1 / 2) :
    ∀ j k : ℕ, 0 < V π M ν d j / d → 0 < k → j + k + 1 = Nat.card π.ker - 1 →
      ∑ i ∈ Finset.Icc 1 k, L π M d i / d ≤ k * max (1 - 1 / d / 4) ((7 - 1 / d) / 12) := by
  intro j k hV hk hjk
  have hd : 0 < d := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h, y, hy, hyd⟩ := exists_point_of_pos ((div_pos_iff_of_pos_right hd).mp hV)
  have hy1 : y < 1 := by linarith [hyd.2]
  set Γ : ℝ := max (1 - 1 / d / 4) ((7 - 1 / d) / 12) with hΓ
  set S : ℝ := ∑ i ∈ Finset.range k, L π M d (i + 1) with hS
  have hfix : ∀ a : ℝ, 0 ≤ a → a < 1 → a / k * S ≤ d * Γ := by
    intro a ha0 ha1
    have hlim := tendsto_finsetSum (Finset.range k) fun i hi =>
      strip_limit (d := d) (b := (a + 1) / 2) (q := 1 - y) (π := π) hM k hk ha0 ha1.le (by linarith)
        (Finset.mem_range.mp hi)
    rw [← Finset.mul_sum] at hlim
    refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
    refine (strips_le (d := d) hM k hk ha0).trans ?_
    exact source_hole_le (phaseSource_rel hM hp hk (by omega) ha0 ha1) hcop hd1 hd2
      (by linarith [hyd.2])
      (phaseSource_hole hM hp hk hjk ha0 (by linarith) (by linarith) hy hy1)
  have hone : 1 / (k : ℝ) * S ≤ d * Γ := by
    have hc : Continuous fun a : ℝ => a / k * S := by fun_prop
    refine le_of_tendsto (hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)) ?_
    have hpos : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Ioi 0))
    filter_upwards [hpos, self_mem_nhdsWithin] with a ha ha1
    exact hfix a (le_of_lt ha) ha1
  have hre : ∑ i ∈ Finset.Icc 1 k, L π M d i / d = S / d := by
    rw [hS, Finset.sum_div, Finset.range_eq_Ico,
      Finset.sum_Ico_add' (fun i => L π M d i / d) 0 k 1]
    rfl
  rw [hre, div_le_iff₀ hd]
  rw [one_div, inv_mul_le_iff₀ hk'] at hone
  linarith

end Source

end Erdos361.Paper
end
