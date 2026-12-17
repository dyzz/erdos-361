module
public import W0Lean.CompactKneser
public import W0Lean.PeriodKneser

@[expose] public section


/-!
# Shortcut.G33G36.Window.Kneser — compact Kneser with a gap on an arbitrary label (round 4 §2)

For compact families `C D : Q → Set (AddCircle T)` (circle times a finite label group): if some fibre of the
sumset is nonempty but not the whole circle, then `mass C + mass D ≤ mass (sumset C D)`.  Equivalently: either
the masses are superadditive, or every nonempty fibre of the sumset is a full circle (the stabiliser is open).
Proof: prime grids and the finite Kneser theorem, exactly as `Erdos361.W0CompactKneser.compact_missing_axis`,
with the missing axis point replaced by a gap on any label carrying a sum.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Pointwise Topology

namespace Shortcut.G33G36.Win

open Erdos361.W0CompactKneser Erdos361.W0CircleGrid

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

/-- Finite Kneser on `ZMod p × Q`: a present and a missing point on the same label fibre force the stabiliser
to inject into `Q`. -/
theorem label_axis_bound {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p × Q)) {i ξ : ZMod p} {g : Q}
    (hin : (i, g) ∈ A + B) (hmiss : (ξ, g) ∉ A + B) :
    A.card + B.card ≤ (A + B).card + Fintype.card Q := by
  classical
  let S := A + B
  have hne : S.Nonempty := ⟨_, hin⟩
  let H : AddSubgroup (ZMod p × Q) := AddAction.stabilizer _ (S : Set (ZMod p × Q))
  have hco : (S.addStab : Set (ZMod p × Q)) = H := Finset.coe_addStab hne
  have hker {z : ZMod p × Q} (hz : z ∈ H) (hz0 : z.2 = 0) : z.1 = 0 := by
    by_contra hzn
    let n : ℕ := ((ξ - i) / z.1).val
    have hn : n • z ∈ H := H.nsmul_mem hz n
    have hnS : n • z ∈ S.addStab := by change n • z ∈ (S.addStab : Set _); rw [hco]; exact hn
    have hh := Finset.add_mem_add hnS hin
    rw [Finset.addStab_add] at hh
    have heq : n • z + (i, g) = (ξ, g) := by
      apply Prod.ext
      · change n • z.1 + i = ξ
        dsimp [n]
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hzn]
        ring
      · change n • z.2 + g = g
        rw [hz0, nsmul_zero, zero_add]
    rw [heq] at hh
    exact hmiss hh
  have hcard : S.addStab.card ≤ Fintype.card Q := by
    apply Finset.card_le_card_of_injOn (t := Finset.univ) Prod.snd (fun _ _ => Finset.mem_univ _)
    intro x hx y hy hxy
    have hxH : x ∈ H := by change x ∈ (H : Set _); rw [← hco]; exact hx
    have hyH : y ∈ H := by change y ∈ (H : Set _); rw [← hco]; exact hy
    have hdiff : (x - y).2 = 0 := by change x.2 - y.2 = 0; exact sub_eq_zero.mpr hxy
    have hfst := hker (H.sub_mem hxH hyH) hdiff
    apply Prod.ext
    · exact sub_eq_zero.mp hfst
    · exact hxy
  have hHne : S.addStab.Nonempty := hne.addStab
  have ha := Finset.card_le_card_add_right (s := A) hHne
  have hb := Finset.card_le_card_add_right (s := B) hHne
  have hk := Finset.add_kneser A B
  change A.card + B.card ≤ S.card + Fintype.card Q
  exact (add_le_add ha hb).trans (hk.trans (Nat.add_le_add_left hcard S.card))

theorem grid_sum_mem {p : ℕ} [NeZero p] (C D : Q → Set UnitAddCircle) {g : Q}
    (hne : (sumset C D g).Nonempty) : ∃ i : ZMod p, (i, g) ∈ grid p C + grid p D := by
  classical
  obtain ⟨w, hw⟩ := hne
  obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hw
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hh
  obtain ⟨i, hi⟩ := exists_cell (p := p) x
  obtain ⟨j, hj⟩ := exists_cell (p := p) y
  refine ⟨i + j, Finset.mem_add.mpr ⟨(i, h), ?_, (j, g - h), ?_, ?_⟩⟩
  · simp only [grid, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x, hi, hx⟩
  · simp only [grid, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨y, hj, hy⟩
  · simp

theorem grid_missing_at {p : ℕ} [NeZero p] (C D : Q → Set UnitAddCircle) (g : Q)
    (ξ : UnitAddCircle) {δ : ℝ} (hgap : ∀ w ∈ sumset C D g, δ ≤ dist ξ w)
    (hp : 3 * radius p < δ) : ∃ i : ZMod p, (i, g) ∉ grid p C + grid p D := by
  obtain ⟨i, hi⟩ := exists_cell (p := p) ξ
  refine ⟨i, ?_⟩
  intro hm
  have hh : ξ ∈ enlarged (grid p C + grid p D) g :=
    Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hm, hi⟩⟩
  obtain ⟨w, hw, hd⟩ := enlarged_sum_nearby C D hh
  have h := hgap w hw
  linarith

theorem finite_grid_bound_at {p : ℕ} [Fact p.Prime] (C D : Q → Set UnitAddCircle) (g : Q)
    (hne : (sumset C D g).Nonempty) (ξ : UnitAddCircle) {δ : ℝ}
    (hgap : ∀ w ∈ sumset C D g, δ ≤ dist ξ w) (hp : 3 * radius p < δ) :
    mass C + mass D ≤ mass (fun q => cthickening (3 * radius p) (sumset C D q)) +
      (Fintype.card Q : ℝ) / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ξi, hξi⟩ := grid_missing_at C D g ξ hgap hp
  obtain ⟨i, hi⟩ := grid_sum_mem (p := p) C D hne
  have hk := label_axis_bound (grid p C) (grid p D) hi hξi
  have hkr : ((grid p C).card : ℝ) + (grid p D).card ≤ (grid p C + grid p D).card + Fintype.card Q := by
    exact_mod_cast hk
  have hm := mass_mono (enlarged_sum_subset (p := p) C D)
  rw [enlarged_mass] at hm
  calc mass C + mass D ≤ ((grid p C).card : ℝ) / p + ((grid p D).card : ℝ) / p :=
      add_le_add (mass_le_grid C) (mass_le_grid D)
    _ ≤ ((grid p C + grid p D).card : ℝ) / p + (Fintype.card Q : ℝ) / p := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hkr hp0.le
    _ ≤ _ := by linarith

theorem neighborhood_bound_at (C D : Q → Set UnitAddCircle) (g : Q) (hne : (sumset C D g).Nonempty)
    (ξ : UnitAddCircle) {δ r : ℝ} (hgap : ∀ w ∈ sumset C D g, δ ≤ dist ξ w) (hr : 0 < r) (hrδ : r < δ) :
    mass C + mass D ≤ mass (fun q => cthickening r (sumset C D q)) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let M : ℝ := 3 / (2 * r) + (Fintype.card Q : ℝ) / ε
  obtain ⟨p, hple, hprime⟩ := Nat.exists_infinite_primes (⌈M⌉₊ + 1)
  letI : Fact p.Prime := ⟨hprime⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hple' : (⌈M⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast hple
  have hMp : M < (p : ℝ) := by have hh := Nat.le_ceil M; linarith
  have hc0 : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _
  have hm0 : 0 < 3 / (2 * r) := by positivity
  have hm1 : 0 ≤ (Fintype.card Q : ℝ) / ε := div_nonneg hc0 hε.le
  have hmesh0 : 3 / (2 * r) < (p : ℝ) := by dsimp [M] at hMp; linarith
  have herr0 : (Fintype.card Q : ℝ) / ε < (p : ℝ) := by dsimp [M] at hMp; linarith
  have hmesh1 : 3 < (p : ℝ) * (2 * r) := (div_lt_iff₀ (by positivity)).mp hmesh0
  have hmesh : 3 * radius p < r := by
    have he : 3 * radius p = 3 / (2 * (p : ℝ)) := by unfold radius; ring
    rw [he]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have herr1 : (Fintype.card Q : ℝ) < (p : ℝ) * ε := (div_lt_iff₀ hε).mp herr0
  have herr : (Fintype.card Q : ℝ) / (p : ℝ) < ε := (div_lt_iff₀ hp0).mpr (by nlinarith)
  have hb := finite_grid_bound_at (p := p) C D g hne ξ hgap (hmesh.trans hrδ)
  have hm := mass_mono (fun q => cthickening_mono hmesh.le (sumset C D q))
  linarith

/-- **Compact Kneser with a label gap** on `UnitAddCircle × Q`. -/
theorem compact_label_gap (C D : Q → Set UnitAddCircle)
    (hCc : ∀ q, IsCompact (C q)) (hDc : ∀ q, IsCompact (D q)) (g : Q)
    (hne : (sumset C D g).Nonempty) (hfull : sumset C D g ≠ univ) :
    mass C + mass D ≤ mass (sumset C D) := by
  have hSc : ∀ q, IsCompact (sumset C D q) := fun q =>
    isCompact_iUnion (fun h => (hCc h).add (hDc (q - h)))
  obtain ⟨ξ, hmiss⟩ := (Set.ne_univ_iff_exists_notMem _).mp hfull
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hSc g).isClosed.isOpen_compl.mem_nhds hmiss)
  have hgap : ∀ w ∈ sumset C D g, δ ≤ dist ξ w := by
    intro w hw
    apply le_of_not_gt
    intro hd
    have hm : w ∈ ball ξ δ := by simpa [Metric.mem_ball, dist_comm] using hd
    exact (hball hm) hw
  have hl : Tendsto (fun r : ℝ => mass (fun q => cthickening r (sumset C D q)))
      (𝓝 0) (𝓝 (mass (sumset C D))) := by
    unfold mass
    apply tendsto_finsetSum
    intro q _
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_cthickening_of_isCompact (hSc q))
  apply ge_of_tendsto (hl.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact neighborhood_bound_at C D g hne ξ hgap hr.1 hr.2

/-- **Compact Kneser alternative on a circle of any period.**  For compact families `C, D` and any family `Y`
containing their fibrewise sums: either the masses are superadditive, or every fibre `Y (g + h)` with `C g`,
`D h` nonempty is the whole circle. -/
theorem kneser_alt {T : ℝ} [Fact (0 < T)] (C D Y : Q → Set (AddCircle T))
    (hCc : ∀ q, IsCompact (C q)) (hDc : ∀ q, IsCompact (D q))
    (hadd : ∀ g h z w, z ∈ C g → w ∈ D h → z + w ∈ Y (g + h)) :
    (∑ q : Q, (volume (C q)).toReal) + (∑ q : Q, (volume (D q)).toReal) ≤ ∑ q : Q, (volume (Y q)).toReal ∨
      ∀ g h, (C g).Nonempty → (D h).Nonempty → Y (g + h) = univ := by
  classical
  let e := AddCircle.equivAddCircle T 1 (ne_of_gt (Fact.out : 0 < T)) one_ne_zero
  let hm := AddCircle.homeomorphAddCircle T 1 (ne_of_gt (Fact.out : 0 < T)) one_ne_zero
  have hcont : Continuous e := hm.continuous
  let C' : Q → Set UnitAddCircle := fun q => e '' C q
  let D' : Q → Set UnitAddCircle := fun q => e '' D q
  let Y' : Q → Set UnitAddCircle := fun q => e '' Y q
  have hC'c (q : Q) : IsCompact (C' q) := (hCc q).image hcont
  have hD'c (q : Q) : IsCompact (D' q) := (hDc q).image hcont
  have hadd' (q : Q) : sumset C' D' q ⊆ Y' q := by
    intro z hz
    obtain ⟨g, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩ := hz
    refine ⟨a + b, ?_, map_add e a b⟩
    simpa using hadd g (q - g) a b ha hb
  by_cases hfull : ∀ g, (sumset C' D' g).Nonempty → sumset C' D' g = univ
  · right
    intro g h ⟨c, hc⟩ ⟨d, hd⟩
    have hne : (sumset C' D' (g + h)).Nonempty :=
      ⟨e c + e d, Set.mem_iUnion.mpr ⟨g, by
        rw [show g + h - g = h by abel]; exact Set.add_mem_add ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩⟩⟩
    have hY : Y' (g + h) = univ := eq_univ_of_univ_subset ((hfull _ hne).symm.subset.trans (hadd' _))
    apply eq_univ_of_forall
    intro x
    have hx : e x ∈ Y' (g + h) := hY ▸ mem_univ _
    obtain ⟨y, hy, hxy⟩ := hx
    exact e.injective hxy ▸ hy
  · left
    push Not at hfull
    obtain ⟨g, hne, hnu⟩ := hfull
    have hk := compact_label_gap C' D' hC'c hD'c g hne hnu
    have hk' := hk.trans (mass_mono hadd')
    obtain ⟨c, hc, hscale⟩ := Erdos361.W0PeriodKneser.rescale_mass (T := T)
    have heq (A : Q → Set (AddCircle T)) :
        (∑ q : Q, (volume (A q)).toReal) = c * mass (fun q => e '' A q) := by
      simp_rw [hscale]
      exact (Finset.mul_sum ..).symm
    rw [heq C, heq D, heq Y, ← mul_add]
    exact mul_le_mul_of_nonneg_left hk' hc.le

end Shortcut.G33G36.Win

#print axioms Shortcut.G33G36.Win.compact_label_gap
#print axioms Shortcut.G33G36.Win.kneser_alt
