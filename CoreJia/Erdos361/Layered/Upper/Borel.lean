module
public import Erdos361.Layered.Upper.Tools

@[expose] public section


/-! # Families whose finite sums avoid the target (`lem:borel-approx`)

A closed family whose iterated sums (restricted to `[0,d]`) never reach `(1, ν)` has prefix mass
at most the ordinary capacity of `ν`.  Instead of general finite sums the hypotheses name a second
family `F` that absorbs all sums of at least three terms; this is how the layers of a composite
kernel behave (`X + X + X` has every lift). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJia.MultiSourceAlgebra (sumFamilies familyAdd)

namespace Shortcut.W8UP

section borel
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

theorem sumFamilies_lower {K : Q → Set ℝ} {δ : ℝ} (hK : ∀ q, K q ⊆ Ici δ) (hδ : 0 ≤ δ) :
    ∀ (j : ℕ) (q : Q), sumFamilies (List.replicate j K) q ⊆ Ici ((j : ℝ) * δ) := by
  intro j
  induction j with
  | zero =>
    intro q x hx
    simp only [List.replicate_zero, sumFamilies] at hx
    split_ifs at hx with hq
    · rw [mem_singleton_iff] at hx
      simp [hx]
    · exact absurd hx (notMem_empty x)
  | succ j ih =>
    intro q x hx
    rw [List.replicate_succ] at hx
    obtain ⟨g, a, ha, b, hb, rfl⟩ := mem_iUnion.mp hx
    have h1 := hK g ha
    have h2 := ih (q - g) hb
    simp only [mem_Ici] at *
    push_cast
    linarith

/-- The sums of at least three terms land in `F`. -/
theorem sumFamilies_mem_F {X F : Q → Set ℝ} {d : ℝ}
    (hXF3 : ∀ g h k (s t r : ℝ), s ∈ X g → t ∈ X h → r ∈ X k → s ∈ Icc 0 d → t ∈ Icc 0 d →
      r ∈ Icc 0 d → s + (t + r) ∈ F (g + (h + k)))
    (hFX : ∀ g h (s t : ℝ), s ∈ F g → t ∈ X h → t ∈ Icc 0 d → s + t ∈ F (g + h)) :
    ∀ (j : ℕ) (q : Q),
      sumFamilies (List.replicate (j + 3) (fun q => X q ∩ Icc 0 d)) q ⊆ F q := by
  intro j
  induction j with
  | zero =>
    intro q x hx
    obtain ⟨g, a, ha, b, hb, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨h, c, hc, e, he, rfl⟩ := mem_iUnion.mp hb
    obtain ⟨k, f, hf, z, hz, rfl⟩ := mem_iUnion.mp he
    have hz0 : z = 0 ∧ q - g - h - k = 0 := by
      simp only [List.replicate_zero, sumFamilies] at hz
      split_ifs at hz with hq
      · exact ⟨by simpa using hz, hq⟩
      · exact absurd hz (notMem_empty z)
    obtain ⟨rfl, hq0⟩ := hz0
    have hq : g + (h + k) = q := by
      have : q - g - h - k = 0 := hq0
      have : q - (g + (h + k)) = 0 := by rw [← this]; abel
      exact (sub_eq_zero.mp this).symm
    rw [← hq]
    have key : a + (c + (f + 0)) ∈ F (g + (h + k)) := by
      rw [show a + (c + (f + 0)) = a + (c + f) by ring]
      exact hXF3 g h k a c f ha.1 hc.1 hf.1 ha.2 hc.2 hf.2
    exact key
  | succ j ih =>
    intro q x hx
    rw [List.replicate_succ] at hx
    obtain ⟨g, a, ha, b, hb, rfl⟩ := mem_iUnion.mp hx
    have hbF := ih (q - g) hb
    have h1 : b + a ∈ F (q - g + g) := hFX _ _ _ _ hbF ha.1 ha.2
    rw [show q - g + g = q by abel] at h1
    have h2 : a + b ∈ F q := by rw [show a + b = b + a by ring]; exact h1
    exact h2

/-- `lem:borel-approx`, in the form used for `lem:up-middle`. -/
theorem sums_avoid_bound {X F : Q → Set ℝ} {ν : Q} {d : ℝ} (hd : 0 < d) (hd2 : 2 * d < 1)
    (hXc : ∀ q, IsClosed (X q)) (hX0 : ∀ q t, t ∈ X q → 0 ≤ t)
    (hXF3 : ∀ g h k (s t r : ℝ), s ∈ X g → t ∈ X h → r ∈ X k → s ∈ Icc 0 d → t ∈ Icc 0 d →
      r ∈ Icc 0 d → s + (t + r) ∈ F (g + (h + k)))
    (hFX : ∀ g h (s t : ℝ), s ∈ F g → t ∈ X h → t ∈ Icc 0 d → s + t ∈ F (g + h))
    (hF1 : (1 : ℝ) ∉ F ν) :
    prefixMass X d ≤ ordinarySup ν d := by
  classical
  have hcard : (0 : ℝ) < Fintype.card Q := by
    have : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := min ε d / 2 with hδdef
  have hδ0 : 0 < δ := by
    rw [hδdef]
    have : 0 < min ε d := lt_min hε hd
    linarith
  have hδd : δ < d := by
    rw [hδdef]
    have : min ε d ≤ d := min_le_right _ _
    linarith
  have hδε : δ ≤ ε := by
    rw [hδdef]
    have : min ε d ≤ ε := min_le_left _ _
    linarith
  set K : Q → Set ℝ := fun q => X q ∩ Icc δ d with hKdef
  have hKc : ∀ q, IsCompact (K q) := fun q => isCompact_Icc.inter_left (hXc q)
  have hKsub : ∀ q, K q ⊆ Icc 0 d := fun q x hx => ⟨le_trans hδ0.le hx.2.1, hx.2.2⟩
  have hKI : ∀ q, K q ⊆ Ici δ := fun q x hx => hx.2.1
  have hKX : ∀ q, K q ⊆ X q ∩ Icc 0 d := fun q x hx => ⟨hx.1, hKsub q hx⟩
  set m : ℕ := ⌈1 / δ⌉₊ with hmdef
  have hm : 1 ≤ (m : ℝ) * δ := by
    have h1 : 1 / δ ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hδ0] at h1
    linarith
  -- the admissible family
  set Ω' : Q → Set ℝ := fun q =>
    CoreJiaR7Counted.zeroPiece q ∪
      (⋃ j ∈ Finset.Icc 1 m, sumFamilies (List.replicate j K) q) ∪ Ici (((m : ℝ) + 1) * δ)
    with hΩ'
  have hupper : ∀ (j : ℕ) (q : Q), sumFamilies (List.replicate j K) q ⊆ Icc 0 ((j : ℝ) * d) := by
    intro j q
    have := CoreJia.MultiSourceAlgebra.sumFamilies_bound (List.replicate j K)
      (L := d) (fun A hA q => by
        obtain ⟨-, rfl⟩ := List.mem_replicate.mp hA
        exact hKsub q) q
    simpa using this
  have hlower := sumFamilies_lower hKI hδ0.le
  have hnonneg : ∀ q t, t ∈ Ω' q → 0 ≤ t := by
    rintro q t ((h0 | hj) | hray)
    · rw [(CoreJiaR7Counted.mem_zeroPiece.mp h0).2]
    · obtain ⟨j, -, hjt⟩ := mem_iUnion₂.mp hj
      exact (hupper j q hjt).1
    · have : ((m : ℝ) + 1) * δ ≤ t := hray
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hclosed : ∀ q, IsClosed (Ω' q) := by
    intro q
    refine IsClosed.union (IsClosed.union (CoreJiaR7Counted.zeroPiece_closed q) ?_) isClosed_Ici
    refine isClosed_biUnion_finset fun j _ => ?_
    exact (CoreJia.MultiSourceAlgebra.sumFamilies_compact (List.replicate j K)
      (fun A hA q => by
        obtain ⟨-, rfl⟩ := List.mem_replicate.mp hA
        exact hKc q) q).isClosed
  have hray_mem : ∀ (q : Q) (t : ℝ), ((m : ℝ) + 1) * δ ≤ t → t ∈ Ω' q := fun q t ht =>
    Or.inr ht
  have hjmem : ∀ (j : ℕ) (q : Q) (t : ℝ), 1 ≤ j → j ≤ m →
      t ∈ sumFamilies (List.replicate j K) q → t ∈ Ω' q := by
    intro j q t h1 h2 ht
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨h1, h2⟩, ht⟩))
  have hsumadd : ∀ (i j : ℕ) (q q' : Q) (s t : ℝ), s ∈ sumFamilies (List.replicate i K) q →
      t ∈ sumFamilies (List.replicate j K) q' →
      s + t ∈ sumFamilies (List.replicate (i + j) K) (q + q') := by
    intro i
    induction i with
    | zero =>
      intro j q q' s t hs ht
      simp only [List.replicate_zero, sumFamilies] at hs
      split_ifs at hs with hq
      · rw [mem_singleton_iff] at hs
        subst hs; subst hq
        simpa using ht
      · exact absurd hs (notMem_empty s)
    | succ i ih =>
      intro j q q' s t hs ht
      rw [List.replicate_succ] at hs
      obtain ⟨g, a, ha, b, hb, rfl⟩ := mem_iUnion.mp hs
      have hrec := ih j (q - g) q' b t hb ht
      rw [show i + 1 + j = (i + j) + 1 by ring, List.replicate_succ]
      refine mem_iUnion.mpr ⟨g, a, ha, b + t, ?_, by ring⟩
      rwa [show q + q' - g = q - g + q' by abel]
  have hadd : ∀ g h s t, s ∈ Ω' g → t ∈ Ω' h → s + t ∈ Ω' (g + h) := by
    rintro g h s t hs ht
    rcases hs with (h0 | hj) | hray
    · obtain ⟨hg, hs0⟩ := CoreJiaR7Counted.mem_zeroPiece.mp h0
      subst hg; subst hs0
      simpa using ht
    · obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp hj
      rw [Finset.mem_Icc] at hi
      rcases ht with (h0' | hj') | hray'
      · obtain ⟨hh, ht0⟩ := CoreJiaR7Counted.mem_zeroPiece.mp h0'
        subst hh; subst ht0
        simpa using hjmem i g s hi.1 hi.2 hit
      · obtain ⟨j, hjj, hjt⟩ := mem_iUnion₂.mp hj'
        rw [Finset.mem_Icc] at hjj
        have hsum := hsumadd i j g h s t hit hjt
        rcases le_or_gt (i + j) m with hle | hgt
        · exact hjmem (i + j) _ _ (by omega) hle hsum
        · refine hray_mem _ _ ?_
          have h1 := (hlower i g hit)
          have h2 := (hlower j h hjt)
          simp only [mem_Ici] at h1 h2
          have : ((m : ℝ) + 1) ≤ ((i : ℝ) + j) := by
            have : m + 1 ≤ i + j := by omega
            exact_mod_cast this
          nlinarith
      · refine hray_mem _ _ ?_
        have := (hupper i g hit).1
        have h2 : ((m : ℝ) + 1) * δ ≤ t := hray'
        linarith [(hupper i g hit).1]
    · refine hray_mem _ _ ?_
      have h2 : ((m : ℝ) + 1) * δ ≤ s := hray
      have h3 : 0 ≤ t := hnonneg h t ht
      linarith
  have havoid : (1 : ℝ) ∉ Ω' ν := by
    rintro ((h0 | hj) | hray)
    · have := (CoreJiaR7Counted.mem_zeroPiece.mp h0).2
      norm_num at this
    · obtain ⟨j, hjm, hjt⟩ := mem_iUnion₂.mp hj
      rw [Finset.mem_Icc] at hjm
      rcases le_or_gt j 2 with hle | hgt
      · have := (hupper j ν hjt).2
        have hj2 : (j : ℝ) ≤ 2 := by exact_mod_cast hle
        nlinarith
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
        have hsub : sumFamilies (List.replicate (j' + 3) (fun q => X q ∩ Icc 0 d)) ν ⊆ F ν :=
          sumFamilies_mem_F hXF3 hFX j' ν
        have hmono : sumFamilies (List.replicate (j' + 3) K) ν ⊆
            sumFamilies (List.replicate (j' + 3) (fun q => X q ∩ Icc 0 d)) ν := by
          have : ∀ (i : ℕ) (q : Q), sumFamilies (List.replicate i K) q ⊆
              sumFamilies (List.replicate i (fun q => X q ∩ Icc 0 d)) q := by
            intro i
            induction i with
            | zero => intro q; exact le_rfl
            | succ i ih =>
              intro q x hx
              rw [List.replicate_succ] at hx ⊢
              obtain ⟨g, a, ha, b, hb, rfl⟩ := mem_iUnion.mp hx
              exact mem_iUnion.mpr ⟨g, a, hKX g ha, b, ih (q - g) hb, rfl⟩
          exact this _ ν
        exact hF1 (hsub (hmono hjt))
    · have h1 : ((m : ℝ) + 1) * δ ≤ 1 := hray
      nlinarith
  have hadm : TargetAdmissible Ω' ν :=
    ⟨hnonneg, hclosed, Or.inl (Or.inl (CoreJiaR7Counted.mem_zeroPiece.mpr ⟨rfl, rfl⟩)), hadd,
      havoid⟩
  -- the mass comparison
  have hmassK : prefixMass X d ≤ prefixMass Ω' d + δ := by
    unfold prefixMass
    rw [div_add' _ _ _ hcard.ne']
    refine div_le_div_of_nonneg_right ?_ hcard.le
    have hpt : ∀ q : Q, intervalMass (X q) d ≤ intervalMass (Ω' q) d + δ := by
      intro q
      have hsub : X q ∩ Icc 0 d ⊆ (Ω' q ∩ Icc 0 d) ∪ Ico 0 δ := by
        intro x hx
        rcases lt_or_ge x δ with hlt | hge
        · exact Or.inr ⟨hx.2.1, hlt⟩
        · refine Or.inl ⟨?_, hx.2⟩
          refine hjmem 1 q x le_rfl ?_ ?_
          · exact Nat.one_le_ceil_iff.mpr (by positivity)
          · rw [show List.replicate 1 K = [K] from rfl,
              CoreJia.MultiSourceAlgebra.sumFamilies_singleton]
            exact ⟨hx.1, hge, hx.2.2⟩
      have hmono := measure_mono (μ := volume) hsub
      have hu : volume ((Ω' q ∩ Icc 0 d) ∪ Ico 0 δ) ≤ volume (Ω' q ∩ Icc 0 d) + volume (Ico 0 δ) :=
        measure_union_le _ _
      have hfin1 : volume (Ω' q ∩ Icc 0 d) ≠ ⊤ := CoreJia.intervalMass_finite _ _
      have := ENNReal.toReal_mono (by
        refine ENNReal.add_ne_top.mpr ⟨hfin1, ?_⟩
        simp [Real.volume_Ico]) (hmono.trans hu)
      rw [ENNReal.toReal_add hfin1 (by simp [Real.volume_Ico]), Real.volume_Ico,
        ENNReal.toReal_ofReal (by linarith)] at this
      simpa [intervalMass] using this
    have := Finset.sum_le_sum fun q (_ : q ∈ (Finset.univ : Finset Q)) => hpt q
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hle : prefixMass Ω' d ≤ ordinarySup ν d :=
    le_csSup (CoreJia.Ordinary.ordinaryValues_bdd ν hd.le) (Or.inr ⟨Ω', hadm, rfl⟩)
  linarith

end borel
end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.sums_avoid_bound
