module
public import CRPrimeFibre

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Erdos361.Final.UnitST
open Erdos361.W0Contract

variable {G : Type*} [AddCommGroup G]

def phase (m : ℕ) (digit : G → ℕ) (g : G) (t : ℝ) : ℝ := (m : ℝ) * t - digit g

/-- The genuine quotient source of §4 in claim 655(A). Zero-time fibres are
retained separately from the two closed positive-buffer branches. -/
def buffered (m : ℕ) (D : ℕ → G → Set ℝ) (digit : G → ℕ) (δ : ℝ) (k : ℕ)
    (g : G) : Set ℝ :=
  D m g ∪ ((D 0 g ∩ {0}) ∪
    ((D k g ∩ {t | δ ≤ phase m digit g t}) ∪
      (D (m - k) g ∩ {t | phase m digit g t ≤ -δ})))

theorem buffered_closed {m : ℕ} {D : ℕ → G → Set ℝ} {η : G} (hD : Layered m η D)
    (digit : G → ℕ) (δ : ℝ) {k : ℕ} (hk : k ≤ m) (g : G) :
    IsClosed (buffered m D digit δ k g) := by
  have hc : Continuous (phase m digit g) := (continuous_const.mul continuous_id).sub continuous_const
  refine (hD.closed m le_rfl g).union ?_
  refine ((hD.closed 0 (Nat.zero_le _) g).inter isClosed_singleton).union ?_
  exact ((hD.closed k hk g).inter (isClosed_le continuous_const hc)).union
    ((hD.closed (m - k) (Nat.sub_le ..) g).inter (isClosed_le hc continuous_const))

private theorem buffered_subset_ground {m : ℕ} {D : ℕ → G → Set ℝ} {η : G}
    (hD : Layered m η D) (digit : G → ℕ) (δ : ℝ) {k : ℕ} (hk : k ≤ m) (g : G) :
    buffered m D digit δ k g ⊆ D 0 g := by
  rintro t (h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact hD.nested 0 m (Nat.zero_le _) le_rfl g h
  · exact h
  · exact hD.nested 0 k (Nat.zero_le _) hk g h
  · exact hD.nested 0 (m - k) (Nat.zero_le _) (Nat.sub_le ..) g h

/-- The exact no-carry consequence needed from the compressed source.
It is imposed only on sums with a nonfull output fibre. -/
def PhaseAdditiveOffFull (m : ℕ) (D : ℕ → G → Set ℝ) (digit : G → ℕ) : Prop :=
  ∀ g h s t, s ∈ D 0 g → t ∈ D 0 h → s + t ∉ D m (g + h) →
    phase m digit (g + h) (s + t) = phase m digit g s + phase m digit h t

/-- Every buffer output is a closed additive source on the original quotient,
with the actual zero-time points and the original missing target. -/
theorem buffered_admissible {m : ℕ} {D : ℕ → G → Set ℝ} {η : G}
    (hD : Layered m η D) {digit : G → ℕ} (hη : digit η = m)
    (hzero : ∀ g, (0 : ℝ) ∈ D 0 g → digit g = 0)
    (hphase : PhaseAdditiveOffFull m D digit) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k ≤ m) :
    TargetAdmissible (buffered m D digit δ k) η := by
  have hground := buffered_subset_ground hD digit δ hk
  refine ⟨fun g t ht => hD.nonnegative 0 (Nat.zero_le _) g t (hground g ht),
    buffered_closed hD digit δ hk, Or.inr (Or.inl ⟨hD.origin, rfl⟩), ?_, ?_⟩
  · intro g h s t hs ht
    by_cases hfull : s + t ∈ D m (g + h)
    · exact Or.inl hfull
    have hs0 := hground g hs
    have ht0 := hground h ht
    have hsum := hphase g h s t hs0 ht0 hfull
    have hsfull : s ∉ D m g := fun hsB => hfull (by
      simpa using hD.additive m 0 le_rfl (Nat.zero_le _) g h s t hsB ht0)
    have htfull : t ∉ D m h := fun htB => hfull (by
      simpa using hD.additive 0 m (Nat.zero_le _) le_rfl g h s t hs0 htB)
    have hlevels (i j l : ℕ) (hi : i ≤ m) (hj : j ≤ m) (hl : l ≤ min (i + j) m)
        (hs' : s ∈ D i g) (ht' : t ∈ D j h) : s + t ∈ D l (g + h) :=
      hD.nested l _ hl (min_le_right _ _) (g + h) (hD.additive i j hi hj g h s t hs' ht')
    have hk' := Nat.sub_le m k
    have hpos (hlev : s + t ∈ D k (g + h)) (hp : δ ≤ phase m digit (g + h) (s + t)) :
        s + t ∈ buffered m D digit δ k (g + h) := Or.inr (Or.inr (Or.inl ⟨hlev, hp⟩))
    have hneg (hlev : s + t ∈ D (m - k) (g + h))
        (hn : phase m digit (g + h) (s + t) ≤ -δ) :
        s + t ∈ buffered m D digit δ k (g + h) := Or.inr (Or.inr (Or.inr ⟨hlev, hn⟩))
    rcases hs with hsB | ⟨hsz, rfl⟩ | ⟨hsp, hsu⟩ | ⟨hsn, hsu⟩
    · exact (hsfull hsB).elim
    · have hgz : phase m digit g 0 = 0 := by simp [phase, hzero g hsz]
      rcases ht with htB | ⟨htz, rfl⟩ | ⟨htp, htu⟩ | ⟨htn, htu⟩
      · exact (htfull htB).elim
      · exact Or.inr (Or.inl ⟨hlevels 0 0 0 (by omega) (by omega) (by omega) hsz htz, by simp⟩)
      · change δ ≤ phase m digit h t at htu
        exact hpos (hlevels 0 k k (by omega) hk (by omega) hsz htp) (by linarith)
      · change phase m digit h t ≤ -δ at htu
        exact hneg (hlevels 0 (m - k) (m - k) (by omega) hk' (by omega) hsz htn) (by linarith)
    · change δ ≤ phase m digit g s at hsu
      rcases ht with htB | ⟨htz, rfl⟩ | ⟨htp, htu⟩ | ⟨htn, _⟩
      · exact (htfull htB).elim
      · have hhz : phase m digit h 0 = 0 := by simp [phase, hzero h htz]
        exact hpos (hlevels k 0 k hk (by omega) (by omega) hsp htz) (by linarith)
      · change δ ≤ phase m digit h t at htu
        exact hpos (hlevels k k k hk hk (by omega) hsp htp) (by linarith)
      · exact (hfull (hlevels k (m - k) m hk hk' (by omega) hsp htn)).elim
    · change phase m digit g s ≤ -δ at hsu
      rcases ht with htB | ⟨htz, rfl⟩ | ⟨htp, _⟩ | ⟨htn, htu⟩
      · exact (htfull htB).elim
      · have hhz : phase m digit h 0 = 0 := by simp [phase, hzero h htz]
        exact hneg (hlevels (m - k) 0 (m - k) hk' (by omega) (by omega) hsn htz) (by linarith)
      · exact (hfull (hlevels (m - k) k m hk' hk (by omega) hsn htp)).elim
      · change phase m digit h t ≤ -δ at htu
        exact hneg (hlevels (m - k) (m - k) (m - k) hk' hk' (by omega) hsn htn) (by linarith)
  · have htarget : phase m digit η 1 = 0 := by simp [phase, hη]
    intro h
    rcases h with hB | ⟨_, hzero'⟩ | ⟨_, hp⟩ | ⟨_, hn⟩
    · exact hD.avoids hB
    · exact one_ne_zero hzero'
    · change δ ≤ phase m digit η 1 at hp
      linarith
    · change phase m digit η 1 ≤ -δ at hn
      linarith

private def band (m digit : ℕ) (δ : ℝ) : Set ℝ :=
  Icc (((digit : ℝ) - δ) / m) (((digit : ℝ) + δ) / m)

private theorem band_mass_le {m : ℕ} (hm : 0 < m) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) (d : ℝ) :
    intervalMass (band m j δ) d ≤ 2 * δ / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h₁ : ((j : ℝ) - δ) / m ≤ ((j : ℝ) + δ) / m := by gcongr; linarith
  unfold intervalMass band
  calc
    _ ≤ (volume (Icc (((j : ℝ) - δ) / m) (((j : ℝ) + δ) / m))).toReal :=
      ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono inter_subset_left)
    _ = ((j : ℝ) + δ) / m - ((j : ℝ) - δ) / m := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h₁)]
    _ = 2 * δ / m := by ring

omit [AddCommGroup G] in
private theorem indicator_sum_le_buffered {m : ℕ} (hm : 0 < m)
    (D : ℕ → G → Set ℝ) (digit : G → ℕ) (δ d t : ℝ) (g : G) :
    (∑ i ∈ Finset.range (m + 1), cutoffIndicator (D i g) d t) ≤
      (∑ i ∈ Finset.range (m + 1), cutoffIndicator (buffered m D digit δ i g) d t) +
        ((m + 1 : ℕ) : ℝ) * cutoffIndicator (band m (digit g) δ) d t := by
  classical
  by_cases ht : t ∈ Icc (0 : ℝ) d
  · have hmono {A B : Set ℝ} (h : t ∈ A → t ∈ B) :
        cutoffIndicator A d t ≤ cutoffIndicator B d t := by
      by_cases hA : t ∈ A
      · simp [cutoffIndicator, hA, h hA, ht]
      · by_cases hB : t ∈ B <;> simp [cutoffIndicator, hA, hB, ht]
    by_cases hh : t ∈ band m (digit g) δ
    · have htotal : (∑ i ∈ Finset.range (m + 1), cutoffIndicator (D i g) d t) ≤
          ((m + 1 : ℕ) : ℝ) := by
        calc
          _ ≤ ∑ _ ∈ Finset.range (m + 1), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hA : t ∈ D i g <;> simp [cutoffIndicator, hA, ht]
          _ = _ := by simp
      rw [show cutoffIndicator (band m (digit g) δ) d t = 1 by simp [cutoffIndicator, ht, hh], mul_one]
      exact htotal.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => by
        by_cases hB : t ∈ buffered m D digit δ i g <;> simp [cutoffIndicator, hB, ht])))
    have hposneg : δ ≤ phase m digit g t ∨ phase m digit g t ≤ -δ := by
      by_contra h
      have hp : phase m digit g t < δ := lt_of_not_ge (fun hp => h (Or.inl hp))
      have hn : -δ < phase m digit g t := lt_of_not_ge (fun hn => h (Or.inr hn))
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      apply hh
      refine ⟨(div_le_iff₀ hm').mpr ?_, (le_div_iff₀ hm').mpr ?_⟩ <;>
        unfold phase at hp hn <;> linarith
    have hband : cutoffIndicator (band m (digit g) δ) d t = 0 := by
      simp [cutoffIndicator, hh]
    rw [hband, mul_zero, add_zero]
    rcases hposneg with hp | hn
    · exact Finset.sum_le_sum (fun i _ => hmono (fun hi => Or.inr (Or.inr (Or.inl ⟨hi, hp⟩))))
    · rw [← (show (∑ i ∈ Finset.range (m + 1), cutoffIndicator (D (m - i) g) d t) =
          ∑ i ∈ Finset.range (m + 1), cutoffIndicator (D i g) d t by
          simpa using Finset.sum_range_reflect (fun i => cutoffIndicator (D i g) d t) (m + 1))]
      exact Finset.sum_le_sum (fun i _ => hmono (fun hi => Or.inr (Or.inr (Or.inr ⟨hi, hn⟩))))
  · simp [cutoffIndicator, ht]

private theorem sum_mass_le_buffered {m : ℕ} (hm : 0 < m) {D : ℕ → G → Set ℝ}
    {η : G} (hD : Layered m η D) (digit : G → ℕ) {δ : ℝ} (hδ : 0 < δ) (d : ℝ) (g : G) :
    (∑ i ∈ Finset.range (m + 1), intervalMass (D i g) d) ≤
      (∑ i ∈ Finset.range (m + 1), intervalMass (buffered m D digit δ i g) d) +
        ((m + 1 : ℕ) : ℝ) * (2 * δ / m) := by
  have hDint i (hi : i ∈ Finset.range (m + 1)) :=
    cutoffIndicator_integrable (hD.closed i (by simpa using Finset.mem_range.mp hi) g) d
  have hUint i (hi : i ∈ Finset.range (m + 1)) :=
    cutoffIndicator_integrable (buffered_closed hD digit δ (by simpa using Finset.mem_range.mp hi) g) d
  have hband := cutoffIndicator_integrable (A := band m (digit g) δ) isClosed_Icc d
  have hint := integral_mono (integrable_finsetSum _ hDint)
    ((integrable_finsetSum _ hUint).add (hband.const_mul ((m + 1 : ℕ) : ℝ)))
    (fun t => indicator_sum_le_buffered hm D digit δ d t g)
  rw [integral_add' (integrable_finsetSum _ hUint) (hband.const_mul _),
    integral_const_mul, integral_cutoffIndicator (A := band m (digit g) δ) isClosed_Icc d,
    integral_finsetSum _ hDint,
    integral_finsetSum _ hUint] at hint
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (band_mass_le hm (digit g) hδ d) (Nat.cast_nonneg _)))
  refine le_trans (le_of_eq ?_) (le_trans hint (le_of_eq ?_))
  · apply Finset.sum_congr rfl
    intro i hi
    exact (integral_cutoffIndicator (hD.closed i (by simpa using Finset.mem_range.mp hi) g) d).symm
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_cutoffIndicator (buffered_closed hD digit δ
      (by simpa using Finset.mem_range.mp hi) g) d

/-- Integrate the two complementary threshold counts with a per-label buffer
bound. The error is at most `2δ/m`, which suffices to remove the buffer. -/
theorem layerMass_le_buffer_average [Fintype G] {m : ℕ} (hm : 0 < m) {D : ℕ → G → Set ℝ}
    {η : G} (hD : Layered m η D) (digit : G → ℕ) {δ : ℝ} (hδ : 0 < δ) (d : ℝ) :
    layerMass m D d ≤
      (∑ i ∈ Finset.range (m + 1), prefixMass (buffered m D digit δ i) d) / (m + 1 : ℕ) +
        2 * δ / m := by
  classical
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset G))
    (fun g _ => sum_mass_le_buffered hm hD digit hδ d g)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  unfold layerMass prefixMass
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, Finset.sum_comm (s := Finset.range (m + 1)),
    div_div, div_div]
  apply (div_le_iff₀ (mul_pos hc hp)).mpr
  rw [add_mul, div_mul_cancel₀ _ (mul_pos hc hp).ne']
  convert hsum using 1
  ring

/-- Sections 4–5 of ST. Once the compressed source has the original no-carry
condition, its entire score is paid by the ordinary supremum on the quotient. -/
theorem layerMass_le_ordinarySup [Fintype G] {m : ℕ} (hm : 0 < m) {D : ℕ → G → Set ℝ}
    {η : G} (hD : Layered m η D) {digit : G → ℕ} (hη : digit η = m)
    (hzero : ∀ g, (0 : ℝ) ∈ D 0 g → digit g = 0)
    (hphase : PhaseAdditiveOffFull m D digit) {d : ℝ} (hd : 0 ≤ d) :
    layerMass m D d ≤ ordinarySup η d := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε * (m : ℝ) / 2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbound : (∑ i ∈ Finset.range (m + 1), prefixMass (buffered m D digit δ i) d) /
      (m + 1 : ℕ) ≤ ordinarySup η d := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    rw [mul_comm]
    calc
      _ ≤ ∑ _ ∈ Finset.range (m + 1), ordinarySup η d := by
        apply Finset.sum_le_sum
        intro i hi
        apply le_csSup (ordinaryValues_bdd η hd)
        refine Or.inr ⟨_, buffered_admissible hD hη hzero hphase hδ ?_, rfl⟩
        simpa using Finset.mem_range.mp hi
      _ = _ := by simp
  have hε' : 2 * δ / m = ε := by dsimp [δ]; field_simp
  exact (layerMass_le_buffer_average hm hD digit hδ d).trans (by rw [hε']; gcongr)

end Erdos361.Final.UnitST

#print axioms Erdos361.Final.UnitST.buffered_admissible
#print axioms Erdos361.Final.UnitST.layerMass_le_ordinarySup
