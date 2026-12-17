module
public import Erdos361.Layered.Upper.Pair
public import Erdos361.W0.EnvelopeLower
public import Erdos361.Critical.V4OrdinaryCompatibility
public import Erdos361.Layered.Interface.ScalarCandidates

@[expose] public section


/-! # Common tools for kernels of prime order -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource InMul relSup)
open CoreJiaR7Counted

namespace Shortcut.W8UP

/-- A kernel of prime order `p ∣ |G|` (copy of the private `CoreJiaR7.exists_kernel`). -/
theorem exists_kernel {G : Type} [AddCommGroup G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Fintype.card G) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (π : G →+ H),
      Function.Surjective π ∧ Nat.card π.ker = p ∧ Fintype.card G = p * Fintype.card H := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hd
  let K := AddSubgroup.zmultiples x
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite _
  refine ⟨G ⧸ K, inferInstance, inferInstance, QuotientAddGroup.mk' K,
    QuotientAddGroup.mk'_surjective K, ?_, ?_⟩
  · rw [QuotientAddGroup.ker_mk']
    rw [Nat.card_zmultiples, hx]
  · have h := K.card_eq_card_quotient_mul_card_addSubgroup
    rw [Nat.card_zmultiples, hx] at h
    simpa [Nat.card_eq_fintype_card, mul_comm] using h

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

theorem relSup_le {ν : G} {d B : ℝ} (hB : 0 ≤ B)
    (h : ∀ M : G → Set ℝ, RelSource M → 0 < prefixMass (CoreJiaR7.safe M ν) d →
      (prefixMass M d + prefixMass (CoreJiaR7.safe M ν) d) / 2 ≤ B) : relSup ν d ≤ B := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro x (rfl | ⟨M, hM, hp, rfl⟩)
  · exact hB
  · exact h M hM hp

theorem le_relSup {M : G → Set ℝ} {ν : G} {d : ℝ} (hM : RelSource M) (hd : 0 ≤ d)
    (hp : 0 < prefixMass (CoreJiaR7.safe M ν) d) :
    prefixMass M d + prefixMass (CoreJiaR7.safe M ν) d ≤ 2 * relSup ν d := by
  have := le_csSup (CoreJiaR7.relValues_bdd ν hd) (Or.inr ⟨M, hM, hp, rfl⟩)
  unfold relSup
  linarith

theorem rel_of_adm {Ω : G → Set ℝ} {ν : G} (h : TargetAdmissible Ω ν) : RelSource Ω :=
  ⟨h.nonnegative, h.closed, h.origin, h.additive⟩

theorem layer_rel {π : G →+ H} {M : G → Set ℝ} (hM : RelSource M) (hp : (Nat.card π.ker).Prime) :
    RelSource (layer π M 0) :=
  ⟨fun _ _ ht => layer_nonneg π hM.nonneg ht, fun h => C_closed hM 0 h, C0_origin hM, C0_add hM hp⟩

theorem V0_pos {π : G →+ H} (hπ : Function.Surjective π) {M : G → Set ℝ} {η : G} {d : ℝ}
    (hM : RelSource M) (hJ : 0 < prefixMass (CoreJiaR7.safe M η) d) : 0 < V π M η d 0 := by
  have h := exact π hπ (safe_measurable (η := η) hM) d
  by_contra hn
  have hz : ∀ i, V π M η d i ≤ 0 := fun i => (V_anti (Nat.zero_le i)).trans (not_lt.mp hn)
  have h1 : ∑ i ∈ Finset.range (Nat.card π.ker),
      prefixMass (layer π (CoreJiaR7.safe M η) i) d ≤ 0 := Finset.sum_nonpos fun i _ => hz i
  rw [h] at h1
  have : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast Nat.card_pos
  nlinarith

/-- Copy of `Leanify.Seven23.ThreeStep.pair_safe`. -/
theorem pair_safe {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}
    (hM : RelSource M) (hd0 : 0 ≤ d) (hd1 : d < 1) {r : ℕ}
    (hr : Nat.card π.ker - 1 - r ≤ r) (hV : 0 < V π M η d r) :
    L π M d (Nat.card π.ker - 1 - r) + V π M η d r ≤ 2 * relSup (π η) d := by
  set i := Nat.card π.ker - 1 - r
  have hsafe : ∀ h, layer π (CoreJiaR7.safe M η) r h ∩ Icc 0 d ⊆
      CoreJiaR7.safe (qtSource π M i) (π η) h := fun h t ht =>
    ⟨Or.inr (layer_anti π M hr h (layer_mono_source π (CoreJiaR7.safe_subset M η) r h ht.1)), by
      rintro (h0 | hC)
      · have := (mem_zeroPiece.mp h0).2
        linarith [ht.2.2]
      · exact inclusion π M η ht.1 hC⟩
  have hJ : V π M η d r ≤ prefixMass (CoreJiaR7.safe (qtSource π M i) (π η)) d := by
    unfold V
    rw [← prefixMass_inter_Icc]
    exact prefixMass_mono_set hsafe d
  have hNm : L π M d i ≤ prefixMass (qtSource π M i) d :=
    prefixMass_mono_set (fun h x hx => Or.inr hx) d
  have := le_relSup (qtSource_rel π hM i) hd0 (by linarith : 0 < prefixMass
    (CoreJiaR7.safe (qtSource π M i) (π η)) d)
  linarith

theorem intervalMass_full {X : Set ℝ} {T a b : ℝ} (h0 : 0 ≤ a) (hX : Ici T ⊆ X) (hT : T ≤ a)
    (hab : a ≤ b) : intervalMass X a + (b - a) ≤ intervalMass X b := by
  unfold intervalMass
  have hdis : Disjoint (X ∩ Icc 0 a) (Ioc a b) := by
    rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2.2, h2.1]
  have hs : X ∩ Icc 0 a ∪ Ioc a b ⊆ X ∩ Icc 0 b := by
    rintro t (h | h)
    · exact ⟨h.1, h.2.1, h.2.2.trans hab⟩
    · exact ⟨hX (hT.trans h.1.le), h0.trans h.1.le, h.2⟩
  have := ENNReal.toReal_mono (CoreJia.intervalMass_finite X b) (measure_mono hs)
  rwa [measure_union hdis measurableSet_Ioc, ENNReal.toReal_add (CoreJia.intervalMass_finite X a)
    (by simp), Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at this

/-- A family that is full beyond `T` has exactly the length as increment. -/
theorem prefix_full {X : H → Set ℝ} {T a b : ℝ} (h0 : 0 ≤ a) (hX : ∀ h, Ici T ⊆ X h) (hT : T ≤ a)
    (hab : a ≤ b) : prefixMass X a + (b - a) ≤ prefixMass X b := by
  have hn : (0 : ℝ) < Fintype.card H := by
    have : Nonempty H := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  unfold prefixMass
  rw [div_add' _ _ _ hn.ne']
  apply div_le_div_of_nonneg_right _ hn.le
  have := Finset.sum_le_sum fun h (_ : h ∈ (Finset.univ : Finset H)) =>
    intervalMass_full h0 (hX h) hT hab
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

/-- Reflection of two families in a window `[a,c]`, centre `(a+c)/2`. -/
theorem reflect_window {X Y : H → Set ℝ} (hX : ∀ h, MeasurableSet (X h))
    (hY : ∀ h, MeasurableSet (Y h)) {a c τ : ℝ} (hac : a ≤ c) (hτ : a + c = τ) (ηH : H)
    (hno : ∀ h s t, s ∈ X h → t ∈ Y (ηH - h) → s ∈ Icc a c → t ∈ Icc a c → s + t = τ → False) :
    mass (fun h => X h ∩ Icc a c) + mass (fun h => Y h ∩ Icc a c) ≤ c - a := by
  by_contra hlt
  push Not at hlt
  have hmem := CoreJia.RealReflection.reflection_of_mass_gt
    (fun h => X h ∩ Icc a c) (fun h => Y h ∩ Icc a c)
    (fun h => (hX h).inter measurableSet_Icc) (fun h => (hY h).inter measurableSet_Icc)
    (L := a) (R := c) (t := τ) (η := ηH) hac (fun _ => inter_subset_right)
    (fun q x hx => by
      obtain ⟨h0, h1⟩ := hx.2
      constructor <;> linarith) hlt
  obtain ⟨h, s, hs, t, ht, hst⟩ := Set.mem_iUnion.mp hmem
  exact hno h s t hs.1 ht.1 hs.2 ht.2 hst


/-- A subgroup avoiding the target gives an ordinary family of mass `d/[G:J]`. -/
theorem index_le_ordinarySup {ν : G} (J : AddSubgroup G) (hν : ν ∉ J) {d : ℝ} (hd : 0 ≤ d) :
    d / (J.index : ℝ) ≤ ordinarySup ν d := by
  classical
  set Ω : G → Set ℝ := fun g => if g ∈ J then Ici 0 else ∅ with hΩ
  have hmem : ∀ (g : G) (t : ℝ), t ∈ Ω g → g ∈ J ∧ 0 ≤ t := by
    intro g t ht
    by_cases hg : g ∈ J
    · exact ⟨hg, by simpa [hΩ, hg] using ht⟩
    · simp only [hΩ, if_neg hg] at ht
      exact absurd ht (notMem_empty t)
  have hin : ∀ (g : G) (t : ℝ), g ∈ J → 0 ≤ t → t ∈ Ω g := by
    intro g t hg ht
    simpa [hΩ, hg] using ht
  have hadm : TargetAdmissible Ω ν := by
    refine ⟨fun g t ht => (hmem g t ht).2, ?_, hin 0 0 J.zero_mem le_rfl, ?_, ?_⟩
    · intro g
      by_cases hg : g ∈ J
      · simpa [hΩ, hg] using (isClosed_Ici : IsClosed (Ici (0 : ℝ)))
      · simpa [hΩ, hg] using isClosed_empty
    · intro g h s t hs ht
      obtain ⟨hg, hs0⟩ := hmem g s hs
      obtain ⟨hh, ht0⟩ := hmem h t ht
      exact hin _ _ (J.add_mem hg hh) (by linarith)
    · intro h1
      exact hν (hmem ν 1 h1).1
  have hmass : prefixMass Ω d = d / (J.index : ℝ) := by
    have hcard : (0 : ℝ) < Fintype.card G := by
      have : Nonempty G := ⟨0⟩
      exact_mod_cast Fintype.card_pos
    have hpt : ∀ g : G, intervalMass (Ω g) d = if g ∈ J then d else 0 := by
      intro g
      by_cases hg : g ∈ J
      · rw [if_pos hg]
        unfold intervalMass
        rw [show Ω g ∩ Icc 0 d = Icc 0 d from
          inter_eq_right.mpr (fun x hx => hin g x hg hx.1), Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hd]
      · rw [if_neg hg]
        simp [intervalMass, hΩ, hg]
    unfold prefixMass
    rw [Finset.sum_congr rfl (fun g _ => hpt g), ← Finset.sum_filter]
    have hJc : (Finset.univ.filter (fun g : G => g ∈ J)).card = Nat.card J := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_const, hJc, nsmul_eq_mul]
    have hidx : (Nat.card J : ℝ) * (J.index : ℝ) = (Fintype.card G : ℝ) := by
      have := J.card_mul_index
      rw [Nat.card_eq_fintype_card (α := G)] at this
      exact_mod_cast this
    have hi : (0 : ℝ) < J.index := by
      have := J.index_ne_zero_of_finite
      have : 0 < J.index := Nat.pos_of_ne_zero this
      exact_mod_cast this
    field_simp
    nlinarith [hidx]
  rw [← hmass]
  exact le_csSup (CoreJia.Ordinary.ordinaryValues_bdd ν hd) (Or.inr ⟨Ω, hadm, rfl⟩)

/-- If the relative capacity of `α` is at most `B < b`, then `α` is a label of `C_0[0,d]`. -/
theorem label_of_relSup {C : G → Set ℝ} {d : ℝ} (hd : 0 ≤ d) {α : G} {B : ℝ}
    (hB : relSup α d ≤ B) (hb : B < prefixMass C d) : α ∈ labels C d := by
  by_contra h
  have hcap := CoreJiaOrdinaryThird.support_capacity (Ω := C) (labels C d) hd
    (fun g hg => AddSubgroup.subset_closure hg)
  have h1 := index_le_ordinarySup (labels C d) h hd
  have h2 := CoreJiaR7.ordinarySup_le_relSup α hd
  linarith

/-- `b - 1/(k+2) ≤ S(d)` for `1/(k+2) ≤ b ≤ min d (1/(k+1))`. -/
theorem envelope_first_gamma (k : ℕ) {b d : ℝ} (hb : b ≤ 1 / ((k : ℝ) + 1))
    (hab : 1 / ((k : ℝ) + 2) ≤ b) (hbd : b ≤ d) : b - 1 / ((k : ℝ) + 2) ≤ envelope d := by
  have ha0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
  have h := Erdos361.W0EnvelopeLower.intervals_le_envelope k (d := d)
    (ha0.trans (hab.trans hbd)) (fun _ : Fin 1 => 1 / ((k : ℝ) + 2)) (fun _ : Fin 1 => b)
    (fun _ => ha0) (fun _ => hab) (fun _ => hbd)
    (by
      intro _ t ht
      apply Set.mem_iUnion.mpr
      refine ⟨0, ?_⟩
      simp only [Nat.cast_zero, zero_add]
      exact ⟨ht.1, ht.2.trans_le hb⟩)
    (by intro i j hij; exact False.elim (hij (Subsingleton.elim _ _)))
  simpa using h

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.index_le_ordinarySup
#print axioms Shortcut.W8UP.label_of_relSup
#print axioms Shortcut.W8UP.prefix_full
