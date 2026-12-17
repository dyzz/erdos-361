module
public import A5Equality.ThickReceiver
public import A5Low.SmallH

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Erdos361.A5Equality
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open Erdos361.A5Payment Erdos361.A5H Erdos361.A5Low

/-- Removing the zero-time slice loses exactly zero mass, and a derived gap
allows retention of the entire remaining scored source. -/
theorem trim_mass {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} {a d : ℝ} (ha : 0<a)
    (hgap : ∀ g t, t∈Ω g → 0<t → a≤t) :
    totalMass (fun g => Ω g∩Icc a d)/(Fintype.card Q:ℝ)=prefixMass Ω d := by
  have he (g : Q) : volume (Ω g∩Icc a d)=volume (Ω g∩Icc 0 d) := by
    apply le_antisymm
    · exact measure_mono (fun t ht => ⟨ht.1,ha.le.trans ht.2.1,ht.2.2⟩)
    · have hi : Ω g∩Icc 0 d⊆(Ω g∩Icc a d)∪{0} := by
        intro t ht
        by_cases hz : t=0
        · exact Or.inr (by simpa using hz)
        · exact Or.inl ⟨ht.1,hgap g t ht.1 (lt_of_le_of_ne ht.2.1 (Ne.symm hz)),ht.2.2⟩
      have hm := (measure_mono (μ:=volume) hi).trans (measure_union_le (Ω g∩Icc a d) {0})
      simpa using hm
  unfold totalMass prefixMass intervalMass
  change (∑ g : Q, (volume (Ω g∩Icc a d)).toReal)/_ = _
  simp_rw [he]

/-- Positive-gap ordinary models cannot attain the closed H-one half-density
bound at any positive prefix. All thickened words and closedness are proved. -/
theorem strict_half {q : ℕ} [NeZero q] {ρ : ZMod q}
    {Ω : ZMod q → Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {a d : ℝ} (ha : 0<a) (hd : 0<d) (hdmax : d≤1)
    (hgap : ∀ g t, t∈Ω g → 0<t → a≤t) :
    prefixMass Ω d<d/2 := by
  classical
  have hle := original_H_one hΩ hd.le hdmax
  by_contra hn
  have heq : prefixMass Ω d=d/2 := le_antisymm hle (le_of_not_gt hn)
  obtain ⟨δ,hδ,hδa,hnew,hKc,hKd⟩ := thick_receiver hΩ (d:=d) ha
  let A : ZMod q → Set ℝ := fun g => Ω g∩Icc a d
  let K : ZMod q → Set ℝ := fun g => A g+Icc (-δ) 0
  have hAc (g : ZMod q) : IsCompact (A g) := isCompact_Icc.inter_left (hΩ.closed g)
  have htrim : totalMass A/(q:ℝ)=prefixMass Ω d := by
    simpa only [ZMod.card] using trim_mass ha hgap (d:=d)
  have hpos : 0<totalMass A := by
    have hh : 0<totalMass A/(q:ℝ) := by rw [htrim,heq]; linarith
    by_contra hn
    have ht : totalMass A≤0 := le_of_not_gt hn
    have hnq : (0:ℝ)≤q := Nat.cast_nonneg q
    have := div_nonpos_of_nonpos_of_nonneg ht hnq
    linarith
  have hex : ∃ g : ZMod q, (A g).Nonempty := by
    by_contra hn
    push Not at hn
    have hz : totalMass A=0 := by
      unfold totalMass
      apply Finset.sum_eq_zero
      intro g _
      rw [hn g]
      simp
    linarith
  obtain ⟨g0,hg0⟩ := hex
  have hδ0 : (0:ℝ)∈Icc (-δ) 0 := ⟨by linarith,le_rfl⟩
  have hmono (g : ZMod q) : volume.real (A g)≤volume.real (K g) := by
    apply measureReal_mono _ (hKc g).measure_lt_top.ne
    intro t ht
    simpa using Set.add_mem_add ht hδ0
  have hstrict : volume.real (A g0)<volume.real (K g0) := by
    have hh := compact_real_growth (hAc g0) isCompact_Icc hg0 ⟨0,hδ0⟩
    have hm : volume.real (Icc (-δ) (0:ℝ))=δ := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [hm] at hh
    linarith
  have hsum : totalMass A<totalMass K := by
    exact Finset.sum_lt_sum (fun g _ => hmono g) ⟨g0,Finset.mem_univ _,hstrict⟩
  have hnorm : totalMass A/(q:ℝ)<totalMass K/(q:ℝ) :=
    div_lt_div_of_pos_right hsum (by exact_mod_cast NeZero.pos q)
  have hretain := receiver_retains_mass hKd
  have hbound := original_H_one hnew hd.le hdmax
  simp only [ZMod.card] at hretain
  rw [htrim,heq] at hnorm
  linarith

end Erdos361.A5Equality
