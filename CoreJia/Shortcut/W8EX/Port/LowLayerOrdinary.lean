module
-- W8EX port: verbatim copy of `CoreJia.LowLayerOrdinary` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.Physical
public import Shortcut.W8EX.Port.PositiveCompactCompletion

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! A complete same-target ordinary construction for a low-layer prefix.
Short words cannot reach time 1; long words already reach the original TOP.
Positive compact truncation is only used in auxiliary objects. -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.LowLayerOrdinary
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open PositiveCompactCompletion

variable {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)

theorem words_mem_layer {i : ℕ} (hi : i ≤ ℓ - 1) {K : Set (ℝ × ZMod q)}
    (hK : ∀ p ∈ K, p.1 ∈ X.layers i p.2) {n : ℕ} {p : ℝ × ZMod q}
    (hp : p ∈ words K n) : p.1 ∈ X.layers (min (n*i) (ℓ-1)) p.2 := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := hp
    subst p
    simpa using X.valid.origin
  | succ n ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := hp
    have raw := X.valid.additive i (min (n*i) (ℓ-1)) hi (Nat.min_le_right _ _)
      u.2 v.2 u.1 v.1 (hK u hu) (ih hv)
    simpa only [Prod.fst_add, Prod.snd_add, Nat.add_comm i (min (n*i) (ℓ-1)),
      cap_add, Nat.succ_eq_add_one] using raw

theorem words_avoid_target {i r : ℕ} (hi : i ≤ ℓ-1) (hr : 1 ≤ r)
    (hgrade : ℓ-1 ≤ r*i) (htime : ((r-1 : ℕ) : ℝ)*X.d < 1)
    {K : Set (ℝ × ZMod q)}
    (hK : ∀ p ∈ K, p.1 ∈ X.layers i p.2) (hupper : ∀ p ∈ K, p.1 ≤ X.d) :
    ∀ n : ℕ, ((1 : ℝ),X.eta) ∉ words K n := by
  intro n hn
  by_cases hnr : n < r
  · have hu : (1 : ℝ) ≤ (n : ℝ)*X.d := words_upper hupper hn
    have hnr' : (n : ℝ) ≤ ((r-1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ r-1 by omega)
    have hm := mul_le_mul_of_nonneg_right hnr' X.positive.le
    linarith
  · have hcap : ℓ-1 ≤ n*i := hgrade.trans (Nat.mul_le_mul_right i (by omega))
    have hw := words_mem_layer X hi hK hn
    rw [min_eq_right hcap] at hw
    exact X.valid.avoids hw

theorem prefix_chop_loss {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (A : Q → Set ℝ) {d ε : ℝ} (hε : 0 < ε) :
    prefixMass A d ≤ prefixMass (fun g => A g ∩ Icc ε d) d + ε := by
  have hrow (g : Q) : intervalMass (A g) d ≤ intervalMass (A g ∩ Icc ε d) d + ε := by
    have hchop : (A g ∩ Icc ε d) ∩ Icc 0 d = A g ∩ Icc ε d := by
      apply Set.inter_eq_left.mpr
      rintro t ⟨_,hlo,hhi⟩
      exact ⟨hε.le.trans hlo,hhi⟩
    have hsub : A g ∩ Icc 0 d ⊆ (A g ∩ Icc ε d) ∪ Icc 0 ε := by
      rintro t ⟨ht,hlo,hhi⟩
      by_cases he : ε ≤ t
      · exact Or.inl ⟨ht,he,hhi⟩
      · exact Or.inr ⟨hlo,(le_of_not_ge he)⟩
    have hf : volume (A g ∩ Icc ε d) ≠ ⊤ := by
      rw [← hchop]
      exact (intervalMass_lt_top _ _).ne
    have hb : volume (Icc (0 : ℝ) ε) ≠ ⊤ := by simp [Real.volume_Icc]
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hb⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
    rw [ENNReal.toReal_add hf hb, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hε.le] at h
    simpa only [intervalMass,hchop] using h
  have hs := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset Q)) => hrow g)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  unfold prefixMass
  calc
    (∑ g : Q, intervalMass (A g) d)/(Fintype.card Q : ℝ)
        ≤ ((∑ g : Q, intervalMass (A g ∩ Icc ε d) d)+(Fintype.card Q : ℝ)*ε)/
          (Fintype.card Q : ℝ) := div_le_div_of_nonneg_right hs (card_pos' (Q := Q)).le
    _ = (∑ g : Q, intervalMass (A g ∩ Icc ε d) d)/(Fintype.card Q : ℝ)+ε := by
      field_simp [ne_of_gt (card_pos' (Q := Q))]

/-- The low-layer bound constructs legal closed ordinary objects at the
original group, target, cutoff and denominator; no paper interface is assumed. -/
theorem layer_mass_le_ordinary {i r : ℕ} (hi : i ≤ ℓ-1) (hr : 1 ≤ r)
    (hgrade : ℓ-1 ≤ r*i) (htime : ((r-1 : ℕ) : ℝ)*X.d < 1) :
    prefixMass (X.layers i) X.d ≤ X.ordinary := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let A : ZMod q → Set ℝ := fun g => X.layers i g ∩ Icc ε X.d
  let K : Set (ℝ × ZMod q) := {p | p.1 ∈ A p.2}
  have hKrep : K = ⋃ g : ZMod q, (fun t : ℝ => (t,g)) '' A g := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iUnion.mpr ⟨p.2, p.1, hp, rfl⟩
    · intro hp
      obtain ⟨g,t,ht,hp⟩ := Set.mem_iUnion.mp hp
      rw [← hp]
      exact ht
  have hKc : IsCompact K := by
    rw [hKrep]
    exact isCompact_iUnion fun g =>
      (isCompact_Icc.inter_left (X.valid.closed i hi g)).image (continuous_id.prodMk continuous_const)
  have hKpos : ∀ p ∈ K, ε ≤ p.1 := fun p hp => hp.2.1
  have hKlayer : ∀ p ∈ K, p.1 ∈ X.layers i p.2 := fun p hp => hp.1
  have hKupper : ∀ p ∈ K, p.1 ≤ X.d := fun p hp => hp.2.2
  obtain ⟨C,hCc,hKC,hC0,hCn,hCa,hCz⟩ :=
    exists_closed_completion_of_words_avoid hKc hε hKpos
      (show (((1 : ℝ),X.eta) : ℝ × ZMod q).1 < 2 by norm_num)
      (words_avoid_target X hi hr hgrade htime hKlayer hKupper)
  let Ω : ZMod q → Set ℝ := fun g => {t | (t,g) ∈ C}
  have hΩ : TargetAdmissible Ω X.eta := by
    refine ⟨?_,?_,hC0,?_,hCz⟩
    · intro g t ht
      exact hCn (t,g) ht
    · intro g
      exact hCc.preimage (continuous_id.prodMk continuous_const)
    · intro g h s t hs ht
      exact hCa (s,g) hs (t,h) ht
  have hpay : prefixMass A X.d ≤ X.ordinary := by
    apply (prefixMass_subset (A := A) (B := Ω) (fun g t ht => hKC ht) X.d).trans
    exact le_csSup (ordinaryValues_bdd X.eta X.positive.le) (Or.inr ⟨Ω,hΩ,rfl⟩)
  have hloss : prefixMass (X.layers i) X.d ≤ prefixMass A X.d + ε :=
    prefix_chop_loss (X.layers i) hε
  linarith only [hloss,hpay]

theorem small_window_layer_bound
    (hsmall : X.d ≤ 1 / ((ℓ-1 : ℕ) : ℝ)) {i : ℕ}
    (hi0 : 0 < i) (hi : i ≤ ℓ-1) : prefixMass (X.layers i) X.d ≤ X.ordinary := by
  have hm : 0 < ℓ-1 := by have := X.large; omega
  have hmr : (0 : ℝ) < ((ℓ-1 : ℕ) : ℝ) := by exact_mod_cast hm
  have hd : X.d * ((ℓ-1 : ℕ) : ℝ) ≤ 1 := (le_div_iff₀ hmr).mp hsmall
  apply layer_mass_le_ordinary X hi (r := ℓ-1) (by omega)
    (Nat.le_mul_of_pos_right _ hi0)
  have hlt : (((ℓ-1)-1 : ℕ) : ℝ) < ((ℓ-1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_lt hm (by omega : 0 < 1))
  have hmul := mul_lt_mul_of_pos_right hlt X.positive
  nlinarith


/-- The whole zero-TOP small-window frame branch, with no rank output
assumed: all the middle-layer ordinary estimates are constructed above. -/
theorem paid_of_small_zero_top_frame
    (hsmall : X.d ≤ 1 / ((ℓ-1 : ℕ) : ℝ)) (htop : X.topMass = 0)
    (hbottom : X.bottomMass ≤ 2*X.ordinary) : X.Paid := by
  have hmid : (∑ i ∈ Finset.range (ℓ-2), prefixMass (X.layers (i+1)) X.d)
      ≤ ((ℓ-2 : ℕ) : ℝ)*X.ordinary := by
    have h := Finset.sum_le_sum (s := Finset.range (ℓ-2))
      (g := fun _ : ℕ => X.ordinary) (fun i hi =>
        small_window_layer_bound X hsmall (by omega : 0 < i+1)
          (by have := Finset.mem_range.mp hi; have := X.large; omega))
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
  have he : ℓ-1 = (ℓ-2)+1 := by have := X.large; omega
  have hsum : (∑ i ∈ Finset.range (ℓ-1+1), prefixMass (X.layers i) X.d)
      ≤ (ℓ : ℝ)*X.ordinary := by
    rw [Finset.sum_range_succ, show prefixMass (X.layers (ℓ-1)) X.d = 0 from htop,
      add_zero, he, Finset.sum_range_succ']
    have hcast : ((ℓ-2 : ℕ) : ℝ)+2 = (ℓ : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (show 2 ≤ ℓ by have := X.large; omega))
    change (∑ i ∈ Finset.range (ℓ-2), prefixMass (X.layers (i+1)) X.d)+X.bottomMass
      ≤ (ℓ : ℝ)*X.ordinary
    rw [← hcast]
    nlinarith only [hmid,hbottom]
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by have := X.large; omega)
  have hscore : X.score X.d ≤ X.ordinary := by
    unfold score layerMass
    have he' : ℓ-1+1 = ℓ := by have := X.large; omega
    rw [he'] at hsum ⊢
    exact (div_le_iff₀ hℓ).mpr (by simpa only [mul_comm] using hsum)
  exact hscore.trans (le_max_right _ _)

end Shortcut.W8EX.CoreJia.LowLayerOrdinary

