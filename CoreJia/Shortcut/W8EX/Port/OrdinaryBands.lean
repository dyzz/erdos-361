module
-- W8EX port: verbatim copy of `CoreJia.OrdinaryBands` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.Basic
public import Shortcut.W8EX.Port.PositiveCompactCompletion

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Genuine ordinary lower bounds on the original finite group and target.
The bands are put into one actual closed additive completion. Closed limiting
endpoints are handled by the original supremum, never by adding the target. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators Pointwise
namespace Shortcut.W8EX.CoreJia.OrdinaryBands
open _root_.CoreJia
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open PositiveCompactCompletion

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem ordinary_nonneg (η : Q) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ ordinarySup η d :=
  le_csSup (ordinaryValues_bdd η hd) (Or.inl rfl)

theorem prefix_band_mass {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    prefixMass (fun _ : Q => Icc a b) d = b-a := by
  exact by have hi : Icc a b ∩ Icc (0 : ℝ) d = Icc a b :=
             inter_eq_left.mpr (Icc_subset_Icc ha hbd)
           have hc : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
           simp only [prefixMass,intervalMass,hi,Real.volume_Icc,
             ENNReal.toReal_ofReal (sub_nonneg.mpr hab),Finset.sum_const,
             Finset.card_univ,nsmul_eq_mul]
           field_simp

/-- All short words lie below time one, all long words above it. This
produces a single globally closed ordinary object containing the whole band. -/
theorem strict_band_completion (η : Q) (r : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hshort : (r : ℝ)*b < 1)
    (hlong : 1 < ((r : ℝ)+1)*a) :
    ∃ Ω : Q → Set ℝ, TargetAdmissible Ω η ∧ ∀ g, Icc a b ⊆ Ω g := by
  classical
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  let K : Set (ℝ × Q) := {p | p.1 ∈ Icc a b}
  have hKrep : K = ⋃ g : Q, (fun t : ℝ => (t,g)) '' Icc a b := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iUnion.mpr ⟨p.2,p.1,hp,rfl⟩
    · intro hp
      obtain ⟨g,t,ht,rfl⟩ := Set.mem_iUnion.mp hp
      exact ht
  have hKc : IsCompact K := by
    rw [hKrep]
    exact isCompact_iUnion fun _g =>
      isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hKlo : ∀ p ∈ K, a ≤ p.1 := fun _ hp => hp.1
  have hKhi : ∀ p ∈ K, p.1 ≤ b := fun _ hp => hp.2
  have hwords : ∀ n : ℕ, ((1 : ℝ),η) ∉ words K n := by
    intro n hn
    by_cases hnr : n ≤ r
    · have hu := words_upper hKhi hn
      have hnr' : (n : ℝ) ≤ r := by exact_mod_cast hnr
      have hm := mul_le_mul_of_nonneg_right hnr' (ha.le.trans hab)
      change (1 : ℝ) ≤ (n : ℝ)*b at hu
      linarith
    · have hl := words_lower hKlo hn
      have hnr' : (r : ℝ)+1 ≤ n := by
        exact_mod_cast (show r+1 ≤ n by omega)
      have hm := mul_le_mul_of_nonneg_right hnr' ha.le
      change (n : ℝ)*a ≤ (1 : ℝ) at hl
      linarith
  obtain ⟨C,hCc,hKC,hC0,hCn,hCa,hCz⟩ :=
    exists_closed_completion_of_words_avoid hKc ha hKlo
      (show (((1 : ℝ),η) : ℝ × Q).1 < 2 by norm_num) hwords
  let Ω : Q → Set ℝ := fun g => {t | (t,g) ∈ C}
  refine ⟨Ω,?_,?_⟩
  · refine ⟨?_,?_,hC0,?_,hCz⟩
    · exact fun g t ht => hCn (t,g) ht
    · exact fun _g => hCc.preimage (continuous_id.prodMk continuous_const)
    · exact fun g h s t hs ht => hCa (s,g) hs (t,h) ht
  · exact fun _g _t ht => hKC ht

/-- Any closed band between two consecutive reciprocal endpoints supplies
its length as a lower bound for the SAME original ordinary supremum. -/
theorem band_lower (η : Q) (r : ℕ) (hr : 1 ≤ r) {a b d : ℝ}
    (ha : 1/((r : ℝ)+1) ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1/(r : ℝ)) (hbd : b ≤ d) : b-a ≤ ordinarySup η d := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (0 : ℝ) < (r : ℝ)+1 := by positivity
  have ha0 : 0 < a := (one_div_pos.mpr hr1).trans_le ha
  have hd0 : 0 ≤ d := (ha0.le.trans hab).trans hbd
  by_cases hablt : a < b
  · apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := min (ε/4) ((b-a)/4)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδε : δ ≤ ε/4 := min_le_left _ _
    have hδw : δ ≤ (b-a)/4 := min_le_right _ _
    have hshort : (r : ℝ)*(b-δ) < 1 := by
      have hh := (le_div_iff₀ hr0).mp hb
      have hp := mul_pos hr0 hδ
      nlinarith only [hh,hp]
    have hlong : 1 < ((r : ℝ)+1)*(a+δ) := by
      have hh := (div_le_iff₀ hr1).mp ha
      have hp := mul_pos hr1 hδ
      nlinarith only [hh,hp]
    obtain ⟨Ω,hΩ,hband⟩ := strict_band_completion η r
      (show 0 < a+δ by linarith) (show a+δ ≤ b-δ by linarith) hshort hlong
    have hlo := prefixMass_subset (A := fun _ : Q => Icc (a+δ) (b-δ))
      (B := Ω) hband d
    rw [prefix_band_mass (by linarith) (by linarith) (by linarith)] at hlo
    have hu : prefixMass Ω d ≤ ordinarySup η d :=
      le_csSup (ordinaryValues_bdd η hd0) (Or.inr ⟨Ω,hΩ,rfl⟩)
    linarith
  · have he : b=a := le_antisymm (le_of_not_gt hablt) hab
    rw [he,sub_self]
    exact ordinary_nonneg η hd0

theorem lower_twentieth (η : Q) {d : ℝ} (hd : 1 / 4 ≤ d) :
    (1/20 : ℝ) ≤ ordinarySup η d := by
  have h := band_lower η 4 (by omega) (a := (1/5 : ℝ)) (b := 1/4)
    (by norm_num) (by norm_num) (by norm_num) hd
  norm_num at h
  exact h

theorem lower_thirtieth (η : Q) {d : ℝ} (hd : 1 / 5 ≤ d) :
    (1/30 : ℝ) ≤ ordinarySup η d := by
  have h := band_lower η 5 (by omega) (a := (1/6 : ℝ)) (b := 1/5)
    (by norm_num) (by norm_num) (by norm_num) hd
  norm_num at h
  exact h

/-- A complete reciprocal band, at every natural index. -/
theorem lower_reciprocal_band (η : Q) (r : ℕ) (hr : 1 ≤ r)
    {d : ℝ} (hd : 1/(r : ℝ) ≤ d) :
    1/((r : ℝ)*((r : ℝ)+1)) ≤ ordinarySup η d := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (0 : ℝ) < (r : ℝ)+1 := by positivity
  have hab : 1/((r : ℝ)+1) ≤ 1/(r : ℝ) :=
    one_div_le_one_div_of_le hr0 (by linarith)
  have h := band_lower η r hr (a := 1/((r : ℝ)+1)) (b := 1/(r : ℝ))
    le_rfl hab le_rfl hd
  have he : 1/(r : ℝ)-1/((r : ℝ)+1) = 1/((r : ℝ)*((r : ℝ)+1)) := by
    field_simp
    ring
  rwa [he] at h

theorem lower_quarter_offset (η : Q) {d : ℝ} (hd : 1 / 4 ≤ d) (hd' : d ≤ 1 / 3) :
    d-1/4 ≤ ordinarySup η d :=
  band_lower η 3 (by omega) (by norm_num) hd (by simpa using hd') le_rfl

theorem lower_fifth_offset (η : Q) {d : ℝ} (hd : 1 / 5 ≤ d) (hd' : d ≤ 1 / 4) :
    d-1/5 ≤ ordinarySup η d :=
  band_lower η 4 (by omega) (by norm_num) hd (by simpa using hd') le_rfl

theorem prefix_two_bands_mass {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hsep : b < 2*a) (hbd : 2*b ≤ d) :
    prefixMass (fun _ : Q => Icc a b ∪ Icc (2*a) (2*b)) d = 3*(b-a) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hi : (Icc a b ∪ Icc (2*a) (2*b)) ∩ Icc (0 : ℝ) d =
      Icc a b ∪ Icc (2*a) (2*b) := by
    apply inter_eq_left.mpr
    apply union_subset
    · exact Icc_subset_Icc ha (by linarith)
    · exact Icc_subset_Icc (by linarith) hbd
  have hdis : Disjoint (Icc a b) (Icc (2*a) (2*b)) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    linarith [ht.2,ht'.1]
  have hm : intervalMass (Icc a b ∪ Icc (2*a) (2*b)) d = 3*(b-a) := by
    rw [intervalMass,hi,measure_union hdis measurableSet_Icc,
      ENNReal.toReal_add (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]),
      Real.volume_Icc,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      ENNReal.toReal_ofReal (show 0 ≤ 2*b-2*a by linarith)]
    ring
  have hc : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [prefixMass,hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

/-- Both contributing bands belong to ONE ordinary completion generated by
the first band. Their masses are not taken from two different supremizers. -/
theorem lower_two_seventh_bands (η : Q) {d : ℝ} (hd : 2/7 ≤ d) :
    (3/56 : ℝ) ≤ ordinarySup η d := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := min (ε/12) (1/448)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε/12 := min_le_left _ _
  have hδw : δ ≤ 1/448 := min_le_right _ _
  let a : ℝ := 1/8+δ
  let b : ℝ := 1/7-δ
  obtain ⟨Ω,hΩ,hband⟩ := strict_band_completion η 7
    (a := a) (b := b) (by dsimp [a]; linarith) (by dsimp [a,b]; linarith)
    (by norm_num; dsimp [b]; linarith) (by norm_num; dsimp [a]; linarith)
  have htwo (g : Q) : Icc (2*a) (2*b) ⊆ Ω g := by
    intro t ht
    have hhalf : t/2 ∈ Icc a b := by constructor <;> linarith [ht.1,ht.2]
    have h := hΩ.additive 0 g (t/2) (t/2) (hband 0 hhalf) (hband g hhalf)
    simpa only [zero_add,add_halves] using h
  have hlo := prefixMass_subset
    (A := fun _ : Q => Icc a b ∪ Icc (2*a) (2*b)) (B := Ω)
    (fun g _ ht => ht.elim (fun h => hband g h) (fun h => htwo g h)) d
  rw [prefix_two_bands_mass (by dsimp [a]; linarith)
    (by dsimp [a,b]; linarith) (by dsimp [a,b]; linarith)
    (by dsimp [b]; linarith)] at hlo
  have hu : prefixMass Ω d ≤ ordinarySup η d :=
    le_csSup (ordinaryValues_bdd η (by linarith)) (Or.inr ⟨Ω,hΩ,rfl⟩)
  dsimp [a,b] at hlo
  linarith

end Shortcut.W8EX.CoreJia.OrdinaryBands

