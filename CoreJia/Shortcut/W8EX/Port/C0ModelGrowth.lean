module
-- W8EX port: verbatim copy of `CoreJia.C0ModelGrowth` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.ZeroTopSmallComplete
public import Shortcut.W8EX.Port.C0HingeNumerics
public import Shortcut.W8EX.Port.ClosedLayerCap
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Actual-model growth and endpoint bridges for C0.
The mesh, full-label ray, repeated empty prefixes and complementary-pair
bandwidth are all derived from the unchanged original layer families. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.C0ModelGrowth
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open DenseWordBudget DensePositivePrefix MiddlePrefix MiddleMixedPair
open RealFiniteGrowth SmallHoleBudget C0HingeNumerics

variable {q ℓ : ℕ} [NeZero q]

/-- A reciprocal window and its two genuine same-target ordinary prices.
At an exact reciprocal the next index is used; closed caps cover that endpoint. -/
theorem reciprocal_data (X : Model q ℓ)
    (hlower : 1/((ℓ-1:ℕ):ℝ) < X.d) (hupper : X.d < 1/4) :
    ∃ N : ℕ, 5 ≤ N ∧ N ≤ ℓ-1 ∧ 1 ≤ (N:ℝ)*X.d ∧
      ((N:ℝ)-1)*X.d ≤ 1 ∧ 1/((N:ℝ)*((N:ℝ)+1)) ≤ X.ordinary ∧
      X.d-1/(N:ℝ) ≤ X.ordinary := by
  let r : ℕ := Nat.floor (1/X.d)
  have hinv : (4:ℝ) ≤ 1/X.d := (le_div_iff₀ X.positive).mpr (by linarith)
  have hr : 4 ≤ r := Nat.le_floor hinv
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrf : (r:ℝ) ≤ 1/X.d := Nat.floor_le (one_div_nonneg.mpr X.positive.le)
  have hfr : 1/X.d < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hmd : (0:ℝ) < ((ℓ-1:ℕ):ℝ) := by
    exact_mod_cast (show 0 < ℓ-1 by have := X.large; omega)
  have hsmall := (div_lt_iff₀ hmd).mp hlower
  have hinvm : 1/X.d < ((ℓ-1:ℕ):ℝ) := (div_lt_iff₀ X.positive).mpr (by nlinarith)
  have hrm : r < ℓ-1 := by exact_mod_cast hrf.trans_lt hinvm
  have hlo : 1/((r:ℝ)+1) ≤ X.d := by
    apply (div_le_iff₀ (show 0 < (r:ℝ)+1 by positivity)).mpr
    have hh := (div_lt_iff₀ X.positive).mp hfr
    nlinarith only [hh]
  have hhi : X.d ≤ 1/(r:ℝ) := by
    apply (le_div_iff₀ hr0).mpr
    have hh := (le_div_iff₀ X.positive).mp hrf
    nlinarith only [hh]
  have hconst := OrdinaryBands.lower_reciprocal_band X.eta (r+1) (by omega)
    (show 1/((r+1:ℕ):ℝ) ≤ X.d by simpa using hlo)
  have hoff := OrdinaryBands.band_lower X.eta r (by omega)
    (a:=1/((r:ℝ)+1)) (b:=X.d) le_rfl hlo hhi le_rfl
  refine ⟨r+1,by omega,by omega,?_,?_,hconst,?_⟩
  · push_cast
    have hh := (div_lt_iff₀ X.positive).mp hfr
    nlinarith only [hh]
  · push_cast
    have hh := (le_div_iff₀ X.positive).mp hrf
    nlinarith only [hh]
  · simpa only [Nat.cast_add,Nat.cast_one,Model.ordinary] using hoff

/-- The proved H1 controls any uniform finite-hole budget on the original
mesh, hence produces the actual closed ray with its left endpoint. -/
theorem ray_of_uniform_holes (X : Model q ℓ)
    (hsparse : X.bottomMass ≤ X.d/2) (hpos : 0 < X.bottomMass)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤)
    {G : ℝ} (hholes : ∀ n : ℕ, finiteHoleSum X.d X.bottomMass n ≤ G) :
    ∀ g, Ici (2*G) ⊆ X.layers 0 g := by
  obtain ⟨ρ,hρ,hmesh⟩ := ZeroTopSmallComplete.actual_mesh_hinge X hsparse hpos hgen
  apply TotalHoleConductor.closed_ray_of_mesh_hole_bound (X.layers 0)
    (fun g => X.valid.closed 0 (Nat.zero_le _) g) ?_ hρ
    (fun n => (hmesh n).trans (hholes n))
  intro g h s t hs ht
  simpa using X.valid.additive 0 0 (Nat.zero_le _) (Nat.zero_le _) g h s t hs ht

/-- An actual r-fold empty-prefix conclusion bounds the positive head.
The proof first excludes every actual point, including atoms. -/
theorem height_lt_of_ray (X : Model q ℓ) {r : ℕ}
    (hray : ∀ g, Ici (1-(r:ℝ)*X.d) ⊆ X.layers 0 g) :
    r*positiveHeight X < ℓ-1 := by
  by_contra hn
  have hgrade : ℓ-1 ≤ r*positiveHeight X := le_of_not_gt hn
  have hJpos : 1 ≤ positiveHeight X := by
    by_contra hh
    have hz : positiveHeight X=0 := by omega
    rw [hz,Nat.mul_zero] at hgrade
    have := X.large
    omega
  have he := prefix_empty_of_top_empty X (height_le X) hgrade
    (T:=(r:ℝ)*X.d) (by
      intro g t _ ht htD
      have hh := top_time_gt_of_ray X hray htD
      linarith only [hh,ht]) le_rfl
  have hp := positive_below_height X hJpos le_rfl
  obtain ⟨g,t,ht,htd⟩ := FinitePrefix.actual_point_of_prefix_pos
    (X.layers (positiveHeight X)) hp
  have hz : t ∈ X.layers (positiveHeight X) g ∩ Icc 0 X.d := ⟨ht,htd⟩
  simp only [he g,Set.mem_empty_iff_false] at hz

/-- The full all-natural threshold bound becomes an actual repeated-word
rank restriction. No threshold or global-hole theorem is left assumed. -/
theorem height_lt_threshold (X : Model q ℓ)
    (hsparse : X.bottomMass ≤ X.d/2) (hpos : 0 < X.bottomMass)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤)
    {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    (hNd : 1 ≤ (N:ℝ)*X.d) (hprev : ((N:ℝ)-1)*X.d ≤ 1)
    (he : threshold N a X.d ≤ X.bottomMass) :
    (N-a)*positiveHeight X < ℓ-1 := by
  have hray := ray_of_uniform_holes X hsparse hpos hgen
    (fun n => finite_holes_threshold ha X.positive.le hNd hprev hpos.le he n)
  apply height_lt_of_ray X (r:=N-a)
  have heq : ((N-a:ℕ):ℝ)=(N:ℝ)-(a:ℝ) := Nat.cast_sub haN
  simpa only [heq,show (2:ℝ)*((1-((N:ℝ)-(a:ℝ))*X.d)/2)=
    1-((N:ℝ)-(a:ℝ))*X.d by ring] using hray

private theorem mass_le_interval (A : ZMod q → Set ℝ) {L R : ℝ} (hLR : L ≤ R)
    (hsub : ∀ g, A g ⊆ Icc L R) : mass A ≤ R-L := by
  have hrow (g : ZMod q) : (volume (A g)).toReal ≤ R-L := by
    have hh := ENNReal.toReal_mono
      (show volume (Icc L R) ≠ ⊤ by simp [Real.volume_Icc]) (measure_mono (hsub g))
    simpa only [Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hLR)] using hh
  unfold mass
  apply (div_le_iff₀
    (show (0:ℝ) < Fintype.card (ZMod q) by exact_mod_cast Fintype.card_pos)).mpr
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => hrow g)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using hs

/-- Every nonempty complementary pair lies in the same actual TOP strip.
Ordinary noncompact growth applies even when a source has only atoms. -/
theorem complementary_pair_of_ray (X : Model q ℓ) {c : ℝ}
    (hray : ∀ g, Ici c ⊆ X.layers 0 g) {i j : ℕ}
    (hi : i ≤ ℓ-1) (hj : j ≤ ℓ-1) (hgrade : ℓ-1 ≤ i+j)
    (hpi : 0 < prefixMass (X.layers i) X.d)
    (hpj : 0 < prefixMass (X.layers j) X.d) :
    prefixMass (X.layers i) X.d+prefixMass (X.layers j) X.d ≤ 2*X.d-1+c := by
  let A := sumset (prefixSource X i) (prefixSource X j)
  have hAtop : ∀ g z, z ∈ A g → z ∈ X.layers (ℓ-1) g := by
    intro g z hz
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    have ha := X.valid.additive i j hi hj h (g-h) s t hs.1 ht.1
    have hl : h+(g-h)=g := by abel
    simpa only [min_eq_right hgrade,hl] using ha
  have hAb : ∀ g, A g ⊆ Icc (1-c) (2*X.d) := by
    intro g z hz
    have hlo := top_time_gt_of_ray X hray (hAtop g z hz)
    obtain ⟨h,s,hs,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨hlo.le,by linarith only [hs.2.2,ht.2.2]⟩
  obtain ⟨g,s,hs,hsd⟩ := FinitePrefix.actual_point_of_prefix_pos (X.layers i) hpi
  obtain ⟨h,t,ht,htd⟩ := FinitePrefix.actual_point_of_prefix_pos (X.layers j) hpj
  have hmem : s+t ∈ A (g+h) :=
    Set.mem_iUnion.mpr ⟨g,s,⟨hs,hsd⟩,t,by simpa [prefixSource] using And.intro ht htd,rfl⟩
  have hLR : 1-c ≤ 2*X.d := (hAb (g+h) hmem).1.trans (hAb (g+h) hmem).2
  have hNC := compact_sumset_growth (prefixSource X i) (prefixSource X j)
    (prefix_compact X hi) (prefix_compact X hj)
    (fun _ _ hz => hz.2) (fun _ _ hz => hz.2) ⟨g,s,hs,hsd⟩ ⟨h,t,ht,htd⟩
  have hcap := mass_le_interval A hLR hAb
  have hmass : prefixMass (X.layers i) X.d+prefixMass (X.layers j) X.d ≤ mass A := hNC
  linarith only [hmass,hcap]

/-- Complete fifth-band complementary-pair input. The bottom mass and
the residual bandwidth are from the same original model throughout. -/
theorem fifth_pair_bound (X : Model q ℓ)
    (hsparse : X.bottomMass ≤ X.d/2)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤)
    (hd : X.d ≤ 1/4) (hprice : 2*X.ordinary ≤ X.bottomMass)
    (hbase : (1/30:ℝ) ≤ X.ordinary) (hoff : X.d-1/5 ≤ X.ordinary)
    (he : X.bottomMass ≤ threshold 5 3 X.d) {i j : ℕ}
    (hi : i ≤ ℓ-1) (hj : j ≤ ℓ-1) (hgrade : ℓ-1 ≤ i+j)
    (hpi : 0 < prefixMass (X.layers i) X.d)
    (hpj : 0 < prefixMass (X.layers j) X.d) :
    prefixMass (X.layers i) X.d+prefixMass (X.layers j) X.d ≤
      26*X.ordinary-12*X.bottomMass := by
  have hpos : 0 < X.bottomMass := by linarith only [hprice,hbase]
  have hfour : X.d ≤ 4*X.bottomMass := by linarith only [hd,hprice,hbase]
  have hthree : 3*X.bottomMass ≤ X.d := by
    norm_num [threshold] at he
    linarith only [he,hd]
  have hray := ray_of_uniform_holes X hsparse hpos hgen
    (fun n => fifth_three_holes hpos.le hfour hthree n)
  have hp := complementary_pair_of_ray X hray hi hj hgrade hpi hpj
  have hbudget := fifth_pair_price hbase hoff
  linarith only [hp,hbudget]

end Shortcut.W8EX.CoreJia.C0ModelGrowth

