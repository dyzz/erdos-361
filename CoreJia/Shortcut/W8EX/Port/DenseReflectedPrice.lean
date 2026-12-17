module
-- W8EX port: verbatim copy of `CoreJia.DenseReflectedPrice` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DenseMassPrice
public import Shortcut.W8EX.Port.ReflectedPrefix

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Actual repeated two-grade prices and reflected positive-prefix bounds.
Every pair used below is a word in the unchanged original layer family. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.DenseReflectedPrice
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open PrefixPrice DenseMassPrice

variable {q ℓ : ℕ} [NeZero q]

theorem beta_lower_hole (X : Model q ℓ) {j : ℕ} (hj : j≤ℓ-1) :
    X.d-X.bottomMass≤beta X j := by
  have h := prefixMass_subset (fun g => X.valid.nested 0 j (Nat.zero_le _) hj g) X.d
  change prefixMass (X.layers j) X.d≤X.bottomMass at h
  dsimp only [beta]
  linarith

/-- Repeating each of two actual grades r times yields the common pair
price once the resulting 2r-letter word crosses TOP and time one. -/
theorem paired_deficit_bound (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {r i j : ℕ} (hr : 0<r) (hi : i≤ℓ-1) (hj : j≤ℓ-1)
    (hgrade : ℓ-1≤r*(i+j)) (hwide : 1≤2*(r:ℝ)*X.d)
    (hpi : 0<prefixMass (X.layers i) X.d)
    (hpj : 0<prefixMass (X.layers j) X.d) :
    budget X/(r:ℝ)≤beta X i+beta X j := by
  let w := List.replicate r i ++ List.replicate r j
  have hmem (k : ℕ) (hk : k∈w) : k=i ∨ k=j := by
    have hk' : k∈List.replicate r i ∨ k∈List.replicate r j := List.mem_append.mp hk
    rcases hk' with hk' | hk'
    · exact Or.inl (List.mem_replicate.mp hk').2
    · exact Or.inr (List.mem_replicate.mp hk').2
  have htop : ℓ-1≤w.sum := by
    dsimp only [w]
    simpa only [List.sum_append,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.mul_add]
      using hgrade
  have hlong : 1≤(w.length:ℝ)*X.d := by
    dsimp only [w]
    simp only [List.length_append,List.length_replicate,Nat.cast_add]
    nlinarith only [hwide]
  have hw := word_deficit_bound X hdense hconductor w
    (by intro k hk; rcases hmem k hk with rfl | rfl <;> assumption) htop
    (by intro k hk; rcases hmem k hk with rfl | rfl <;> assumption) hlong
  have he : (w.map (beta X)).sum=(r:ℝ)*(beta X i+beta X j) := by
    simp only [w,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
      nsmul_eq_mul]
    ring
  rw [he] at hw
  exact (div_le_iff₀ (by exact_mod_cast hr : (0:ℝ)<r)).mpr
    (by simpa only [mul_comm] using hw)

/-- In the quarter-to-third window, the complete positive prefix has
the same price as a small head. The large-head case uses actual four-letter
words and the exact reflected block, including a possible self-pair. -/
theorem full_prefix_price_of_half (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    (hlower : 1/4≤X.d) {h k : ℕ} (hh : 2*h=ℓ-1) (hk : k<h)
    (hpos : ∀ j, 1≤j → j≤k → 0<prefixMass (X.layers j) X.d) :
    (k:ℝ)*((k:ℝ)+1)*budget X/(2*((ℓ-1:ℕ):ℝ))≤prefixSum (beta X) k := by
  have hm : 0<ℓ-1 := by have := X.large; omega
  have hmr : (0:ℝ)<((ℓ-1:ℕ):ℝ) := by exact_mod_cast hm
  have hkw : k≤ℓ-1 := by omega
  have hwide : 1≤(5:ℝ)*X.d := by linarith
  by_cases hsmall : 4*k<ℓ-1
  · exact head_price X hdense hconductor hkw (n := 5) (by norm_num)
      (by simpa using hsmall) hwide hpos
  · let r := h-k-1
    have hrk : r<k := by dsimp only [r]; omega
    have hrh : r+k+1=h := by dsimp only [r]; omega
    have hrsmall : 4*r<ℓ-1 := by dsimp only [r]; omega
    have hhead := head_price X hdense hconductor (p := r) (n := 5)
      (by omega) (by norm_num) (by simpa using hrsmall) hwide
      (fun j hj hjr => hpos j hj (hjr.trans hrk.le))
    have hpair (j : ℕ) (hrj : r<j) (hjk : j≤k) :
        budget X/2≤beta X j+beta X (h-j) := by
      have hc : 1≤h-j ∧ h-j≤k := by omega
      have hp := paired_deficit_bound X hdense hconductor
        (r := 2) (i := j) (j := h-j) (by norm_num) (by omega) (by omega)
        (by omega) (by norm_num; linarith)
        (hpos j (by omega) hjk) (hpos (h-j) hc.1 hc.2)
      simpa only [Nat.cast_ofNat] using hp
    have htail := ReflectedPrefix.reflected_tail_price (beta X) hrk hrh hpair
    have hdiff : ((k-r:ℕ):ℝ)=(k:ℝ)-(r:ℝ) := Nat.cast_sub hrk.le
    rw [hdiff] at htail
    have hhalfR : 2*(h:ℝ)=((ℓ-1:ℕ):ℝ) := by exact_mod_cast hh
    have hrhR : (r:ℝ)+(k:ℝ)+1=(h:ℝ) := by exact_mod_cast hrh
    have hM : ((ℓ-1:ℕ):ℝ)=2*((r:ℝ)+(k:ℝ)+1) := by linarith
    have hden : (0:ℝ)<2*((ℓ-1:ℕ):ℝ) := by positivity
    apply (div_le_iff₀ hden).mpr
    have hhead' := (div_le_iff₀ hden).mp hhead
    have htail' := mul_le_mul_of_nonneg_left htail hden.le
    rw [hM] at hhead' htail' ⊢
    nlinarith only [hhead',htail']

/-- A general 2r-letter reflected estimate, with the integer ceiling
represented by its two exact multiplication inequalities. -/
theorem reflected_prefix_mass_bound (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {r h J : ℕ} (hr : 0<r) (hJh : J<h) (hJm : J≤ℓ-1)
    (hcapacity : r*(h-1)≤ℓ-1) (htop : ℓ-1≤r*h)
    (hwide : 1≤2*(r:ℝ)*X.d)
    (hthreshold : (1-(r:ℝ)*X.d)/((r:ℝ)+1)≤X.d-X.bottomMass)
    (hpos : ∀ j, 1≤j → j≤J → 0<prefixMass (X.layers j) X.d) :
    prefixSum (fun j => prefixMass (X.layers j) X.d) J≤
      ((ℓ-1:ℕ):ℝ)*X.d/(r:ℝ)-
        ((ℓ-1:ℕ):ℝ)*budget X/(2*(r:ℝ)^2) := by
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hbudget : budget X≤1 := by
    have hM : X.bottomMass≤X.d := prefixMass_le _ X.positive.le
    dsimp only [budget]
    linarith
  have hcap : ((h-1:ℕ):ℝ)≤((ℓ-1:ℕ):ℝ)/(r:ℝ) := by
    apply (le_div_iff₀ hrR).mpr
    have hc : (r:ℝ)*((h-1:ℕ):ℝ)≤((ℓ-1:ℕ):ℝ) := by exact_mod_cast hcapacity
    nlinarith only [hc]
  have hthr : budget X/(r:ℝ)≤X.d+(X.d-X.bottomMass) := by
    have ht := (div_le_iff₀ (show (0:ℝ)<(r:ℝ)+1 by positivity)).mp hthreshold
    apply (div_le_iff₀ hrR).mpr
    dsimp only [budget]
    nlinarith only [ht]
  have hroom : 0≤X.d-(budget X/(r:ℝ))/2 := by
    have hsmall : budget X/(r:ℝ)≤2*X.d := by
      apply (div_le_iff₀ hrR).mpr
      nlinarith only [hbudget,hwide]
    linarith
  have hpair (j : ℕ) (hj : 1≤j) (hjJ : j≤J) (hcJ : h-j≤J) :
      budget X/(r:ℝ)≤beta X j+beta X (h-j) := by
    have hc : 1≤h-j := by omega
    have hsum : j+(h-j)=h := by omega
    apply paired_deficit_bound X hdense hconductor hr (hjJ.trans hJm)
      (hcJ.trans hJm) (by simpa only [hsum] using htop) hwide
      (hpos j hj hjJ) (hpos (h-j) hc hcJ)
  have hp := ReflectedPrefix.reflected_prefix_deficit (beta X) hJh hcap
    (fun j _ hj => beta_lower_hole X (hj.trans hJm)) hpair hthr hroom
  have hleft : (∑ j ∈ Finset.range J, (X.d-beta X (j+1)))=
      prefixSum (fun j => prefixMass (X.layers j) X.d) J := by
    simp only [prefixSum,beta,sub_sub_cancel]
  rw [hleft] at hp
  have he : (((ℓ-1:ℕ):ℝ)/(r:ℝ))*(X.d-(budget X/(r:ℝ))/2)=
      ((ℓ-1:ℕ):ℝ)*X.d/(r:ℝ)-((ℓ-1:ℕ):ℝ)*budget X/(2*(r:ℝ)^2) := by ring
  rwa [he] at hp

/-- The half-rank cutoff is derived from actual repeated points. Thus the
whole positive head in the closed quarter-to-third window pays the price,
without a separate rank-cutoff premise. -/
theorem full_prefix_price (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    (hlower : 1/4≤X.d) (hupper : X.d≤1/3)
    {k : ℕ} (hkm : k≤ℓ-1)
    (hpos : ∀ j, 1≤j → j≤k → 0<prefixMass (X.layers j) X.d) :
    (k:ℝ)*((k:ℝ)+1)*budget X/(2*((ℓ-1:ℕ):ℝ))≤prefixSum (beta X) k := by
  obtain ⟨h,hh⟩ := X.prime.odd_of_ne_two (by have := X.large; omega)
  have he : 2*h=ℓ-1 := by omega
  have hk : k<h := by
    by_contra hn
    have hk0 : 1≤k := by have := X.large; omega
    have hz := DenseWordBudget.high_grade_mass_zero X hupper hdense hconductor
      hkm (by omega : ℓ-1≤2*k)
    have hp := hpos k hk0 le_rfl
    linarith
  exact full_prefix_price_of_half X hdense hconductor hlower he hk hpos

/-- The reflected price in original mass coordinates. -/
theorem full_prefix_mass_bound (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    (hlower : 1/4≤X.d) (hupper : X.d≤1/3)
    {k : ℕ} (hkm : k≤ℓ-1)
    (hpos : ∀ j, 1≤j → j≤k → 0<prefixMass (X.layers j) X.d) :
    X.bottomMass+prefixSum (fun i => prefixMass (X.layers i) X.d) k≤
      ((k:ℝ)+1)*X.d-(k:ℝ)*((k:ℝ)+1)/(2*((ℓ-1:ℕ):ℝ))+
        (X.d-X.bottomMass)*((k:ℝ)*((k:ℝ)+1)/(2*((ℓ-1:ℕ):ℝ))-1) := by
  have hp := full_prefix_price X hdense hconductor hlower hupper hkm hpos
  rw [prefix_beta] at hp
  dsimp only [budget] at hp
  have he : (k:ℝ)*((k:ℝ)+1)*(1-(X.d-X.bottomMass))/(2*((ℓ-1:ℕ):ℝ))=
      (k:ℝ)*((k:ℝ)+1)/(2*((ℓ-1:ℕ):ℝ))-
        (X.d-X.bottomMass)*((k:ℝ)*((k:ℝ)+1)/(2*((ℓ-1:ℕ):ℝ))) := by ring
  rw [he] at hp
  nlinarith

/-- The required rank cutoff for the large-deficit bound follows from
actual r-fold points throughout the closed window (r+1)d≤1. -/
theorem reflected_prefix_mass_bound_of_window (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {r h J : ℕ} (hr : 0<r) (hJm : J≤ℓ-1)
    (hcapacity : r*(h-1)≤ℓ-1) (htop : ℓ-1≤r*h)
    (hwide : 1≤2*(r:ℝ)*X.d) (hwindow : ((r:ℝ)+1)*X.d≤1)
    (hthreshold : (1-(r:ℝ)*X.d)/((r:ℝ)+1)≤X.d-X.bottomMass)
    (hpos : ∀ j, 1≤j → j≤J → 0<prefixMass (X.layers j) X.d) :
    prefixSum (fun j => prefixMass (X.layers j) X.d) J≤
      ((ℓ-1:ℕ):ℝ)*X.d/(r:ℝ)-
        ((ℓ-1:ℕ):ℝ)*budget X/(2*(r:ℝ)^2) := by
  have hJh : J<h := by
    by_contra hn
    have hhJ : h≤J := by omega
    have htopJ : ℓ-1≤r*J := htop.trans (Nat.mul_le_mul_left r hhJ)
    have hJ0 : 1≤J := by
      by_contra hn0
      have hJ : J=0 := by omega
      simp only [hJ,Nat.mul_zero] at htopJ
      have := X.large
      omega
    have hbarrier : (r:ℝ)*X.d≤1-2*(X.d-X.bottomMass) := by nlinarith
    have hz := DenseWordBudget.repeated_prefix_mass_zero X hconductor hJm htopJ hbarrier
    have hp := hpos J hJ0 le_rfl
    linarith
  exact reflected_prefix_mass_bound X hdense hconductor hr hJh hJm
    hcapacity htop hwide hthreshold hpos

end Shortcut.W8EX.CoreJia.DenseReflectedPrice

