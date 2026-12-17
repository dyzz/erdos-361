module
public import Shortcut.W8LOW.Low.WinQuot
public import Shortcut.W8LOW.Low.Union

@[expose] public section


/-! # W8LOW: window versus support (the window bounds of prop:cj-unirec, cardinality form)

For a subgroup `H` with index `I` let `r_H(t)` be the number of `H`-classes met by `A(t)` (so `R_H(t) = r_H(t)/I`).
* `wq_le_cls`: `w(t) ≤ r_H(t)/I` (each class window is at most `a/I`);
* `wq_le_cls_half`: if no `H`-class is half-full (up to `d`) and `0 < t ≤ d`, `w(t) ≤ r_H(t)/(2I)`;
* `window_list`: if `t_i ≥ 0`, `Σt_i ≤ 1+a`, `Σ w(t_i) > 1`, some `H ∋ σ`, `H ∌ ν` has
  `Σ_i r_H(t_i) + 2 ≤ I + k` (from `winquot_d`); `window_rep`, `window_pair`: `k` equal times / two times with
  multiplicities (the `f_j(I)` / `Z_I` bounds before the parity refinement). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- the `H`-classes met by `A` -/
def img (A : Finset Q) (H : AddSubgroup Q) : Finset (Q ⧸ H) := A.image (↑)

/-- the `H`-classes met by `A(t)` -/
def cls (Ω : Q → Set ℝ) (t : ℝ) (H : AddSubgroup Q) : Finset (Q ⧸ H) := img (At Ω t) H

variable {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}

theorem str_le_index (H : AddSubgroup Q) (y : Q ⧸ H) (t : ℝ) (ha : 0 ≤ a) :
    (H.index : ℝ) * str Ω a H y t ≤ a := by
  unfold str
  apply index_avg_le
  intro g _
  calc (volume (win Ω a t g)).toReal ≤ (volume (Ioc (t - a) t)).toReal :=
        ENNReal.toReal_mono measure_Ioc_lt_top.ne (measure_mono inter_subset_right)
    _ = a := by rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring

theorem str_eq_zero_of_not_cls (hΩ : TargetAdmissible Ω ν) {H : AddSubgroup Q} {y : Q ⧸ H} {t : ℝ}
    (hy : y ∉ cls Ω t H) : str Ω a H y t = 0 := by
  unfold str
  rw [div_eq_zero_iff]; left
  apply Finset.sum_eq_zero
  intro g hg
  rw [mem_lab] at hg
  have hgA : g ∉ At Ω t := fun h => hy (by unfold cls img; exact Finset.mem_image.2 ⟨g, h, hg⟩)
  have hemp : win Ω a t g = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hx1, hx2⟩
    exact hgA (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, hΩ.nonnegative _ _ hx, hx2⟩)
  rw [hemp]; simp

theorem wq_eq (H : AddSubgroup Q) (t : ℝ) : wq Ω a t = (∑ y : Q ⧸ H, str Ω a H y t) / a := by
  unfold wq str
  rw [← Finset.sum_div, sum_classes Finset.univ (fun g => (volume (win Ω a t g)).toReal)]
  have : Finset.univ.filter (fun g : Q => (g : Q ⧸ H) ∈ (Finset.univ : Finset (Q ⧸ H))) = Finset.univ := by
    ext g; simp
  rw [this, div_div]

theorem wq_le_cls (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (H : AddSubgroup Q) (t : ℝ) :
    wq Ω a t ≤ (cls Ω t H).card / H.index := by
  have hI : (0 : ℝ) < H.index := index_pos H
  rw [wq_eq H, div_le_div_iff₀ ha hI]
  rw [← Finset.sum_subset (Finset.subset_univ (cls Ω t H)) (fun y _ hy => str_eq_zero_of_not_cls hΩ hy)]
  rw [Finset.sum_mul]
  calc ∑ y ∈ cls Ω t H, str Ω a H y t * H.index ≤ ∑ _y ∈ cls Ω t H, a :=
        Finset.sum_le_sum fun y _ => by rw [mul_comm]; exact str_le_index H y t ha.le
    _ = (cls Ω t H).card * a := by rw [Finset.sum_const, nsmul_eq_mul]

theorem wq_le_cls_half (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (H : AddSubgroup Q) {t d : ℝ}
    (ht : 0 < t) (htd : t ≤ d) (hnh : ∀ y, ¬ HalfFull Ω a d H y) :
    wq Ω a t ≤ (cls Ω t H).card / (2 * H.index) := by
  have hI : (0 : ℝ) < H.index := index_pos H
  rw [wq_eq H, div_le_div_iff₀ ha (by positivity)]
  rw [← Finset.sum_subset (Finset.subset_univ (cls Ω t H)) (fun y _ hy => str_eq_zero_of_not_cls hΩ hy)]
  rw [Finset.sum_mul]
  calc ∑ y ∈ cls Ω t H, str Ω a H y t * (2 * H.index) ≤ ∑ _y ∈ cls Ω t H, a := by
        apply Finset.sum_le_sum
        intro y _
        have h := hnh y
        unfold HalfFull at h
        push Not at h
        have := h t ht htd
        rw [le_div_iff₀ (by positivity)] at this
        linarith
    _ = (cls Ω t H).card * a := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `|A + H| = r·|H|` -/
theorem card_add_subgroup (A : Finset Q) (H : AddSubgroup Q) :
    (A + (H : Set Q).toFinset).card = (img A H).card * Nat.card H := by
  have hset : A + (H : Set Q).toFinset =
      Finset.univ.filter (fun g : Q => (g : Q ⧸ H) ∈ img A H) := by
    ext g
    simp only [img, Finset.mem_add, Set.mem_toFinset, SetLike.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, h, hh, rfl⟩
      exact ⟨x, hx, QuotientAddGroup.eq.2 (by simpa using hh)⟩
    · rintro ⟨x, hx, hxg⟩
      refine ⟨x, hx, -x + g, QuotientAddGroup.eq.1 hxg, by abel⟩
  rw [hset]
  have := sum_classes (img A H) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_lab] at this
  exact_mod_cast this.symm

/-- **window lemma, cardinality form**: `t_i ≥ 0`, `Σ t_i ≤ 1 + a`, `Σ w(t_i) > 1` ⇒ some `H ∋ σ`, `H ∌ ν`
with `Σ_i r_H(t_i) + 2 ≤ [Q:H] + k` -/
theorem window_list_av (hΩ : TargetAdmissible Ω ν) (ts : List ℝ)
    (hts : ∀ t ∈ ts, 0 ≤ t) (hνS : ν ∉ (ts.map (At Ω)).sum + cyc σ) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      (ts.map fun t => (cls Ω t H).card).sum + 2 ≤ H.index + ts.length := by
  obtain ⟨hσJ, hνJ, hcard⟩ := winquot_card hΩ ts hts hνS
  set S := (ts.map (At Ω)).sum + cyc σ
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hσJ
  set H : AddSubgroup Q := AddAction.stabilizer Q (S : Set Q)
  have hJ : S.addStab = (H : Set Q).toFinset := by
    apply Finset.coe_injective
    rw [Finset.coe_addStab hSne, Set.coe_toFinset]
  rw [hJ] at hσJ hνJ hcard
  simp only [Set.mem_toFinset, SetLike.mem_coe] at hσJ hνJ
  refine ⟨H, hσJ, hνJ, ?_⟩
  have hJc : ((H : Set Q).toFinset).card = Nat.card H := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl
  have hQ : Fintype.card Q = H.index * Nat.card H := by
    rw [← Nat.card_eq_fintype_card, H.index_mul_card]
  simp_rw [card_add_subgroup, hJc] at hcard
  rw [hQ] at hcard
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [List.sum_map_mul_right] at hcard
  have : ((ts.map fun t => (cls Ω t H).card).sum + 2) * Nat.card H ≤ (H.index + ts.length) * Nat.card H := by
    simp only [cls]; rw [add_mul, add_mul]; linarith
  exact Nat.le_of_mul_le_mul_right this hpos

theorem window_list (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) (ts : List ℝ)
    (hts : ∀ t ∈ ts, 0 ≤ t) (hsum : ts.sum ≤ 1 + a) (hw : 1 < (ts.map (wq Ω a)).sum) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      (ts.map fun t => (cls Ω t H).card).sum + 2 ≤ H.index + ts.length :=
  window_list_av hΩ ts hts (winquot_d_avoid hΩ ha hσ ts hsum hw)

/-- `k` copies of one time: `k·r_H(t) + 2 ≤ I + k` -/
theorem window_rep (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hkt : k * t ≤ 1 + a) (hw : 1 < k * wq Ω a t) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ k * (cls Ω t H).card + 2 ≤ H.index + k := by
  obtain ⟨H, h1, h2, h3⟩ := window_list hΩ ha hσ (List.replicate k t)
    (fun s hs => (List.eq_of_mem_replicate hs) ▸ ht) (by simpa using hkt) (by simpa using hw)
  exact ⟨H, h1, h2, by simpa using h3⟩

/-- two times with multiplicities `m, n`: `m·r_H(t) + n·r_H(s) + 2 ≤ I + m + n` -/
theorem window_pair (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {m n : ℕ} {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hkt : m * t + n * s ≤ 1 + a) (hw : 1 < m * wq Ω a t + n * wq Ω a s) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      m * (cls Ω t H).card + n * (cls Ω s H).card + 2 ≤ H.index + m + n := by
  obtain ⟨H, h1, h2, h3⟩ := window_list hΩ ha hσ (List.replicate m t ++ List.replicate n s)
    (fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact (List.eq_of_mem_replicate h) ▸ ht
      · exact (List.eq_of_mem_replicate h) ▸ hs)
    (by simpa using hkt) (by simpa using hw)
  refine ⟨H, h1, h2, ?_⟩
  simp at h3
  linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.wq_le_cls_half
#print axioms Shortcut.W8LOW.Low.window_list_av
#print axioms Shortcut.W8LOW.Low.window_list
#print axioms Shortcut.W8LOW.Low.window_pair
