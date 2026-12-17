module
public import Shortcut.W8LOW.Low.PrefixRank
public import Shortcut.W8LOW.Low.WindowPj

@[expose] public section


/-! # W8LOW: bridges between the class layer and the window notation of prop:cj-unirec

* `actSet_eq_cls`: active classes by `v` = classes met by `A(v)`;
* `sum_sc_eq`: `Σ_y sc_H(y;v) = F(v) = μ(Ω;v)` (`prefixMass`);
* `halfFull_mono`: half-full up to `v` ⇒ half-full up to `d ≥ v`;
* `prefix_rank_F`: lem:cj-prefix-rank in window notation, with minimality stated at `d`:
  `2F(v)/v - (1-2a/v)^+/I ≤ r_J(v)/[G:J]`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}

theorem actSet_eq_cls (hΩ : TargetAdmissible Ω ν) (H : AddSubgroup Q) (v : ℝ) :
    actSet Ω v H = cls Ω v H := by
  ext y
  rw [mem_actSet]
  unfold cls
  rw [mem_img]
  constructor
  · rintro ⟨g, hg, e, he, hev⟩
    exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, e, he, hΩ.nonnegative _ _ he, hev⟩, (mem_lab.1 hg)⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨e, he, -, hev⟩ := (Finset.mem_filter.1 hg).2
    exact ⟨g, mem_lab.2 rfl, e, he, hev⟩

theorem sum_sc_eq (H : AddSubgroup Q) (v : ℝ) : ∑ y : Q ⧸ H, sc Ω H y v = prefixMass Ω v := by
  unfold sc prefixMass intervalMass
  rw [← Finset.sum_div, sum_classes Finset.univ (fun g => (volume (Ω g ∩ Icc 0 v)).toReal)]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext g; simp

theorem halfFull_mono {H : AddSubgroup Q} {y : Q ⧸ H} {v d : ℝ} (hvd : v ≤ d) (h : HalfFull Ω a v H y) :
    HalfFull Ω a d H y := by
  obtain ⟨s, hs0, hsv, hlt⟩ := h
  exact ⟨s, hs0, hsv.trans hvd, hlt⟩

/-- **lem:cj-prefix-rank**, window notation, minimality at `d` -/
theorem prefix_rank_F (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {v d : ℝ} (hv : 0 < v) (hvd : v ≤ d) (h3 : 3 * v ≤ 1 + 2 * a)
    {H : AddSubgroup Q} (hσJ : σ ∈ H) (hνJ : ν ∉ H) (I : ℕ) (hI1 : 1 ≤ I)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < I → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k) :
    2 * prefixMass Ω v / v - max 0 (1 - 2 * a / v) / I ≤ (cls Ω v H).card / (H.index : ℝ) := by
  have := prefix_rank hΩ ha hσ hleast hv h3 hσJ hνJ I hI1
    (fun K hHK hνK hKI k hk => hmin K (hHK hσJ) hνK hKI k (halfFull_mono hvd hk))
  rwa [sum_sc_eq, actSet_eq_cls hΩ] at this

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.prefix_rank_F
