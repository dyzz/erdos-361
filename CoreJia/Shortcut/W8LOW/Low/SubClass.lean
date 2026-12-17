module
public import Shortcut.W8LOW.Low.Select
public import Shortcut.W8LOW.Low.Slope

@[expose] public section

-- Shortcut.W8LOW.Low.SelAvoid
section
/-! # W8LOW: the two avoidance inputs of the selection (prop:cj-lowcut)

* `avoid_half` (case A): `ν ∉ 2Z̃ + kA(d) + H`, `Z̃` = labels of half-full `H`-classes, if `(k+2)d ≤ 1`
  (lem:cj-d23-classrows (g));
* `avoid_fam` (case B): `FamAvoid Ω σ ν k d` ⇒ `ν ∉ 2{0} + kA(d) + ⟨σ⟩`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset Erdos361.Final

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- labels of half-full `H`-classes -/
noncomputable def halfL (Ω : Q → Set ℝ) (a d : ℝ) (H : AddSubgroup Q) : Finset Q :=
  univ.filter fun g => HalfFull Ω a d H (g : Q ⧸ H)

theorem active_of_At {H : AddSubgroup Q} {g : Q} (hg : g ∈ At Ω d) : Active Ω d H (g : Q ⧸ H) := by
  unfold At at hg
  obtain ⟨e, he, he0, hed⟩ := (mem_filter.1 hg).2
  exact ⟨g, mem_lab.2 rfl, e, he, hed⟩

theorem avoid_half (C : Clock Ω ν σ a d) {H : AddSubgroup Q} (hσH : σ ∈ H) {k : ℕ}
    (hkd : ((k : ℝ) + 2) * d ≤ 1) : ν ∉ selS Ω d H (halfL Ω a d H) k := by
  intro hν
  have hd : 0 ≤ d := C.ha.le.trans C.had
  unfold selS at hν
  obtain ⟨u, hu, h, hh, rfl⟩ := mem_add.1 hν
  obtain ⟨zz, hzz, x, hx, rfl⟩ := mem_add.1 hu
  rw [two_nsmul] at hzz
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_add.1 hzz
  obtain ⟨l, hl, hlA, rfl⟩ := mem_nsmul_list _ k hx
  simp only [halfL, mem_filter, mem_univ, true_and] at hz hw
  simp only [subF, mem_filter, mem_univ, true_and] at hh
  have hsum : (z : Q ⧸ H) + w + (l.map ((↑) : Q → Q ⧸ H)).sum = ((z + w + l.sum + h : Q) : Q ⧸ H) := by
    have h0 : ((h : Q) : Q ⧸ H) = 0 := (QuotientAddGroup.eq_zero_iff h).2 hh
    have : ((l.sum : Q) : Q ⧸ H) = (l.map ((↑) : Q → Q ⧸ H)).sum :=
      map_list_sum (QuotientAddGroup.mk' H) l
    simp only [QuotientAddGroup.mk_add, h0, add_zero, this]
  have hrow := rows_g C hσH _ _ hz hw (l.map ((↑) : Q → Q ⧸ H))
    (by intro y hy; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy; exact active_of_At (hlA g hg)) hsum
  have h1 := half_le (Ω := Ω) (a := a) hd (z : Q ⧸ H)
  have h2 := half_le (Ω := Ω) (a := a) hd (w : Q ⧸ H)
  have h3 : ((l.map ((↑) : Q → Q ⧸ H)).map (birth Ω d H)).sum ≤ k * d := by
    have := List.sum_le_card_nsmul ((l.map ((↑) : Q → Q ⧸ H)).map (birth Ω d H)) d
      (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact birth_le hd y)
    simpa [hl] using this
  have := C.ha
  nlinarith

theorem replicate_sum_At (k : ℕ) (t : ℝ) : ((List.replicate k t).map (At Ω)).sum = k • At Ω t := by
  rw [List.map_replicate, List.sum_replicate]

theorem cyc_eq_subF (σ : Q) : cyc σ = subF (AddSubgroup.zmultiples σ) := by
  ext g; rw [mem_cyc]; simp [subF]

theorem avoid_fam {k : ℕ} (h : FamAvoid Ω σ ν k d) :
    ν ∉ selS Ω d (AddSubgroup.zmultiples σ) {0} k := by
  unfold FamAvoid at h
  unfold selS
  rw [replicate_sum_At, cyc_eq_subF] at h
  have e : 2 • ({0} : Finset Q) + k • At Ω d = k • At Ω d := by
    ext x; simp [two_nsmul, Finset.mem_add]
  rwa [e]

end Shortcut.W8LOW.Low
end

-- Shortcut.W8LOW.Low.SubClass
section
/-! # W8LOW: classes of a larger subgroup are averages of sub-classes

* `sum_lab_fiber`: `Σ_{g ∈ c} f g = Σ_{y ⊆ c} Σ_{g ∈ y} f g` for `H ≤ U`;
* `sum_lab_le`: per-`H`-class bounds `Σ_y f ≤ m |H|` give `Σ_c f ≤ m |U|`;
* `halfFull_sub`: a half-full `U`-class contains a half-full `H`-class;
* `halfFull_mem_T`: hence it lies in `T = (halfL H)‾`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- the `H`-classes inside the `U`-class `c` -/
noncomputable def subs (H U : AddSubgroup Q) (c : Q ⧸ U) : Finset (Q ⧸ H) :=
  (lab U c).image ((↑) : Q → Q ⧸ H)

theorem lab_filter {H U : AddSubgroup Q} (hHU : H ≤ U) {c : Q ⧸ U} {y : Q ⧸ H} (hy : y ∈ subs H U c) :
    (lab U c).filter (fun g : Q => ((g : Q ⧸ H)) = y) = lab H y := by
  obtain ⟨g0, hg0, rfl⟩ := mem_image.1 hy
  ext g
  rw [mem_filter, mem_lab, mem_lab]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [← mem_lab.1 hg0]
    apply QuotientAddGroup.eq.2
    exact hHU (QuotientAddGroup.eq.1 h)

theorem sum_lab_fiber {H U : AddSubgroup Q} (hHU : H ≤ U) (c : Q ⧸ U) (f : Q → ℝ) :
    ∑ g ∈ lab U c, f g = ∑ y ∈ subs H U c, ∑ g ∈ lab H y, f g := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := lab U c) (t := subs H U c) (g := ((↑) : Q → Q ⧸ H))
    (fun g hg => mem_image_of_mem _ hg)]
  exact Finset.sum_congr rfl fun y hy => by rw [lab_filter hHU hy]

theorem sum_lab_le {H U : AddSubgroup Q} (hHU : H ≤ U) (c : Q ⧸ U) (f : Q → ℝ) (m : ℝ)
    (h : ∀ y ∈ subs H U c, ∑ g ∈ lab H y, f g ≤ m * (lab H y).card) :
    ∑ g ∈ lab U c, f g ≤ m * (lab U c).card := by
  have hc : ((lab U c).card : ℝ) = ∑ y ∈ subs H U c, ((lab H y).card : ℝ) := by
    have := sum_lab_fiber hHU c (fun _ => (1 : ℝ))
    simpa using this
  rw [sum_lab_fiber hHU, hc, Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem halfFull_sub {H U : AddSubgroup Q} (hHU : H ≤ U) {c : Q ⧸ U} (hc : HalfFull Ω a d U c) :
    ∃ g : Q, (g : Q ⧸ U) = c ∧ HalfFull Ω a d H (g : Q ⧸ H) := by
  by_contra hno
  push Not at hno
  obtain ⟨v, hv0, hvd, hv⟩ := hc
  have hb : ∀ y ∈ subs H U c, ∑ g ∈ lab H y, (volume (win Ω a v g)).toReal ≤
      (a * (Fintype.card Q : ℝ) / (2 * H.index) / (lab H y).card) * (lab H y).card := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hy
    have hnh := hno g (mem_lab.1 hg)
    have hle : str Ω a H (g : Q ⧸ H) v ≤ a / (2 * H.index) := by
      by_contra hlt; exact hnh ⟨v, hv0, hvd, lt_of_not_ge hlt⟩
    unfold str at hle
    have hpos : (0 : ℝ) < (lab H (g : Q ⧸ H)).card := by
      exact_mod_cast Finset.card_pos.2 ⟨g, mem_lab.2 rfl⟩
    rw [div_mul_cancel₀ _ hpos.ne']
    rw [div_le_iff₀ card_pos'] at hle
    calc _ ≤ a / (2 * H.index) * Fintype.card Q := hle
      _ = _ := by ring
  -- all the per-class bounds have the same constant `a |Q| / (2 [Q:H] |H|) = a/2`
  have hconst : ∀ y : Q ⧸ H, a * (Fintype.card Q : ℝ) / (2 * H.index) / (lab H y).card = a / 2 := by
    intro y
    have h1 := card_lab_mul_index H y
    have hI := index_pos H
    have hL : (0 : ℝ) < (lab H y).card := by
      have : ((lab H y).card : ℝ) * H.index > 0 := by rw [h1]; exact card_pos'
      exact pos_of_mul_pos_left this hI.le
    rw [← h1]; field_simp
  have hb' : ∀ y ∈ subs H U c, ∑ g ∈ lab H y, (volume (win Ω a v g)).toReal ≤ a / 2 * (lab H y).card := by
    intro y hy; have := hb y hy; rwa [hconst] at this
  have hU := sum_lab_le hHU c _ _ hb'
  have h1 := card_lab_mul_index U c
  have hI := index_pos U
  unfold str at hv
  rw [lt_div_iff₀ card_pos'] at hv
  rw [← h1] at hv
  have : a / (2 * U.index) * ((lab U c).card * U.index) = a / 2 * (lab U c).card := by
    field_simp
  linarith

theorem halfFull_mem_T {H U : AddSubgroup Q} (hHU : H ≤ U) {c : Q ⧸ U} (hc : HalfFull Ω a d U c) :
    c ∈ img (halfL Ω a d H) U := by
  obtain ⟨g, rfl, hg⟩ := halfFull_sub hHU hc
  exact mem_img.2 ⟨g, by simp [halfL, hg], rfl⟩

end Shortcut.W8LOW.Low
end
