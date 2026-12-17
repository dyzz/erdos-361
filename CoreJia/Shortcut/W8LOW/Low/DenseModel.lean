module
public import Shortcut.W8LOW.Low.Dense
public import Shortcut.W8LOW.Low.Lift
public import Shortcut.W8LOW.Low.Gate
public import Shortcut.W8LOW.Low.Conductor

@[expose] public section


/-! # W8LOW: the dense zero class at model level (prop:cj-lowcut, `rd - Jb ≤ 1/2` ⇒ paid)

* `kernel_pm`: `μ_U(Ω|_U; d) = φ_0`; `kernel_ray`: `φ_0 > d/2` ⇒ `[2(d-φ_0),∞) ⊆ Ω_u` (`u ∈ U`) (lem:cj-conductor);
* `pull_sum`: for `U ⊇ 0 × ℤ/ℓ`, averages over `ℤ/q` of functions of `(g,0) mod U` are class averages;
* `ray_le_bound`: the ray family `g ↦ [p̃((g,0))/P', ∞)` on `ℤ/q` is admissible (target `η`) for `P' < p̃(ν̄)`,
  so `raySum ≤ J · bound(X)` (lem:cj-compare (i));
* `dense_paid`: `e = 1`-type hypotheses and `r d - J bound ≤ 1/2` ⇒ `X.Paid`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set CoreJia Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

section Gen
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem kernel_pm (U : AddSubgroup Q) : prefixMass (fun u : U => Ω (u : Q)) d = phi Ω d U 0 := by
  unfold prefixMass phi sc intervalMass
  have hs : ∑ g ∈ lab U (0 : Q ⧸ U), (volume (Ω g ∩ Icc 0 d)).toReal =
      ∑ u : U, (volume (Ω (u : Q) ∩ Icc 0 d)).toReal := by
    apply Finset.sum_subtype
    intro g; rw [mem_lab, QuotientAddGroup.eq_zero_iff]
  rw [hs]
  have h1 := card_lab_mul_index U 0
  rw [card_lab, Nat.card_eq_fintype_card] at h1
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [← h1]
  have hI := index_pos U
  field_simp

theorem kernel_ray (C : Clock Ω ν σ a d) {U : AddSubgroup Q} (hφ : d / 2 < phi Ω d U 0) :
    ∀ u ∈ U, Ici (2 * (d - phi Ω d U 0)) ⊆ Ω u := by
  have hd : 0 < d := C.ha.trans_le C.had
  intro u hu
  have := Shortcut.W8LOW.Cond.ray_of_strict_half_density (fun v : U => Ω (v : Q)) C.adm.origin
    (fun v => C.adm.closed _) (fun i j s t hs ht => C.adm.additive _ _ _ _ hs ht) hd
    (by rw [kernel_pm]; exact hφ) ⟨u, hu⟩
  rwa [kernel_pm] at this

end Gen

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

local notation "G" => ZMod q × ZMod ℓ

theorem pull_sum {U : AddSubgroup G} (hU : ∀ t : ZMod ℓ, ((0, t) : G) ∈ U) (F : G ⧸ U → ℝ) :
    (∑ g : ZMod q, F (((g, 0) : G) : G ⧸ U)) / q = (∑ y : G ⧸ U, F y) / U.index := by
  have h1 : ∑ x : G, F (x : G ⧸ U) = ℓ * ∑ g : ZMod q, F (((g, 0) : G) : G ⧸ U) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    have : ∀ t : ZMod ℓ, F (((g, t) : G) : G ⧸ U) = F (((g, 0) : G) : G ⧸ U) := by
      intro t
      congr 1
      apply QuotientAddGroup.eq.2
      have : -((g, t) : G) + (g, 0) = (0, -t) := by ext <;> simp
      rw [this]; exact hU _
    simp only [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have h2 : ∑ x : G, F (x : G ⧸ U) = Fintype.card U * ∑ y : G ⧸ U, F y := by
    have := sum_classes (H := U) Finset.univ (fun x : G => F (x : G ⧸ U))
    rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at this
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have hc : ∀ g ∈ lab U y, F (g : G ⧸ U) = F y := fun g hg => by rw [mem_lab.1 hg]
    rw [Finset.sum_congr rfl hc, sum_const, nsmul_eq_mul, card_lab, Nat.card_eq_fintype_card]
  have h3 : (U.index : ℝ) * Fintype.card U = q * ℓ := by
    have := U.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card] at this
    exact_mod_cast this
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hI := index_pos U
  rw [div_eq_div_iff hq.ne' hI.ne']
  have : ℓ * ((∑ g : ZMod q, F (((g, 0) : G) : G ⧸ U)) * U.index) = ℓ * ((∑ y : G ⧸ U, F y) * q) := by
    calc _ = (∑ x : G, F (x : G ⧸ U)) * U.index := by rw [h1]; ring
      _ = _ := by rw [h2]; linear_combination (∑ y : G ⧸ U, F y) * h3
  exact mul_left_cancel₀ hl.ne' this

theorem intervalMass_Ici {c d : ℝ} (hc : 0 ≤ c) : intervalMass (Ici c) d = max 0 (d - c) := by
  unfold intervalMass
  rw [show Ici c ∩ Icc 0 d = Icc c d by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]; constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hc.trans h1, h2⟩]
  rw [Real.volume_Icc, ENNReal.toReal_ofReal']
  rcases le_total c d with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]

theorem ray_le_bound (X : Model q ℓ) {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d)
    (hρ : a ∈ X.layers 0 ρ) (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t)
    {U : AddSubgroup G} (hU : ∀ t : ZMod ℓ, ((0, t) : G) ∈ U) {P : ℝ} (hP : 0 < P)
    (hPν : P < wcost (lift X) X.d U (((X.eta, -1) : G) : G ⧸ U)) :
    raySum (lift X) X.d U P ≤ U.index * X.bound := by
  have C := lift_clock X ha had hρ hleast
  let R : ZMod q → Set ℝ := fun g => Ici (wcost (lift X) X.d U (((g, 0) : G) : G ⧸ U) / P)
  have hw0 : ∀ y, 0 ≤ wcost (lift X) X.d U y / P := fun y => div_nonneg (wcost_nonneg C y) hP.le
  have hadm : TargetAdmissible R X.eta := {
    nonnegative g t ht := (hw0 _).trans ht
    closed g := isClosed_Ici
    origin := by
      show (0 : ℝ) ∈ Ici (wcost (lift X) X.d U (((0, 0) : G) : G ⧸ U) / P)
      rw [show (((0, 0) : G) : G ⧸ U) = 0 from rfl, wcost_zero C, zero_div]; exact Set.mem_Ici.2 le_rfl
    additive g h s t hs ht := by
      show s + t ∈ Ici (wcost (lift X) X.d U (((g + h, 0) : G) : G ⧸ U) / P)
      have e : (((g + h, 0) : G) : G ⧸ U) = (((g, 0) : G) : G ⧸ U) + (((h, 0) : G) : G ⧸ U) := by
        rw [← QuotientAddGroup.mk_add]; congr 1; ext <;> simp
      rw [e, Set.mem_Ici]
      have := wcost_add C (((g, 0) : G) : G ⧸ U) (((h, 0) : G) : G ⧸ U)
      have h1 : wcost (lift X) X.d U ((((g, 0) : G) : G ⧸ U) + (((h, 0) : G) : G ⧸ U)) / P ≤
          wcost (lift X) X.d U (((g, 0) : G) : G ⧸ U) / P + wcost (lift X) X.d U (((h, 0) : G) : G ⧸ U) / P := by
        rw [← add_div]; exact div_le_div_of_nonneg_right this hP.le
      exact h1.trans (add_le_add hs ht)
    avoids := by
      show (1 : ℝ) ∉ Ici (wcost (lift X) X.d U (((X.eta, 0) : G) : G ⧸ U) / P)
      have e : (((X.eta, 0) : G) : G ⧸ U) = (((X.eta, -1) : G) : G ⧸ U) := by
        apply QuotientAddGroup.eq.2
        have : -((X.eta, 0) : G) + (X.eta, -1) = (0, -1) := by ext <;> simp
        rw [this]; exact hU _
      rw [e, Set.mem_Ici, not_le, lt_div_iff₀ hP, one_mul]
      exact hPν
    }
  have hm := _root_.CoreJia.Ordinary.mass_le_ordinarySup hadm X.positive.le
  have hpm : prefixMass R X.d = raySum (lift X) X.d U P / U.index := by
    unfold prefixMass raySum
    simp only [R, intervalMass_Ici (hw0 _), ZMod.card]
    exact pull_sum hU (fun y => max 0 (X.d - wcost (lift X) X.d U y / P))
  have hb : ordinarySup X.eta X.d ≤ X.bound := le_max_right _ _
  have hI := index_pos U
  rw [hpm, div_le_iff₀ hI] at hm
  nlinarith

/-- **dense zero class** (prop:cj-lowcut): if `U ⊇ 0 × ℤ/ℓ`, `φ_0 > d/2` and `r d - J bound ≤ 1/2`, then `X` is paid -/
theorem dense_paid (X : Model q ℓ) {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d)
    (hρ : a ∈ X.layers 0 ρ) (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) (hd1 : X.d ≤ 1)
    {U : AddSubgroup G} (hU : ∀ t : ZMod ℓ, ((0, t) : G) ∈ U) (hφ : X.d / 2 < phi (lift X) X.d U 0)
    (hr : (actSet (lift X) X.d U).card * X.d - U.index * X.bound ≤ 1 / 2) : X.Paid := by
  by_contra hu
  have hb : X.bound < prefixMass (lift X) X.d := by
    rw [prefixMass_lift]; exact lt_of_not_ge hu
  have C := lift_clock X ha had hρ hleast
  exact dense_core C hd1 (kernel_ray C hφ) hφ
    (fun P' hP' hlt => ray_le_bound X ha had hρ hleast hU hP' hlt) hb hr

end Shortcut.W8LOW.Low
