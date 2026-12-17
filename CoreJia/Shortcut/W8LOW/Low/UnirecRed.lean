module
public import Shortcut.W8LOW.Low.UnirecFull
public import Shortcut.W8LOW.Low.ThreeQuotModel

@[expose] public section


/-!
# `prop:cj-unirec` with the `Q_0 = 24` exception discharged by `lem:cj-threequot`

`unirec_red`: as `unirec_full`, but the hypothesis `hE` (at most two half-full classes at indices `24, 25, 27`
when `Q_0 = 24`) is replaced by the generation clause of a reduced model (bottom labels with positive mass
generate `ℤ/q`); it is discharged by `threequot_model` (the `Q_0 = 24` rows have `1/6 ≤ d ≤ 1/4`, `ℓ ≥ 8`).
-/

set_option autoImplicit false

noncomputable section

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.P8

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

theorem row24 {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR) (h24 : x.1.1 = 24) :
    (1 / 6 : ℝ) ≤ (x.2.1.1 : ℝ) ∧ (x.2.1.2 : ℝ) ≤ 1 / 4 ∧ 8 ≤ x.2.2.1 := by
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; norm_num at h24; done) | (refine ⟨?_, ?_, ?_⟩ <;> norm_num)

/-- **prop:cj-unirec** at model level for a model with the clauses of a reduced counterexample used here
(`hdiv`, `hz0`, `hgenX`, clock, `top > 0`); the only remaining hypothesis of the proposition is `hQ0` -/
theorem unirec_red (X : Model q ℓ) (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val)
    (hz0 : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0)
    (hgenX : AddSubgroup.closure {g : ZMod q | 0 < intervalMass (X.layers 0 g) X.d} = ⊤)
    {a : ℝ} {ρ : ZMod q} (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ)
    (hleast : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t) (htop : 0 < X.topMass)
    {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hd1 : (x.2.1.1 : ℝ) ≤ X.d) (hd2 : X.d ≤ (x.2.1.2 : ℝ)) (hl1 : x.2.2.1 ≤ ℓ)
    (hl2 : x.2.2.2 = 0 ∨ ℓ ≤ x.2.2.2)
    (hQ0 : ∀ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H →
      ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H → ∀ y, HalfFull (lift X) a X.d H y → x.1.1 ≤ H.index) :
    X.Paid := by
  by_contra hu
  refine hu (unirec_full X hdiv hz0 ha had hρ hleast htop hx hd1 hd2 hl1 hl2 hQ0 ?_)
  intro H hσ hν hex
  simp only [exception, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hex
  obtain ⟨h24, hi⟩ := hex
  obtain ⟨r1, r2, r3⟩ := row24 hx h24
  refine threequot_model X hu hz0 ha had hρ hleast hgenX (r1.trans hd1) (hd2.trans r2) (by omega)
    (fun K hσK hνK y hy => h24 ▸ hQ0 K hσK hνK y hy) H hσ hν ?_
  rcases hi with (h | h) | h <;> simp_all

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.unirec_red
