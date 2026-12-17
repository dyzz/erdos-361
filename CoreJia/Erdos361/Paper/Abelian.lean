module
public import Erdos361.Paper.Main
public import Erdos361.Axioms.Check
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod

@[expose] public section


/-!
# The extremal theorem on finite abelian groups (`thm:abelian`)

`V_G(ν;d) = B_G(ν;d)` for every finite abelian group `G`, every `ν ∈ G` and `0 < d ≤ 1/2`.
The main theorem uses only the upper bound for `G = ZMod q` (`cyclicUpper_of_paper`).

* `abelianBudget ν d` is `B_G(ν;d)`, `ordinarySup ν d` is `V_G(ν;d)`;
* `prefixMass_le_of_pays`: the upper bound, from §9 and §10;
* `budget_le_ordinarySup`: the lower bound (`prop:model-lower`);
* `ordinarySup_eq_budget`: equality.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul relSup)

namespace Erdos361.Paper

variable {G : Type} [AddCommGroup G] [Fintype G]

/-! ## Upper bound -/

theorem upperOrdinary : UpperOrdinary := upperOrdinary_of_kernel scalarRelative upperKernel

theorem upperRelative : UpperRelative := upperRelative_of_kernel scalarRelative upperKernel

/-- `thm:small-cutoff`. -/
theorem lowRelative : LowRelative :=
  lowRelative_of_kernels scalarRelative upperRelative lowKernelTwo lowKernelThree lowKernelFiveSeven
    lowKernelLarge

/-- Every number that dominates the budget dominates the mass of every admissible family. -/
theorem prefixMass_le_of_pays {ν : G} {d B : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (hP : Pays ν d B)
    {Ω : G → Set ℝ} (hΩ : TargetAdmissible Ω ν) : prefixMass Ω d ≤ B := by
  rcases le_or_gt (1 / 3) d with h | h
  · exact upperOrdinary G ν d B h hd2 hP Ω hΩ
  · exact ((le_csSup (ordinaryValues_bdd ν hd.le) (Or.inr ⟨Ω, hΩ, rfl⟩)).trans
      (CoreJiaR7.ordinarySup_le_relSup ν hd.le)).trans (lowRelative G ν d B hd h hP)

/-! ## The budget -/

/-- The values `d/[G:J]`, `ν ∉ J`, and `P_p(d)`, `p ∣ |G|`, `ν ∉ pG`. -/
def budgetValues (ν : G) (d : ℝ) : Set ℝ :=
  {x | ∃ J : AddSubgroup G, ν ∉ J ∧ x = d / (J.index : ℝ)} ∪
    {x | ∃ p : ℕ, p.Prime ∧ p ∣ Fintype.card G ∧ ¬ InMul p ν ∧ x = stair p d}

/-- The budget `B_G(ν;d)`. -/
def abelianBudget (ν : G) (d : ℝ) : ℝ := max (envelope d) (sSup (budgetValues ν d))

/-! ## Lower bound -/

theorem exists_functional {V : Type} [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {v : V} (hv : v ≠ 0) : ∃ f : V →+ ZMod p, f v ≠ 0 := by
  by_contra hn
  push Not at hn
  exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod p) v).mp fun f => hn f.toAddMonoidHom)

/-- In a group killed by `p`, a nonzero element has a nonzero value under some homomorphism to
`ZMod p`. -/
theorem exists_hom_ne_zero {V : Type} [AddCommGroup V] {p : ℕ} [Fact p.Prime]
    (hp : ∀ x : V, p • x = 0) {v : V} (hv : v ≠ 0) : ∃ f : V →+ ZMod p, f v ≠ 0 :=
  have _ : Module (ZMod p) V := AddCommGroup.zmodModule hp
  exists_functional hv

omit [Fintype G] in
/-- If `p` is prime and `ν ∉ pG`, some homomorphism onto `ZMod p` takes `ν` to `-1`. -/
theorem exists_hom_neg_one {p : ℕ} [Fact p.Prime] {ν : G} (h : ¬ InMul p ν) :
    ∃ φ : G →+ ZMod p, Function.Surjective φ ∧ φ ν = -1 := by
  set K : AddSubgroup G := (nsmulAddMonoidHom (α := G) p).range with hK
  obtain ⟨f, hf⟩ := exists_hom_ne_zero (V := G ⧸ K) (p := p) (fun x => by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K x
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨g, rfl⟩)
    (v := QuotientAddGroup.mk' K ν) fun h0 => h ((QuotientAddGroup.eq_zero_iff ν).mp h0)
  let φ : G →+ ZMod p := ((AddMonoidHom.mulLeft (-(f (QuotientAddGroup.mk' K ν))⁻¹)).comp f).comp
    (QuotientAddGroup.mk' K)
  have h1 : φ ν = -1 := by
    show -(f (QuotientAddGroup.mk' K ν))⁻¹ * f (QuotientAddGroup.mk' K ν) = -1
    rw [neg_mul, inv_mul_cancel₀ hf]
  refine ⟨φ, fun z => ⟨(-z).val • ν, ?_⟩, h1⟩
  rw [map_nsmul, h1, nsmul_eq_mul, ZMod.natCast_zmod_val]
  ring

/-- `P_p(d) ≤ V_G(ν;d)` for `ν ∉ pG`. -/
theorem stair_le_ordinarySup {p : ℕ} (hp : p.Prime) {ν : G} (h : ¬ InMul p ν) {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) : stair p d ≤ ordinarySup ν d := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hφ, hν⟩ := exists_hom_neg_one h
  have h1 := CoreJia.Ordinary.ordinarySup_le_comap φ hφ ν hd
  rw [hν] at h1
  exact (CoreJia.Ordinary.stair_le_ordinarySup_neg_one hp.two_le hd hd1).trans h1

theorem budgetValues_le {ν : G} {d x : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hx : x ∈ budgetValues ν d) :
    x ≤ ordinarySup ν d := by
  rcases hx with ⟨J, hJ, rfl⟩ | ⟨p, hp, -, hν, rfl⟩
  · exact Shortcut.W8UP.index_le_ordinarySup J hJ hd
  · exact stair_le_ordinarySup hp hν hd hd1

theorem pays_abelianBudget (ν : G) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    Pays ν d (abelianBudget ν d) := by
  have hb : BddAbove (budgetValues ν d) := ⟨_, fun _ hx => budgetValues_le hd hd1 hx⟩
  exact ⟨le_max_left _ _,
    fun J hJ => (le_csSup hb (Or.inl ⟨J, hJ, rfl⟩)).trans (le_max_right _ _),
    fun p hp hd hν => (le_csSup hb (Or.inr ⟨p, hp, hd, hν, rfl⟩)).trans (le_max_right _ _)⟩

/-- `prop:model-lower`: `B_G(ν;d) ≤ V_G(ν;d)`. -/
theorem budget_le_ordinarySup (ν : G) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    abelianBudget ν d ≤ ordinarySup ν d :=
  max_le (CoreJia.Ordinary.envelope_le_ordinarySup ν hd) (Real.sSup_le
    (fun _ hx => budgetValues_le hd hd1 hx) (CoreJia.Ordinary.ordinarySup_nonneg ν hd))

/-- **Extremal theorem on finite abelian groups** (`thm:abelian`): `V_G(ν;d) = B_G(ν;d)`. -/
theorem ordinarySup_eq_budget (ν : G) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    ordinarySup ν d = abelianBudget ν d := by
  have hP := pays_abelianBudget ν hd.le (by linarith)
  exact le_antisymm (Shortcut.W8UP.ordinarySup_le hP.nonneg fun Ω hΩ =>
    prefixMass_le_of_pays hd hd2 hP hΩ) (budget_le_ordinarySup ν hd.le (by linarith))

end Erdos361.Paper
end

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.ordinarySup_eq_budget
#print axioms Erdos361.Paper.ordinarySup_eq_budget
