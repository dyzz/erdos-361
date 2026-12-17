module
public import CoreJiaR7Sparse
public import V4OrdinaryCompatibility
public import G2WindowPropagation

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought

/-!
# Workstream b5: definitions and the three named paper inputs

`B5`, `B5Cap` are `CoreJiaR7Counted.B5`, `CoreJiaR7Counted.B5Cap` (unchanged).

The three paper inputs that this workstream could **not** formalize are stated here as
`Prop`s, each in the weakest form that is actually consumed (see `PROGRESS.md`):

* `M1SGeneralLow`  — accepted input 3(c) (general ordinary bound
  `U_{G,ν}(d) ≤ max(h(d), δ_G(ν) d)`), restricted to `gcd(|G|,6)=1`, `ν ≠ 0`, `0 < d ≤ 1/3`.
* `ScalarRelM1S`   — historical scalar M1-S (`R⁺_{1} ≤ E` on `[1/9,1/2]`), restricted to
  `[1/3,1/2]`.
* `ExtensionToTrivial` — the unqualified extension bound `R⁺_Q ≤ max(R⁺_H, P5)` on
  `[1/3,1/2]` for `gcd(|ker π|,6)=1`, instantiated at `H = C₁`.
-/

set_option autoImplicit false
noncomputable section

namespace Leanify.B5
open Erdos361.W0Contract Erdos361.Final

/-- `h(d) = sup_{a ≥ 1} (2ad-1)/(a(a+1))` (here `a = k+1`). -/
def hM1S (d : ℝ) : ℝ :=
  sSup (Set.range fun k : ℕ => (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))

/-- `δ_G(ν)`: the largest normalized size of a subgroup avoiding `ν` (`0` if there is none). -/
def avoidDensity {G : Type*} [AddCommGroup G] [Finite G] (ν : G) : ℝ :=
  sSup ({0} ∪ {x | ∃ K : AddSubgroup G, ν ∉ K ∧ x = (Nat.card K : ℝ) / (Nat.card G : ℝ)})

/-- **Named input (accepted 3(c), low window, gcd6, nonzero target).**
Source: `corejia-round7-lean-handoff-20261110/pro-outer/API_PROMPT.txt` §3(c)
("General ordinary bound for finite abelian G"), consumed in
`B5_ORDINARY_UPPER_ASSEMBLY.zh.txt` §5; its proof body is not in the archive
(`corejia-seven23-audit-20261112/.../audits/GENERIC_COARSE_INPUT_SCOPE.zh.txt` §1). -/
def M1SGeneralLow : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Nat.Coprime (Fintype.card G) 6 →
    ∀ (ν : G), ν ≠ 0 → ∀ d : ℝ, 0 < d → d ≤ 1 / 3 →
      ordinarySup ν d ≤ max (hM1S d) (avoidDensity ν * d)

/-- **Named input (historical scalar M1-S, relative form).** `R⁺_{C₁,0}(d) ≤ E(d)`.
Source: `.../abstract_lemmas/M1S_FINAL/M1S_PROOF.md` §1.1 (gap(d) ≥ 0 whenever t > 0, on
`[1/9,1/2]`; computer-assisted, audits M1S_AUDIT2–6); restated as "R_1^+=U_1=E_band" in
`B5_ORDINARY_UPPER_ASSEMBLY.zh.txt` §2. Consumed only on `[1/3,1/2]`. -/
def ScalarRelM1S : Prop :=
  ∀ d : ℝ, 1 / 3 ≤ d → d ≤ 1 / 2 → CoreJiaR7.relSup (0 : Unit) d ≤ envelope d



end Leanify.B5
