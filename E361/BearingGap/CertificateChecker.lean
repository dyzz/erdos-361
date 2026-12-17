module
public import BearingGap.Profile

@[expose] public section


/-!
# Reflection checker for W0 profile certificates (generic, proved once)

A certificate is a list of pairs `(λ, s)`: `λ : ℚ` (≥ 0, checked) and `s : Spec` naming one
field of `Profile a G` instantiated at affine points (affine functions of `a`).

An affine function `f` of `a` is stored by its scaled values at the two endpoints of the
parameter interval: `p = (u, v) : ℤ × ℤ` means `f lo = u / M`, `f hi = v / M`, i.e.
`f a = (u * (hi - a) + v * (a - lo)) / (M * (hi - lo))`.  Then `f ≤ g` on `[lo,hi]` is just
`u_f ≤ u_g ∧ v_f ≤ v_g`, and all point operations are integer additions.

`check C x0 y0 cert : Bool` is evaluated by the kernel (`decide +kernel`, no `native_decide`);
`check_sound` turns `check … = true` into `G (x0 a) ≤ y0` for every profile `G` with
parameter `a ∈ [lo, hi]`.  The hot paths (merge sort of the linear form) are written with raw
recursors so that kernel reduction is cheap; nothing uses well-founded recursion.
-/

noncomputable section
namespace Erdos361.BearingGap.Reflect
open Erdos361.BearingGap

/-- per-certificate context: interval `[lo,hi]`, scale `M`, the scaled endpoint
values `aU = lo*M`, `aV = hi*M` of the function `a ↦ a` (all checked by `Ctx.ok`), and the
extra hypotheses between constants `G (k₁/M) < G (k₂/M)` / `G (k₁/M) = G (k₂/M)`. -/
structure Ctx where
  lo : ℚ
  hi : ℚ
  M : ℕ
  aU : Int
  aV : Int
  /-- extra hypotheses `G x < G y` (`true`) or `G x = G y` (`false`) of the certificate -/
  hyps : List (Int × Int × Bool) := []
  /-- extra facts `G (k₁/M) - G (k₂/M) ≤ m/M` of the certificate -/
  facts : List (Int × Int × Int) := []


structure Ctx.OK (C : Ctx) : Prop where
  lt : C.lo < C.hi
  M_pos : 0 < C.M
  M_even : C.M % 2 = 0
  hU : (C.aU : ℚ) = C.lo * C.M
  hV : (C.aV : ℚ) = C.hi * C.M


/-! ## affine points -/

abbrev Aff := Int × Int

noncomputable def Aff.eval (C : Ctx) (a : ℝ) (p : Aff) : ℝ :=
  ((p.1 : ℝ) * (C.hi - a) + (p.2 : ℝ) * (a - C.lo)) / ((C.M : ℝ) * (C.hi - C.lo))

def Aff.add (p q : Aff) : Aff := (p.1 + q.1, p.2 + q.2)
def Aff.sub (p q : Aff) : Aff := (p.1 - q.1, p.2 - q.2)
def Aff.smul (n : Int) (p : Aff) : Aff := (n * p.1, n * p.2)
def Aff.zero : Aff := (0, 0)

section evalLemmas
variable (C : Ctx) (a : ℝ)
@[simp] theorem Aff.eval_add (p q : Aff) : (p.add q).eval C a = p.eval C a + q.eval C a := by
  simp only [Aff.eval, Aff.add]; push_cast; ring
@[simp] theorem Aff.eval_sub (p q : Aff) : (p.sub q).eval C a = p.eval C a - q.eval C a := by
  simp only [Aff.eval, Aff.sub]; push_cast; ring
@[simp] theorem Aff.eval_smul (n : Int) (p : Aff) : (p.smul n).eval C a = (n : ℝ) * p.eval C a := by
  simp only [Aff.eval, Aff.smul]; push_cast; ring
@[simp] theorem Aff.eval_zero : Aff.zero.eval C a = 0 := by simp [Aff.eval, Aff.zero]
variable {C}






end evalLemmas







/-- cheap sort key (zig-zag encoding); collisions only cost completeness, never soundness -/
def zz : Int → Nat
  | .ofNat m => 2 * m
  | .negSucc m => 2 * m + 1

def Aff.key (p : Aff) : Nat := zz p.1 * 18446744073709551616 + zz p.2





/-! ## linear forms in the atoms `G (p a)` (with sort keys) -/

abbrev E := Nat × Aff × ℚ
abbrev LF := List E

noncomputable def LF.eval (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : LF → ℝ
  | [] => 0
  | (_, p, c) :: t => (c : ℝ) * G (p.eval C a) + LF.eval C a G t

section LFlemmas
variable (C : Ctx) (a : ℝ) (G : ℝ → ℝ)

@[simp] theorem LF.eval_nil : LF.eval C a G [] = 0 := rfl
@[simp] theorem LF.eval_cons (k : Nat) (p : Aff) (c : ℚ) (t : LF) :
    LF.eval C a G ((k, p, c) :: t) = (c : ℝ) * G (p.eval C a) + LF.eval C a G t := rfl












end LFlemmas

/-! ## rows: the `Profile` fields -/

/-- a row `Σ c * G p + const ≤ 0` with small integer coefficients -/
structure Row where
  terms : List (Aff × Int)
  const : Aff

noncomputable def termsEval (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : List (Aff × Int) → ℝ
  | [] => 0
  | (p, c) :: t => (c : ℝ) * G (p.eval C a) + termsEval C a G t

@[simp] theorem termsEval_nil (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : termsEval C a G [] = 0 := rfl
@[simp] theorem termsEval_cons (C : Ctx) (a : ℝ) (G : ℝ → ℝ) (p : Aff) (c : Int) (t) :
    termsEval C a G ((p, c) :: t) = (c : ℝ) * G (p.eval C a) + termsEval C a G t := rfl


/-! ## extra hypotheses `G x < G y` / `G x = G y` between constants -/











/-! ## extra facts `G x - G y ≤ q` between constants -/








/-- the `Profile` fields used by the certificates, instantiated at affine points / naturals -/
inductive Spec
  | nonneg (x : Aff)
  | upper (x : Aff)
  | apos
  | mono (x y : Aff)
  | lip (x y : Aff)
  | reflLe (t : Aff)
  | reflGe (t : Aff)
  | windowSum (n : ℕ) (x y : Aff)
  | windowMono (n : ℕ) (x y : Aff)
  | prefixSum (x y : Aff)
  | anchored (r s : ℕ) (x y : Aff)
  | dilate (n s : ℕ) (x y : Aff)
  | ahalf
  | prefixIter (n : ℕ) (x : Aff)
  | hypLe (i : ℕ)
  | hypGe (i : ℕ)
  | satellite (r n : ℕ) (x y z : Aff) (i : ℕ)
  | fact (i : ℕ)




/-! ## combination and the checker -/






























/-! ## general linear target -/


/-- the target list with its sort keys -/
def LF.ofList (t : List (Aff × ℚ)) : LF := t.map (fun pc => (pc.1.key, pc.1, pc.2))

@[simp] theorem LF.eval_ofList_nil (C : Ctx) (a : ℝ) (G : ℝ → ℝ) : LF.eval C a G (LF.ofList []) = 0 := rfl
@[simp] theorem LF.eval_ofList_cons (C : Ctx) (a : ℝ) (G : ℝ → ℝ) (p : Aff) (c : ℚ) (t : List (Aff × ℚ)) :
    LF.eval C a G (LF.ofList ((p, c) :: t)) = (c : ℝ) * G (p.eval C a) + LF.eval C a G (LF.ofList t) := rfl




end Erdos361.BearingGap.Reflect

end
