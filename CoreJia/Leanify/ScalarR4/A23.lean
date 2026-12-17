module
public import Leanify.ScalarR4.Aff
public import Leanify.ScalarR4.PhysSem
public import Leanify.ScalarR4.WordCheck
public import Leanify.ScalarR4.WordBranch
public import Leanify.ScalarR4.Anchor23
public import Leanify.ScalarR4.PhysCheck
public import Leanify.ScalarR4.CJFamGScalarFast
public import Leanify.ScalarR4.Data.A23RJ0
public import Leanify.ScalarR4.Data.A23RJ1
public import Leanify.ScalarR4.Data.A23RJ2
public import Leanify.ScalarR4.Data.A23RJ3
public import Leanify.ScalarR4.Data.A23RJ4
public import Leanify.ScalarR4.Data.A23RJ5
public import Leanify.ScalarR4.Data.A23RLn4d0
public import Leanify.ScalarR4.Data.A23RLn3criticald0
public import Leanify.ScalarR4.Data.A23RLn3lefts0
public import Leanify.ScalarR4.Data.A23RLn3leftd0
public import Leanify.ScalarR4.RemBranch
public import Leanify.ScalarR4.Packing
public import Leanify.ScalarR4.LargeMin

@[expose] public section


/-! merged module `Leanify.ScalarR4.A23` (cj_cluster): `Leanify.ScalarR4.NCheck`, `Leanify.ScalarR4.NSound`, `Leanify.ScalarR4.Data.A23N2L`, `Leanify.ScalarR4.Data.A23N2W0`, `Leanify.ScalarR4.Data.A23N2WCover`, `Leanify.ScalarR4.N2Branch`, `Leanify.ScalarR4.Data.A23RW0`, `Leanify.ScalarR4.Data.A23RLn4s0`, `Leanify.ScalarR4.Data.A23RLn3criticals0`, `Leanify.ScalarR4.Data.A23RCover`, `Leanify.ScalarR4.A23Rem`, `Leanify.ScalarR4.A23` -/

section
-- from `Leanify.ScalarR4.NCheck`
set_option autoImplicit false

namespace Leanify.ScalarR4

inductive LRow where
  | nonneg (i : ℕ)
  | incl (i : ℕ)
  | mono (q : Bool) (which : ℕ)
  | boxTop | firstCap | lowCap | firstSafeCap | ttOrd | ttSafe | ttCap
  | gapCap
  | lowSafeCap | lowSafeZero
  | dens
  | dom (k : ℕ)
  | pword (py : Bool) (qi : ℕ) (counts : List ℕ) (maj : Aff) (gs gz g1 g2 : Dual)
  | recv (sk : Bool) (sn : ℕ) (dk : Bool) (dn : ℕ) (ell k h eta : ℕ) (cond : Bool) (maj : Aff)
      (g1 g2 g3 g4 : Dual)
  | jguard (kind : ℕ)
  | jhole
  | fguard (good : Bool)
  | favoid
  | drecv (r : ℕ) (one : Bool) (maj : Aff) (gg g1 g2 : Dual)
  deriving Repr

structure LCert where
  d : ℚ
  alo : ℚ
  ahi : ℚ
  tlo : ℚ
  thi : ℚ
  after : Bool
  ylo : Option ℚ
  yhi : Option ℚ
  order : ℕ
  density : ℕ
  sign : ℕ
  gap : Bool
  joined : ℕ
  fourA : ℕ
  bound : ℚ
  rows : List (ℚ × LRow)
  deriving Repr

namespace LCert
variable (c : LCert)
open Aff

/-- The certificate polygon (`verify_last_source.py`, `domain`). -/
def dom : List Aff :=
  [A - const c.alo, const c.ahi - A, T - const c.tlo, const c.thi - T, T - A,
    A - const (c.d / 3), const (c.d / 2) - A, Y - T, const c.d - A - Y, Y - const (c.d / 2)] ++
  [if c.after then T + Y - const c.d else const c.d - T - Y] ++
  (match c.ylo with | none => [] | some v => [Y - const v]) ++
  (match c.yhi with | none => [] | some v => [const v - Y]) ++
  (if c.order = 1 then [(4 : ℚ) • A - (3 : ℚ) • Y] else if c.order = 2 then [(3 : ℚ) • Y - (4 : ℚ) • A]
    else []) ++
  (if c.sign = 1 then [const (1 - c.d) - (4 : ℚ) • A - T + Y]
    else if c.sign = 2 then [(4 : ℚ) • A + T - Y - const (1 - c.d)] else [])

def D : Aff := const c.d
def W : Aff := Y - A
def low : Aff := const c.d - Y
def Cc : Aff := const 1 - T
def gapv : ℚ := 1 / 4

def ev6 (i : ℕ) : ℕ → ℚ := fun x => if x = i then 1 else 0
def vadd (v w : ℕ → ℚ) : ℕ → ℚ := fun x => v x + w x
def vsmul (k : ℚ) (v : ℕ → ℚ) : ℕ → ℚ := fun x => k * v x
def vz : ℕ → ℚ := fun _ => 0

/-- A block: lower end, upper end, vector. -/
def blk (q : Bool) (name : ℕ) : Aff × Aff × (ℕ → ℚ) :=
  let off := if q then 3 else 0
  let start := if q then T else A
  let toplo := if c.gap then const gapv else c.D - A
  match name with
  | 0 => (toplo, c.D, ev6 off)
  | 1 => (start, Y, ev6 (off + 1))
  | 2 => (start, c.low, ev6 (off + 2))
  | 3 => (c.low, Y, vadd (ev6 (off + 1)) (vsmul (-1) (ev6 (off + 2))))
  | _ => (start, c.D, vadd (ev6 off) (ev6 (off + 1)))

def blkOK (q : Bool) (name : ℕ) : Bool :=
  decide (name ≤ 4) && (!q || !c.after || !(name == 2 || name == 3))

/-- Ordinary and safe profile vectors at the clocks `(d, y, d-y)` for period `a` or `y`. -/
def ordv (py : Bool) (i : ℕ) : ℕ → ℚ :=
  if i = 0 then (if py then vadd (vadd (ev6 0) (ev6 1)) (vsmul (-1) (ev6 2)) else ev6 0)
  else ev6 i
def safev (py : Bool) (i : ℕ) : ℕ → ℚ :=
  if i = 0 then (if py then vadd (vadd (ev6 3) (ev6 4)) (vsmul (-1) (ev6 5)) else ev6 3)
  else ev6 (3 + i)
def time (i : ℕ) : Aff := if i = 0 then c.D else if i = 1 then Y else c.low

def wvec (py : Bool) (counts : List ℕ) : ℕ → ℚ :=
  fun x => (counts.getD 0 0 : ℚ) * ordv py 0 x + (counts.getD 1 0 : ℚ) * ordv py 1 x +
    (counts.getD 2 0 : ℚ) * ordv py 2 x
def wclock (counts : List ℕ) : Aff :=
  ((counts.getD 0 0 : ℕ) : ℚ) • c.time 0 + ((counts.getD 1 0 : ℕ) : ℚ) • c.time 1 +
    ((counts.getD 2 0 : ℕ) : ℚ) • c.time 2

def rowVec : LRow → ℕ → ℚ
  | .nonneg i => vsmul (-1) (ev6 i)
  | .incl i => vadd (ev6 (3 + i)) (vsmul (-1) (ev6 i))
  | .mono q which => let off := if q then 3 else 0
      vadd (ev6 (off + which + 1)) (vsmul (-1) (ev6 (off + which)))
  | .boxTop => ev6 0
  | .firstCap => ev6 1
  | .lowCap => ev6 2
  | .firstSafeCap => ev6 4
  | .ttOrd => vadd (vadd (ev6 1) (ev6 2)) (vsmul (-1) (ev6 0))
  | .ttSafe => vadd (vadd (ev6 4) (ev6 5)) (vsmul (-1) (ev6 3))
  | .ttCap => vadd (ev6 1) (ev6 2)
  | .gapCap => ev6 0
  | .lowSafeCap => ev6 5
  | .lowSafeZero => ev6 5
  | .dens => vsmul (if c.density = 1 then 2 else -2) (ev6 1)
  | .dom _ => vz
  | .pword py qi counts _ _ _ _ _ =>
      if qi = 0 then wvec py counts else vadd (wvec py counts) (safev py (qi - 1))
  | .recv sk sn dk dn ell _ _ _ _ _ _ _ _ _ =>
      vadd (vsmul (ell : ℚ) (c.blk sk sn).2.2) (c.blk dk dn).2.2
  | .jguard kind =>
      let s := vadd (vsmul 3 (ev6 1)) (ev6 4)
      let h := vadd (ev6 1) (ev6 4)
      if kind = 0 then s else if kind = 1 then vsmul (-1) s else if kind = 2 then s
      else if kind = 3 then vsmul (-1) s else if kind = 4 then vsmul 3 h else vsmul (-3) h
  | .jhole => vadd (vsmul 2 (ev6 0)) (vadd (ev6 1) (ev6 4))
  | .fguard good => if good then vsmul (-1) (vadd (ev6 1) (ev6 4)) else vadd (ev6 1) (ev6 4)
  | .favoid => vadd (ev6 1) (ev6 4)
  | .drecv _ one _ _ _ _ => if one then vadd (ev6 1) (ev6 5) else vadd (ev6 1) (ev6 2)

def jleft : Aff := const (1 - gapv) - (3 : ℚ) • A - T
def jover : Aff := (3 : ℚ) • A - const 1 - T + (4 : ℚ) • Y

def rowRhs : LRow → Aff
  | .nonneg _ => zero
  | .incl _ => zero
  | .mono _ _ => zero
  | .boxTop => A
  | .firstCap => W
  | .lowCap => c.low - A
  | .firstSafeCap => Y - T
  | .ttOrd => zero
  | .ttSafe => zero
  | .ttCap => c.D - (2 : ℚ) • A
  | .gapCap => const (c.d - gapv)
  | .lowSafeCap => c.low - T
  | .lowSafeZero => zero
  | .dens => (if c.density = 1 then (1 : ℚ) else -1) • W
  | .dom k => c.dom.getD k zero
  | .pword py _ _ maj _ _ _ _ => (if py then Y else A) + maj
  | .recv _ _ _ _ _ _ _ _ _ maj _ _ _ _ => maj
  | .jguard kind =>
      if kind = 0 then (3 : ℚ) • W else if kind = 1 then (-3 : ℚ) • W else if kind = 2 then jleft
      else if kind = 3 then (-1 : ℚ) • jleft else if kind = 4 then jover else (-1 : ℚ) • jover
  | .jhole => (2 : ℚ) • c.D - const 1 + (2 : ℚ) • Y
  | .fguard good => if good then (-1 : ℚ) • W else W
  | .favoid => if c.fourA = 2 then (4 : ℚ) • A - const 1 + (2 : ℚ) • Y else const 1 - (5 : ℚ) • A - T
  | .drecv _ _ maj _ _ _ => maj

def rowOK : LRow → Bool
  | .nonneg i => decide (i < 6)
  | .incl i => decide (i < 3)
  | .mono _ which => decide (which < 2)
  | .boxTop | .firstCap | .lowCap | .firstSafeCap | .ttOrd | .ttSafe | .ttCap => true
  | .gapCap => c.gap
  | .lowSafeCap => !c.after
  | .lowSafeZero => c.after
  | .dens => decide (c.density = 1) || decide (c.density = 2)
  | .dom k => decide (k < c.dom.length)
  | .pword py qi counts maj gs gz g1 g2 =>
      decide (qi ≤ 3) && decide (counts.length = 3) && !(qi == 3 && c.after) &&
      leOK c.dom zero maj g1 &&
      (if qi = 0 then leOK c.dom (c.wclock counts - (LCert.Cc + (if py then Y else A))) maj g2
       else leOK c.dom T (c.time (qi - 1)) gs &&
         leOK c.dom (c.time (qi - 1)) (const 1 + (if py then Y else A)) gz &&
         leOK c.dom (c.wclock counts + c.time (qi - 1) - (const 1 + (if py then Y else A))) maj g2)
  | .recv sk sn dk dn ell k h eta cond maj g1 g2 g3 g4 =>
      c.blkOK sk sn && c.blkOK dk dn && decide (1 ≤ ell) && decide (eta ≤ 1) &&
      (if cond then !dk else (dk || sk || decide (eta = 1))) &&
      (let sh := (k : ℚ) • A + (h : ℚ) • Y + (eta : ℚ) • T
       let ctr := if cond then LCert.Cc else const 1
       let il := (ell : ℚ) • (c.blk sk sn).1 + sh
       let ir := (ell : ℚ) • (c.blk sk sn).2.1 + sh
       let rl := ctr - (c.blk dk dn).2.1
       let rr := ctr - (c.blk dk dn).1
       leOK c.dom (ir - il) maj g1 && leOK c.dom (ir - rl) maj g2 &&
       leOK c.dom (rr - il) maj g3 && leOK c.dom (rr - rl) maj g4)
  | .jguard kind =>
      c.gap && decide (kind ≤ 5) &&
      (if kind = 0 then decide (c.joined = 1)
       else if kind = 1 then decide (2 ≤ c.joined)
       else if kind = 2 then decide (c.joined = 2)
       else if kind = 3 then decide (3 ≤ c.joined)
       else if kind = 4 then decide (c.joined = 3) else decide (c.joined = 4))
  | .jhole => c.gap && decide (c.joined = 4)
  | .fguard good => if good then decide (2 ≤ c.fourA) else decide (c.fourA = 1)
  | .favoid => decide (2 ≤ c.fourA)
  | .drecv r one maj gg g1 g2 => decide (1 ≤ r) && decide (c.density = 2) &&
      (if one then leOK c.dom (const 1 - T) ((r : ℚ) • Y) gg && leOK c.dom W maj g1 &&
          leOK c.dom (W + (c.low - const 1 + (r : ℚ) • A)) maj g2
       else leOK c.dom (LCert.Cc - A) ((r : ℚ) • Y) gg && leOK c.dom W maj g1 &&
          leOK c.dom (W + (c.low - LCert.Cc + (r : ℚ) • A)) maj g2)

def rhsSum : List (ℚ × LRow) → Aff
  | [] => zero
  | (w, r) :: rest => w • c.rowRhs r + rhsSum rest

def vecSum : List (ℚ × LRow) → ℕ → ℚ
  | [], _ => 0
  | (w, r) :: rest, x => w * c.rowVec r x + vecSum rest x

def target : ℕ → ℚ := fun x => if x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 then 1 else 0

/-- **The checker.** -/
def ok : Bool :=
  decide (0 < c.alo) && decide (c.alo ≤ c.ahi) && decide (c.ahi ≤ c.d / 2) && decide (0 < c.tlo) &&
  decide (c.tlo ≤ c.thi) && decide (c.thi < c.d) && decide (0 < c.d) && decide (c.d ≤ 1 / 2) &&
  decide (c.joined ≤ 4) && decide (c.fourA ≤ 3) && decide (c.density ≤ 2) &&
  (c.joined == 0 || c.gap) && (!c.gap || decide (1 / 4 ≤ c.d)) &&
  c.rows.all (fun p => decide (0 ≤ p.1) && c.rowOK p.2) &&
  (List.range 6).all (fun x => decide (c.vecSum c.rows x = LCert.target x)) &&
  decide (c.rhsSum c.rows = const c.bound)

end LCert

end Leanify.ScalarR4
end

section
-- from `Leanify.ScalarR4.NSound`
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Leanify.ScalarR4
open Erdos361.W0Contract

/-- The six variables `(p, e, E, q, t, U)`. -/
def nx (M : Set ℝ) (a y d : ℝ) (x : ℕ) : ℝ :=
  if x = 0 then strip M a d else if x = 1 then intervalMass M y
  else if x = 2 then intervalMass M (d - y) else if x = 3 then strip (Jset M) a d
  else if x = 4 then intervalMass (Jset M) y else intervalMass (Jset M) (d - y)

/-- Source and branch facts for a two-strip certificate. -/
structure NFacts (M : Set ℝ) (τ a y : ℝ) (c : LCert) : Prop where
  W : WCtx M τ a
  ymem : y ∈ M
  ay : a ≤ y
  ymax : ∀ m ∈ M, y < m → m ≤ c.d - a → False
  dens1 : c.density = 1 → 2 * intervalMass M y ≤ y - a
  dens2 : c.density = 2 → y - a ≤ 2 * intervalMass M y
  gap : c.gap = true → ∀ m ∈ M, c.d - a ≤ m → m < 1 / 4 → False
  j1 : c.joined = 1 → 3 * intervalMass M y + intervalMass (Jset M) y ≤ 3 * (y - a)
  j2 : 2 ≤ c.joined → 3 * (y - a) ≤ 3 * intervalMass M y + intervalMass (Jset M) y
  j2' : c.joined = 2 → 3 * intervalMass M y + intervalMass (Jset M) y ≤ 3 / 4 - 3 * a - τ
  j3 : 3 ≤ c.joined → 3 / 4 - 3 * a - τ ≤ 3 * intervalMass M y + intervalMass (Jset M) y
  j3' : c.joined = 3 → 3 * (intervalMass M y + intervalMass (Jset M) y) ≤ 3 * a - 1 - τ + 4 * y
  j4 : c.joined = 4 → 3 * a - 1 - τ + 4 * y ≤ 3 * (intervalMass M y + intervalMass (Jset M) y) ∧
    2 * strip M a c.d + intervalMass M y + intervalMass (Jset M) y ≤ 2 * c.d - 1 + 2 * y
  f1 : c.fourA = 1 → intervalMass M y + intervalMass (Jset M) y ≤ y - a
  f2 : 2 ≤ c.fourA → y - a ≤ intervalMass M y + intervalMass (Jset M) y
  f2' : c.fourA = 2 → intervalMass M y + intervalMass (Jset M) y ≤ 4 * a - 1 + 2 * y
  f3 : c.fourA = 3 → intervalMass M y + intervalMass (Jset M) y ≤ 1 - 5 * a - τ

/-- Real facts from the two-strip polygon. -/
structure NDom (c : LCert) (a τ y : ℝ) : Prop where
  aτ : a ≤ τ
  a3 : (c.d : ℝ) / 3 ≤ a
  a2 : a ≤ (c.d : ℝ) / 2
  τy : τ ≤ y
  ay : a + y ≤ c.d
  y2 : (c.d : ℝ) / 2 ≤ y
  before : c.after = false → τ + y ≤ c.d
  after : c.after = true → c.d ≤ τ + y

theorem ndom {c : LCert} {a τ y : ℝ} (hD : domHolds c.dom a τ y) : NDom c a τ y := by
  have hm : ∀ g ∈ ([Aff.A - Aff.const c.alo, Aff.const c.ahi - Aff.A, Aff.T - Aff.const c.tlo,
      Aff.const c.thi - Aff.T, Aff.T - Aff.A, Aff.A - Aff.const (c.d / 3),
      Aff.const (c.d / 2) - Aff.A, Aff.Y - Aff.T, Aff.const c.d - Aff.A - Aff.Y,
      Aff.Y - Aff.const (c.d / 2)] : List Aff), 0 ≤ g.ev a τ y := fun g hg =>
    hD g (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hg)))))
  have hb : 0 ≤ (if c.after then Aff.T + Aff.Y - Aff.const c.d
      else Aff.const c.d - Aff.T - Aff.Y).ev a τ y :=
    hD _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Aff.ev_sub, Aff.ev_add, Aff.ev_A, Aff.ev_T, Aff.ev_Y, Aff.ev_const] at hm
  obtain ⟨-, -, -, -, h5, h6, h7, h8, h9, h10⟩ := hm
  push_cast at h6 h7 h10
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro h; rw [h] at hb; simp at hb; linarith
  · intro h; rw [h] at hb; simp at hb; linarith

section
variable {M : Set ℝ} {τ a y : ℝ} {c : LCert} (H : NFacts M τ a y c)
  (hD : domHolds c.dom a τ y)
include H hD

theorem nF_tail : intervalMass M (c.d - a) = intervalMass M y := by
  have hN := ndom hD
  apply le_antisymm _ (intervalMass_mono _ (by linarith [hN.ay]))
  apply ENNReal.toReal_mono (vol_inter_Icc_ne_top _ _) (measure_mono _)
  rintro x ⟨hx, h1, h2⟩
  refine ⟨hx, h1, ?_⟩
  by_contra hc; push Not at hc
  exact H.ymax x hx hc h2

theorem nT_tail : intervalMass (Jset M) (c.d - a) = intervalMass (Jset M) y := by
  have hN := ndom hD
  apply le_antisymm _ (intervalMass_mono _ (by linarith [hN.ay]))
  apply ENNReal.toReal_mono (vol_inter_Icc_ne_top _ _) (measure_mono _)
  rintro x ⟨hx, h1, h2⟩
  refine ⟨hx, h1, ?_⟩
  by_contra hc; push Not at hc
  exact H.ymax x hx.1 hc h2

theorem nFd : intervalMass M c.d = strip M a c.d + intervalMass M y := by
  rw [H.W.F_split c.d, nF_tail H hD]; ring

theorem nTd : intervalMass (Jset M) c.d = strip (Jset M) a c.d + intervalMass (Jset M) y := by
  rw [H.W.T_split c.d, nT_tail H hD]; ring

/-- Period-`a` profiles at `y` and `d - y`. -/
theorem nPa (X : Set ℝ) (hX : X = M ∨ X = Jset M) {s : ℝ} (hs : s - a ≤ a) :
    strip X a s = intervalMass X s := by
  rcases hX with rfl | rfl
  · have := H.W.F_split s; rw [H.W.F_small hs] at this; linarith
  · have := H.W.T_split s; rw [H.W.T_small (le_trans hs (ndom hD).aτ)] at this; linarith

theorem ntimes : 0 ≤ c.d - y ∧ c.d - y ≤ y ∧ y - a ≤ a ∧ c.d - y - a ≤ a ∧ c.d - 2 * y ≤ 0 ∧
    a ≤ c.d - y := by
  have hN := ndom hD
  refine ⟨by linarith [hN.ay, H.W.apos], by linarith [hN.y2], by linarith [hN.ay, hN.a3],
    by linarith [hN.y2, hN.a3, hN.a2], by linarith [hN.y2], by linarith [hN.ay]⟩

theorem nprof :
    strip M a y = intervalMass M y ∧ strip M a (c.d - y) = intervalMass M (c.d - y) ∧
    strip (Jset M) a y = intervalMass (Jset M) y ∧
    strip (Jset M) a (c.d - y) = intervalMass (Jset M) (c.d - y) ∧
    strip M y c.d = strip M a c.d + intervalMass M y - intervalMass M (c.d - y) ∧
    strip M y y = intervalMass M y ∧ strip M y (c.d - y) = intervalMass M (c.d - y) ∧
    strip (Jset M) y c.d = strip (Jset M) a c.d + intervalMass (Jset M) y -
      intervalMass (Jset M) (c.d - y) ∧
    strip (Jset M) y y = intervalMass (Jset M) y ∧
    strip (Jset M) y (c.d - y) = intervalMass (Jset M) (c.d - y) := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ntimes H hD
  have hy0 : 0 ≤ y := le_trans H.W.apos.le H.ay
  have sM := fun s => split_mass H.W.Mm H.W.C.nonneg hy0 s
  have sJ := fun s => split_mass H.W.Jm H.W.J0 hy0 s
  have F0 : ∀ x, x ≤ 0 → intervalMass M x = 0 := fun x hx => H.W.F_small (by linarith [H.W.apos])
  have T0 : ∀ x, x ≤ 0 → intervalMass (Jset M) x = 0 :=
    fun x hx => H.W.T_small (by linarith [H.W.C.τpos])
  refine ⟨nPa H hD M (Or.inl rfl) t3, nPa H hD M (Or.inl rfl) t4, nPa H hD _ (Or.inr rfl) t3,
    nPa H hD _ (Or.inr rfl) t4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := sM c.d; rw [nFd H hD] at this; linarith
  · have := sM y; rw [sub_self, F0 0 le_rfl] at this; linarith
  · have := sM (c.d - y); rw [show c.d - y - y = c.d - 2 * y by ring, F0 _ t5] at this; linarith
  · have := sJ c.d; rw [nTd H hD] at this; linarith
  · have := sJ y; rw [sub_self, T0 0 le_rfl] at this; linarith
  · have := sJ (c.d - y); rw [show c.d - y - y = c.d - 2 * y by ring, T0 _ t5] at this; linarith

/-- Two translated copies in the top strip. -/
theorem ntt (kind : Bool) :
    intervalMass (Xk M kind) y + intervalMass (Xk M kind) (c.d - y) ≤ strip (Xk M kind) a c.d ∧
    intervalMass (Xk M kind) y + intervalMass (Xk M kind) (c.d - y) ≤ c.d - 2 * a := by
  have hN := ndom hD
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ntimes H hD
  set st : ℝ := if kind then τ else a
  have hst : a ≤ st := by simp only [st]; split_ifs; exacts [hN.aτ, le_rfl]
  have hstd : 0 ≤ st := le_trans H.W.apos.le hst
  -- masses as intervals from the actual start
  have hm1 : intervalMass (Xk M kind) y = ivm (Xk M kind) st y := by
    cases kind
    · exact H.W.F_eq H.ay
    · exact H.W.T_eq hN.τy
  have hm2 : intervalMass (Xk M kind) (c.d - y) ≤ ivm (Xk M kind) st (c.d - y) := by
    cases kind
    · exact (H.W.F_eq t6).le
    · by_cases h : τ ≤ c.d - y
      · exact (H.W.T_eq h).le
      · push Not at h
        show intervalMass (Jset M) (c.d - y) ≤ _
        rw [H.W.T_small h.le]; exact ivm_nonneg _ _ _
  set S1 := {x : ℝ | x - a ∈ Xk M kind ∩ Icc st y}
  set S2 := {x : ℝ | x - y ∈ Xk M kind ∩ Icc st (c.d - y)}
  have hS2m : MeasurableSet S2 :=
    ((H.W.Xm kind).inter measurableSet_Icc).preimage (measurable_id.sub_const _)
  have hv1 : volume S1 = volume (Xk M kind ∩ Icc st y) := vol_preimage_sub_const _ _
  have hv2 : volume S2 = volume (Xk M kind ∩ Icc st (c.d - y)) := vol_preimage_sub_const _ _
  have hint : S1 ∩ S2 ⊆ {a + y} := by
    rintro x ⟨⟨_, h1, h2⟩, ⟨_, h3, h4⟩⟩
    simp only [mem_singleton_iff]; linarith
  have hnull : volume (S1 ∩ S2) = 0 := measure_mono_null hint Real.volume_singleton
  have hS : S1 ∪ S2 ⊆ Xk M kind ∩ Icc (2 * a) c.d := by
    rintro x (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
    · refine ⟨?_, by linarith, by linarith⟩
      have := H.W.Xadd kind hx H.W.amem; rwa [sub_add_cancel] at this
    · refine ⟨?_, by linarith, by linarith⟩
      have := H.W.Xadd kind hx H.ymem; rwa [sub_add_cancel] at this
  have key := measure_union_add_inter S1 hS2m (μ := volume)
  rw [hnull, add_zero, hv1, hv2] at key
  have hle := measure_mono (μ := volume) hS
  rw [key] at hle
  have hsum := ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) hle
  rw [ENNReal.toReal_add (vol_Icc_inter_ne_top _ _ _) (vol_Icc_inter_ne_top _ _ _)] at hsum
  have htop : ivm (Xk M kind) (2 * a) c.d ≤ strip (Xk M kind) a c.d := by
    rw [← H.W.prof_eq_exact kind]
    exact ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _)
      (measure_mono (inter_subset_inter_right _ (Icc_subset_Icc (by linarith [hN.a3]) le_rfl)))
  have hcap := ivm_le_len (Xk M kind) (show 2 * a ≤ c.d by linarith [hN.a2])
  unfold ivm at hm1 hm2 htop hcap
  constructor <;> linarith

theorem dlv (v w : ℕ → ℚ) : dotw (LCert.vadd v w) 6 (nx M a y c.d) =
    dotw v 6 (nx M a y c.d) + dotw w 6 (nx M a y c.d) := dotw_add v w _ _
theorem dls (k : ℚ) (v : ℕ → ℚ) : dotw (LCert.vsmul k v) 6 (nx M a y c.d) =
    k * dotw v 6 (nx M a y c.d) := dotw_smul k v _ _

theorem dot6 {i : ℕ} (hi : i < 6) : dotw (LCert.ev6 i) 6 (nx M a y c.d) = nx M a y c.d i :=
  dotw_ind hi _

/-- Block values are bounded by interval masses. -/
theorem nblk (q : Bool) (name : ℕ) (hb : c.blkOK q name = true) (hgd : c.gap = true → (1 / 4 : ℝ) ≤ c.d) :
    dotw (c.blk q name).2.2 6 (nx M a y c.d) ≤
      ivm (Xk M q) ((c.blk q name).1.ev a τ y) ((c.blk q name).2.1.ev a τ y) ∧
    (c.blk q name).1.ev a τ y ≤ (c.blk q name).2.1.ev a τ y := by
  have hN := ndom hD
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ntimes H hD
  simp only [LCert.blkOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hb
  obtain ⟨hn, hq⟩ := hb
  have hd2 : (c.d : ℝ) ≥ 0 := by linarith [hN.a3, hN.a2]
  -- top block
  have htop : ∀ kind : Bool,
      strip (Xk M kind) a c.d ≤ ivm (Xk M kind) (if c.gap then (1 / 4 : ℝ) else c.d - a) c.d ∧
      (if c.gap then (1 / 4 : ℝ) else c.d - a) ≤ c.d := by
    intro kind
    by_cases hg : c.gap = true
    · simp only [hg, ↓reduceIte]
      refine ⟨?_, hgd hg⟩
      unfold strip ivm
      apply ENNReal.toReal_mono (vol_Icc_inter_ne_top _ _ _) (measure_mono _)
      rintro x ⟨hx, h1, h2⟩
      refine ⟨hx, ?_, h2⟩
      by_contra hc; push Not at hc
      exact H.gap hg x (H.W.XM kind hx) (by linarith) hc
    · simp only [Bool.not_eq_true] at hg
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(H.W.prof_eq_exact kind).ge, by linarith [H.W.apos]⟩
  have e1 := fun (k : ℕ) (hk : k < 6) => dot6 H hD hk
  interval_cases name <;> cases q <;>
    simp only [LCert.blk, LCert.D, LCert.low, LCert.vadd, LCert.vsmul, Bool.false_eq_true,
      ↓reduceIte, Aff.ev_const, Aff.ev_sub, Aff.ev_A, Aff.ev_T, Aff.ev_Y, zero_add] at hq ⊢
  · -- top, ordinary
    rw [e1 0 (by norm_num)]
    have := htop false
    simp only [apply_ite (fun (x : Aff) => x.ev a τ y), Aff.ev_const, Aff.ev_sub, Aff.ev_A] at this ⊢
    simp only [nx, LCert.gapv, ↓reduceIte]
    push_cast at this ⊢
    exact this
  · rw [e1 3 (by norm_num)]
    have := htop true
    simp only [apply_ite (fun (x : Aff) => x.ev a τ y), Aff.ev_const, Aff.ev_sub, Aff.ev_A] at this ⊢
    simp only [nx, LCert.gapv, ↓reduceIte]
    push_cast at this ⊢
    exact this
  · rw [e1 1 (by norm_num)]; exact ⟨(H.W.F_eq H.ay).le, H.ay⟩
  · rw [e1 4 (by norm_num)]; exact ⟨(H.W.T_eq hN.τy).le, hN.τy⟩
  · rw [e1 2 (by norm_num)]; exact ⟨(H.W.F_eq t6).le, t6⟩
  · have hb := hN.before (by simpa using hq)
    rw [e1 5 (by norm_num)]; exact ⟨(H.W.T_eq (by linarith)).le, by linarith⟩
  · rw [dlv H hD, dls H hD, e1 1 (by norm_num), e1 2 (by norm_num)]
    have := mass_diff H.W H.W.Mm t1 t2
    refine ⟨?_, t2⟩
    simp only [nx, Xk, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero]
    unfold ivm at this ⊢; push_cast; norm_num; linarith
  · have hb := hN.before (by simpa using hq)
    rw [dlv H hD, dls H hD, e1 4 (by norm_num), e1 5 (by norm_num)]
    have := mass_diff H.W H.W.Jm t1 t2
    refine ⟨?_, t2⟩
    simp only [nx, Xk, ↓reduceIte]
    unfold ivm at this ⊢; push_cast; norm_num; linarith
  · rw [dlv H hD, e1 0 (by norm_num), e1 1 (by norm_num)]
    have := H.W.F_eq (s := c.d) (by linarith [hN.a2])
    rw [nFd H hD] at this
    refine ⟨?_, by linarith [hN.a2]⟩
    simp only [nx, Xk, Bool.false_eq_true, ↓reduceIte]
    unfold ivm; norm_num; linarith
  · rw [dlv H hD, e1 3 (by norm_num), e1 4 (by norm_num)]
    have := H.W.T_eq (s := c.d) (by linarith [hN.ay, hN.τy, H.W.apos])
    rw [nTd H hD] at this
    refine ⟨?_, by linarith [hN.ay, hN.τy, H.W.apos]⟩
    simp only [nx, Xk, ↓reduceIte]
    unfold ivm; norm_num; linarith

theorem nx_vals :
    nx M a y c.d 0 = strip M a c.d ∧ nx M a y c.d 1 = intervalMass M y ∧
    nx M a y c.d 2 = intervalMass M (c.d - y) ∧ nx M a y c.d 3 = strip (Jset M) a c.d ∧
    nx M a y c.d 4 = intervalMass (Jset M) y ∧ nx M a y c.d 5 = intervalMass (Jset M) (c.d - y) := by
  simp [nx]

/-- Dense conductor / unit receivers (DR). -/
theorem ndr (r : ℕ) (hr : 1 ≤ r) (hdn : y - a ≤ 2 * intervalMass M y) (one : Bool)
    (hg : (if one then 1 - τ else 1 - τ - a) ≤ r * y) :
    intervalMass M y + (if one then intervalMass (Jset M) (c.d - y) else intervalMass M (c.d - y)) ≤
      (y - a) + max 0 ((c.d - y) - (if one then 1 else 1 - τ) + r * a) := by
  have hN := ndom hD
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ntimes H hD
  have hgr := H.W.dense_growth H.ymem H.ay r hr
  have hFy := H.W.F_eq H.ay
  have hFy' : ivm M a y = intervalMass M y := hFy.symm
  rw [hFy', min_eq_left (by linarith)] at hgr
  set I := iterSum r (M ∩ Icc a y)
  have hbox := H.W.dense_img_sub (y := y) hr (sh := 0) H.W.C.zero
  have hIi : I ⊆ Icc (r * a) (r * y) := by
    intro x hx
    have := hbox (show x - 0 ∈ I by rwa [sub_zero])
    exact ⟨by linarith [this.2.1], by linarith [this.2.2]⟩
  have hIM : I ⊆ M := fun x hx => (hbox (show x - 0 ∈ I by rwa [sub_zero])).1
  have hra : (0 : ℝ) ≤ r * a := mul_nonneg (Nat.cast_nonneg r) H.W.apos.le
  cases one
  · simp only [Bool.false_eq_true, ↓reduceIte] at hg ⊢
    set R' := {x : ℝ | 1 - τ - x ∈ M ∩ Icc a (c.d - y)}
    have hR'm : MeasurableSet R' :=
      (H.W.Mm.inter measurableSet_Icc).preimage (measurable_const.sub measurable_id)
    have hR'i : R' ⊆ Icc (1 - τ - (c.d - y)) (1 - τ - a) := by
      intro x hx; obtain ⟨_, b1, b2⟩ := hx; exact ⟨by linarith, by linarith⟩
    have hnull : volume (I ∩ R') = 0 := by
      apply measure_mono_null _ H.W.C.overlap_null
      rintro x ⟨hx1, hx2, -⟩; exact ⟨hIM hx1, hx2⟩
    have hb := hull_bound hR'm hIi hR'i (by linarith) hnull
    rw [vol_reflect_gen, max_eq_left hg] at hb
    have hE := H.W.F_eq t6
    rcases le_total (r * a) (1 - τ - (c.d - y)) with hm | hm
    · rw [min_eq_left hm] at hb
      have := le_max_left 0 ((c.d - y) - (1 - τ) + r * a)
      push_cast at hgr ⊢; linarith
    · rw [min_eq_right hm] at hb
      have := le_max_right 0 ((c.d - y) - (1 - τ) + r * a)
      push_cast at hgr ⊢; linarith
  · simp only [↓reduceIte] at hg ⊢
    by_cases hτu : τ ≤ c.d - y
    · set R' := {x : ℝ | 1 - x ∈ Jset M ∩ Icc τ (c.d - y)}
      have hR'm : MeasurableSet R' :=
        (H.W.Jm.inter measurableSet_Icc).preimage (measurable_const.sub measurable_id)
      have hR'i : R' ⊆ Icc (1 - (c.d - y)) (1 - τ) := by
        intro x hx; obtain ⟨_, b1, b2⟩ := hx; exact ⟨by linarith, by linarith⟩
      have hnull : volume (I ∩ R') = 0 := by
        apply measure_mono_null _ measure_empty
        rintro x ⟨hx1, hx2, -⟩
        exact hx2.2 (by rw [sub_sub_cancel]; exact hIM hx1)
      have hb := hull_bound hR'm hIi hR'i (by linarith) hnull
      rw [vol_reflect_gen, max_eq_left hg] at hb
      have hU := H.W.T_eq hτu
      rcases le_total (r * a) (1 - (c.d - y)) with hm | hm
      · rw [min_eq_left hm] at hb
        have := le_max_left 0 ((c.d - y) - 1 + r * a)
        push_cast at hgr ⊢; linarith
      · rw [min_eq_right hm] at hb
        have := le_max_right 0 ((c.d - y) - 1 + r * a)
        push_cast at hgr ⊢; linarith
    · push Not at hτu
      rw [H.W.T_small hτu.le]
      have := ivm_le_len M H.ay
      unfold ivm at this
      have := le_max_left 0 ((c.d - y) - 1 + r * a)
      linarith

theorem ntime_ev (i : ℕ) : (c.time i).ev a τ y =
    if i = 0 then (c.d : ℝ) else if i = 1 then y else c.d - y := by
  unfold LCert.time LCert.D LCert.low; split_ifs <;> simp

/-- Word values at the clocks `(d, y, d-y)`. -/
theorem nword (py : Bool) (counts : List ℕ) :
    dotw (LCert.wvec py counts) 6 (nx M a y c.d) =
      (([List.replicate (counts.getD 0 0) (c.d : ℝ), List.replicate (counts.getD 1 0) y,
        List.replicate (counts.getD 2 0) (c.d - y)].flatten).map
        (strip M (if py then y else a))).sum ∧
    (([List.replicate (counts.getD 0 0) (c.d : ℝ), List.replicate (counts.getD 1 0) y,
        List.replicate (counts.getD 2 0) (c.d - y)].flatten)).sum = (c.wclock counts).ev a τ y := by
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := nx_vals H hD
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := nprof H hD
  have e := fun (k : ℕ) (hk : k < 6) => dot6 H hD hk
  constructor
  · unfold LCert.wvec
    have h3 : ∀ (k0 k1 k2 : ℚ) (u v w : ℕ → ℚ), dotw (fun x => k0 * u x + k1 * v x + k2 * w x) 6
        (nx M a y c.d) = k0 * dotw u 6 (nx M a y c.d) + k1 * dotw v 6 (nx M a y c.d) +
          k2 * dotw w 6 (nx M a y c.d) := by
      intro k0 k1 k2 u v w
      rw [show (fun x => k0 * u x + k1 * v x + k2 * w x) = fun x => (k0 * u x + k1 * v x) + k2 * w x
        from rfl, dotw_add, dotw_add, dotw_smul, dotw_smul, dotw_smul]
    rw [h3]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
      List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    cases py
    · simp only [LCert.ordv, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero]
      rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), v0, v1, v2]
      try simp only [p1, p2]
      push_cast; ring
    · simp only [LCert.ordv, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero]
      rw [dlv H hD, dlv H hD, dls H hD, e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num),
        v0, v1, v2]
      try simp only [p5, p6, p7]
      push_cast; ring
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, LCert.wclock, Aff.ev_add, Aff.ev_smul, ntime_ev H hD]
    simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.cast_ofNat]
    norm_num; ring

theorem nsafe (py : Bool) {i : ℕ} (hi : i < 3) :
    dotw (LCert.safev py i) 6 (nx M a y c.d) =
      strip (Jset M) (if py then y else a) ((c.time i).ev a τ y) := by
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := nx_vals H hD
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := nprof H hD
  have e := fun (k : ℕ) (hk : k < 6) => dot6 H hD hk
  rw [ntime_ev H hD]
  interval_cases i <;> cases py <;>
    simp only [LCert.safev, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero,
      show (3 : ℕ) + 1 = 4 by rfl, show (3 : ℕ) + 2 = 5 by rfl]
  · rw [e 3 (by norm_num), v3]
  · rw [dlv H hD, dlv H hD, dls H hD, e 3 (by norm_num), e 4 (by norm_num), e 5 (by norm_num), v3,
      v4, v5, p8]; push_cast; ring
  · rw [e 4 (by norm_num), v4, p3]
  · rw [e 4 (by norm_num), v4, p9]
  · norm_num; rw [e 5 (by norm_num), v5, p4]
  · norm_num; rw [e 5 (by norm_num), v5, p10]

theorem nrow_sound (hok4 : c.gap = true → (1 / 4 : ℝ) ≤ c.d) (hfa : c.fourA ≤ 3) (r : LRow)
    (hr : c.rowOK r = true) :
    dotw (c.rowVec r) 6 (nx M a y c.d) ≤ (c.rowRhs r).ev a τ y := by
  have hN := ndom hD
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ntimes H hD
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := nx_vals H hD
  have e := fun (k : ℕ) (hk : k < 6) => dot6 H hD hk
  have hW : (LCert.W).ev a τ y = y - a := by simp [LCert.W]
  have hlow : (c.low).ev a τ y = c.d - y := by simp [LCert.low]
  have hFy := H.W.F_eq H.ay
  have hTy := H.W.T_eq hN.τy
  have hFE := H.W.F_eq t6
  have tf := H.W.T_le_F
  have nnF := fun s => intervalMass_nonneg M s
  have nnT := fun s => intervalMass_nonneg (Jset M) s
  have nnP := strip_nonneg (X := M) (h := a) c.d
  have nnQ := strip_nonneg (X := Jset M) (h := a) c.d
  have tt0 := ntt H hD false
  have tt1 := ntt H hD true
  simp only [Xk, Bool.false_eq_true, ↓reduceIte] at tt0 tt1
  cases r with
  | nonneg i =>
    simp only [LCert.rowOK, decide_eq_true_eq] at hr
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_zero, dls H hD, e i hr]
    interval_cases i <;> simp only [nx, ↓reduceIte] <;> norm_num <;> linarith [nnF y, nnF (c.d - y),
      nnT y, nnT (c.d - y)]
  | incl i =>
    simp only [LCert.rowOK, decide_eq_true_eq] at hr
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_zero, dlv H hD, dls H hD, e i (by omega),
      e (3 + i) (by omega)]
    interval_cases i <;> simp only [nx, ↓reduceIte] <;> norm_num
    · have : strip (Jset M) a c.d ≤ strip M a c.d :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
          (measure_mono inter_subset_right))
          (measure_mono (inter_subset_inter_left _ (Jset_subset H.W.C.toMon)))
      linarith
    · linarith [tf y]
    · linarith [tf (c.d - y)]
  | mono q which =>
    simp only [LCert.rowOK, decide_eq_true_eq] at hr
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_zero, dlv H hD, dls H hD]
    have hm1 : intervalMass M (c.d - y) ≤ intervalMass M y := intervalMass_mono _ t2
    have hm2 : intervalMass (Jset M) (c.d - y) ≤ intervalMass (Jset M) y := intervalMass_mono _ t2
    interval_cases which <;> cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      norm_num <;> rw [e _ (by norm_num), e _ (by norm_num)] <;> simp only [nx, ↓reduceIte] <;>
      norm_num <;> linarith [tt0.1, tt1.1, nnF (c.d - y), nnT (c.d - y)]
  | boxTop =>
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_A, e 0 (by norm_num), v0]
    exact H.W.C.P_le_h H.W.amem H.W.apos _
  | firstCap =>
    simp only [LCert.rowVec, LCert.rowRhs, hW, e 1 (by norm_num), v1]
    have := ivm_le_len M H.ay; unfold ivm at this; linarith
  | lowCap =>
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_sub, hlow, Aff.ev_A, e 2 (by norm_num), v2]
    have := ivm_le_len M t6; unfold ivm at this; linarith
  | firstSafeCap =>
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_sub, Aff.ev_Y, Aff.ev_T, e 4 (by norm_num), v4]
    have := ivm_le_len (Jset M) hN.τy; unfold ivm at this; linarith
  | ttOrd =>
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_zero, dlv H hD, dls H hD, e 0 (by norm_num),
      e 1 (by norm_num), e 2 (by norm_num), v0, v1, v2]
    push_cast; linarith [tt0.1]
  | ttSafe =>
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_zero, dlv H hD, dls H hD, e 3 (by norm_num),
      e 4 (by norm_num), e 5 (by norm_num), v3, v4, v5]
    push_cast; linarith [tt1.1]
  | ttCap =>
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_sub, Aff.ev_smul, Aff.ev_A, LCert.D, Aff.ev_const,
      dlv H hD, e 1 (by norm_num), e 2 (by norm_num), v1, v2]
    push_cast; linarith [tt0.2]
  | gapCap =>
    simp only [LCert.rowOK] at hr
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_const, e 0 (by norm_num), v0]
    have hb := nblk H hD false 0 (by simp [LCert.blkOK]) hok4
    simp only [LCert.blk, hr, ↓reduceIte, LCert.D, LCert.gapv, Aff.ev_const] at hb
    have h0 := e 0 (by norm_num)
    rw [v0] at h0
    have := ivm_le_len (Xk M false) hb.2
    unfold LCert.gapv; push_cast at hb this ⊢; linarith [hb.1]
  | lowSafeCap =>
    simp only [LCert.rowOK, Bool.not_eq_true'] at hr
    have hb := hN.before hr
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_sub, hlow, Aff.ev_T, e 5 (by norm_num), v5]
    rw [H.W.T_eq (by linarith)]
    have := ivm_le_len (Jset M) (show τ ≤ c.d - y by linarith); unfold ivm at this; linarith
  | lowSafeZero =>
    simp only [LCert.rowOK] at hr
    have hb := hN.after hr
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_zero, e 5 (by norm_num), v5]
    rw [H.W.T_small (by linarith)]
  | dens =>
    simp only [LCert.rowOK, Bool.or_eq_true, decide_eq_true_eq] at hr
    simp only [LCert.rowVec, LCert.rowRhs, dls H hD, e 1 (by norm_num), v1, Aff.ev_smul, hW]
    rcases hr with h | h
    · have := H.dens1 h; simp [h]; linarith
    · have := H.dens2 h; simp [h]; linarith
  | dom k =>
    simp only [LCert.rowOK, decide_eq_true_eq] at hr
    simp only [LCert.rowVec, LCert.rowRhs]
    rw [show dotw LCert.vz 6 (nx M a y c.d) = 0 from dotw_zero _ _]
    rw [List.getD_eq_getElem _ _ hr]
    exact hD _ (List.getElem_mem hr)
  | jguard kind =>
    simp only [LCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hg, hk⟩, hc⟩ := hr
    simp only [LCert.rowVec, LCert.rowRhs]
    have hs : dotw (LCert.vadd (LCert.vsmul 3 (LCert.ev6 1)) (LCert.ev6 4)) 6 (nx M a y c.d) =
        3 * intervalMass M y + intervalMass (Jset M) y := by
      rw [dlv H hD, dls H hD, e 1 (by norm_num), e 4 (by norm_num), v1, v4]; push_cast; ring
    have hh : dotw (LCert.vadd (LCert.ev6 1) (LCert.ev6 4)) 6 (nx M a y c.d) =
        intervalMass M y + intervalMass (Jset M) y := by
      rw [dlv H hD, e 1 (by norm_num), e 4 (by norm_num), v1, v4]
    have hjl : (LCert.jleft).ev a τ y = 3 / 4 - 3 * a - τ := by
      simp [LCert.jleft, LCert.gapv]; norm_num
    have hjo : (LCert.jover).ev a τ y = 3 * a - 1 - τ + 4 * y := by simp [LCert.jover]
    interval_cases kind <;> simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero] at hc ⊢ <;>
      norm_num at hc ⊢
    · rw [hs]; simp only [Aff.ev_smul, hW]; push_cast; linarith [H.j1 hc]
    · rw [dls H hD, hs]; simp only [Aff.ev_smul, hW]; push_cast; linarith [H.j2 hc]
    · rw [hs, hjl]; exact H.j2' hc
    · rw [dls H hD, hs]; simp only [Aff.ev_smul, hjl]; push_cast; linarith [H.j3 hc]
    · rw [dls H hD, hh, hjo]; push_cast; linarith [H.j3' hc]
    · rw [dls H hD, hh]; simp only [Aff.ev_smul, hjo]; push_cast; linarith [(H.j4 hc).1]
  | jhole =>
    simp only [LCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [LCert.rowVec, LCert.rowRhs, dlv H hD, dls H hD, e 0 (by norm_num), e 1 (by norm_num),
      e 4 (by norm_num), v0, v1, v4, Aff.ev_add, Aff.ev_sub, Aff.ev_smul, LCert.D, Aff.ev_const,
      Aff.ev_Y]
    push_cast; linarith [(H.j4 hr.2).2]
  | fguard good =>
    simp only [LCert.rowVec, LCert.rowRhs]
    have hh : dotw (LCert.vadd (LCert.ev6 1) (LCert.ev6 4)) 6 (nx M a y c.d) =
        intervalMass M y + intervalMass (Jset M) y := by
      rw [dlv H hD, e 1 (by norm_num), e 4 (by norm_num), v1, v4]
    cases good
    · simp only [LCert.rowOK, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hr ⊢
      rw [hh, hW]; exact H.f1 hr
    · simp only [LCert.rowOK, ↓reduceIte, decide_eq_true_eq] at hr ⊢
      rw [dls H hD, hh]; simp only [Aff.ev_smul, hW]; push_cast; linarith [H.f2 hr]
  | favoid =>
    simp only [LCert.rowOK, decide_eq_true_eq] at hr
    simp only [LCert.rowVec, LCert.rowRhs, dlv H hD, e 1 (by norm_num), e 4 (by norm_num), v1, v4]
    by_cases h2 : c.fourA = 2
    · simp only [h2, ↓reduceIte, Aff.ev_add, Aff.ev_sub, Aff.ev_smul, Aff.ev_A, Aff.ev_const,
        Aff.ev_Y]
      push_cast; linarith [H.f2' h2]
    · have h3 : c.fourA = 3 := by omega
      simp only [h2, ↓reduceIte, Aff.ev_sub, Aff.ev_smul, Aff.ev_A, Aff.ev_const, Aff.ev_T]
      push_cast; linarith [H.f3 h3]
  | drecv rr one maj gg g1 g2 =>
    simp only [LCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hr1, hd2⟩, hrest⟩ := hr
    have hdn := H.dens2 hd2
    simp only [LCert.rowVec, LCert.rowRhs]
    cases one
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest ⊢
      obtain ⟨⟨hgg, h1⟩, h2⟩ := hrest
      have eg := leOK_sound hgg hD
      have e1 := leOK_sound h1 hD
      have e2 := leOK_sound h2 hD
      simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, LCert.Cc, LCert.W, LCert.low, Aff.ev_const,
        Aff.ev_A, Aff.ev_T, Aff.ev_Y] at eg e1 e2
      have := ndr H hD rr hr1 hdn false (by simp only [Bool.false_eq_true, ↓reduceIte]; push_cast at eg; linarith)
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [dlv H hD, e 1 (by norm_num), e 2 (by norm_num), v1, v2]
      have hm := max_le_maj (by push_cast at e1 ⊢; linarith) (by push_cast at e2 ⊢; linarith :
        (c.d - y) - (1 - τ) + rr * a ≤ maj.ev a τ y - (y - a))
      push_cast at e1 e2 hm this ⊢
      rcases le_total 0 ((c.d - y) - (1 - τ) + rr * a) with q1 | q1
      · rw [max_eq_right q1] at this hm; linarith
      · rw [max_eq_left q1] at this hm; linarith
    · simp only [↓reduceIte, Bool.and_eq_true] at hrest ⊢
      obtain ⟨⟨hgg, h1⟩, h2⟩ := hrest
      have eg := leOK_sound hgg hD
      have e1 := leOK_sound h1 hD
      have e2 := leOK_sound h2 hD
      simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, LCert.W, LCert.low, Aff.ev_const,
        Aff.ev_A, Aff.ev_T, Aff.ev_Y] at eg e1 e2
      have := ndr H hD rr hr1 hdn true (by simp only [↓reduceIte]; push_cast at eg; linarith)
      simp only [↓reduceIte] at this
      rw [dlv H hD, e 1 (by norm_num), e 5 (by norm_num), v1, v5]
      push_cast at e1 e2 this ⊢
      rcases le_total 0 ((c.d - y) - 1 + rr * a) with q1 | q1
      · rw [max_eq_right q1] at this; linarith
      · rw [max_eq_left q1] at this; linarith
  | pword py qi counts maj gs gz g1 g2 =>
    simp only [LCert.rowOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨hqi, hlen⟩, -⟩, h1⟩, hrest⟩ := hr
    have e1 := leOK_sound h1 hD
    simp only [Aff.ev_zero] at e1
    set hh : ℝ := if py then y else a with hhdef
    have hhv : hh ∈ M ∧ 0 < hh := by
      rw [hhdef]; split_ifs
      · exact ⟨H.ymem, lt_of_lt_of_le H.W.apos H.ay⟩
      · exact ⟨H.W.amem, H.W.apos⟩
    have hper : (if py then Aff.Y else Aff.A).ev a τ y = hh := by
      rw [hhdef]; split_ifs <;> simp
    obtain ⟨hw1, hw2⟩ := nword H hD py counts
    set L := [List.replicate (counts.getD 0 0) (c.d : ℝ), List.replicate (counts.getD 1 0) y,
      List.replicate (counts.getD 2 0) (c.d - y)].flatten
    have hLn : ∀ s ∈ L, 0 ≤ s := by
      intro s hs
      simp only [L, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
        List.mem_replicate] at hs
      rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · linarith [hN.a2, H.W.apos]
      · linarith [H.ay, H.W.apos]
      · exact t1
    simp only [LCert.rowVec, LCert.rowRhs, Aff.ev_add, hper]
    by_cases hq0 : qi = 0
    · simp only [hq0, ↓reduceIte] at hrest ⊢
      have e2 := leOK_sound hrest hD
      simp only [Aff.ev_sub, Aff.ev_add, LCert.Cc, Aff.ev_const, Aff.ev_T, hper, ← hw2] at e2
      push_cast at e2
      rw [hw1]
      have := H.W.C.P_word_budget hhv.1 hhv.2 L hLn
      have := max_le_maj e1 (by linarith : L.sum - (1 - τ + hh) ≤ maj.ev a τ y)
      linarith
    · simp only [hq0, ↓reduceIte, Bool.and_eq_true] at hrest ⊢
      obtain ⟨⟨hgs, hgz⟩, h2⟩ := hrest
      have es := leOK_sound hgs hD
      have ez := leOK_sound hgz hD
      have e2 := leOK_sound h2 hD
      simp only [Aff.ev_T, Aff.ev_add, Aff.ev_const, hper, Aff.ev_sub, ← hw2] at es ez e2
      push_cast at es ez e2
      rw [dlv H hD, hw1, nsafe H hD py (by omega)]
      have := H.W.C.Q_word_budget hhv.1 hhv.2 es ez L hLn
      have := max_le_maj e1 (by linarith :
        (c.time (qi - 1)).ev a τ y + L.sum - (1 + hh) ≤ maj.ev a τ y)
      linarith
  | recv sk sn dk dn ell k h eta cond maj g1 g2 g3 g4 =>
    simp only [LCert.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨hs, hr'⟩, hell⟩, heta⟩, hcond⟩, ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩⟩ := hr
    have e1 := leOK_sound q1 hD
    have e2 := leOK_sound q2 hD
    have e3 := leOK_sound q3 hD
    have e4 := leOK_sound q4 hD
    have hcen : (if cond then LCert.Cc else Aff.const 1).ev a τ y = (if cond then 1 - τ else 1) := by
      cases cond <;> simp [LCert.Cc]
    have hsh : ((k : ℚ) • Aff.A + (h : ℚ) • Aff.Y + (eta : ℚ) • Aff.T).ev a τ y =
        k * a + h * y + eta * τ := by simp
    simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, hcen, hsh] at e1 e2 e3 e4
    push_cast at e1 e2 e3 e4
    obtain ⟨vs, hsle⟩ := nblk H hD sk sn hs hok4
    obtain ⟨vr, hrle⟩ := nblk H hD dk dn hr' hok4
    simp only [LCert.rowVec, LCert.rowRhs, dlv H hD, dls H hD]
    set sl := (c.blk sk sn).1.ev a τ y
    set sr := (c.blk sk sn).2.1.ev a τ y
    set rl := (c.blk dk dn).1.ev a τ y
    set rr := (c.blk dk dn).2.1.ev a τ y
    have hσM : (k : ℝ) * a + h * y + eta * τ ∈ M :=
      H.W.C.add _ (H.W.C.add _ (H.W.C.toMon.nsmul_mem H.W.amem k) _
        (H.W.C.toMon.nsmul_mem H.ymem h)) _ (H.W.C.toMon.nsmul_mem H.W.C.τmem eta)
    have hbound := receiver_bound (S := Xk M sk ∩ Icc sl sr) (R := Xk M dk ∩ Icc rl rr)
      ((H.W.Xm sk).inter measurableSet_Icc) ((H.W.Xm dk).inter measurableSet_Icc)
      inter_subset_right inter_subset_right hrle (σ := (k : ℝ) * a + h * y + eta * τ)
      (h := if cond then 1 - τ else 1) hell (by
        intro K hKc hKS hK0
        obtain ⟨n', rfl⟩ : ∃ n', ell = n' + 1 := ⟨ell - 1, by omega⟩
        have hit := iterSum_subset (H.W.Xadd' sk) hKS n'
        have himg : ∀ x, x - ((k : ℝ) * a + h * y + eta * τ) ∈ iterSum (n' + 1) K →
            x ∈ Xk M sk := by
          intro x hx
          have := H.W.Xadd sk (hit hx).1 hσM
          rwa [sub_add_cancel] at this
        cases cond
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hcond ⊢
          rcases hcond with (hdq | hsq) | heta1
          · apply measure_mono_null _ measure_empty
            rintro x ⟨hx1, hx2, -⟩
            have hJ : 1 - x ∈ Jset M := by simp only [Xk, hdq, ↓reduceIte] at hx2; exact hx2
            exact hJ.2 (by rw [sub_sub_cancel]; exact H.W.XM sk (himg x hx1))
          · apply measure_mono_null _ measure_empty
            rintro x ⟨hx1, hx2, -⟩
            have hJ : x ∈ Jset M := by have := himg x hx1; simp only [Xk, hsq, ↓reduceIte] at this; exact this
            exact hJ.2 (H.W.XM dk hx2)
          · apply measure_mono_null (t := {x | x - τ ∈ {z | z ∈ M ∧ 1 - τ - z ∈ M}})
            · rintro x ⟨hx1, hx2, -⟩
              have h1x : 1 - x ∈ M := H.W.XM dk hx2
              have hy := (hit hx1).1
              refine ⟨?_, by rw [show 1 - τ - (x - τ) = 1 - x by ring]; exact h1x⟩
              have : x - τ = (x - ((k : ℝ) * a + h * y + eta * τ)) + (k * a + h * y) := by
                rw [heta1]; push_cast; ring
              rw [this]
              exact H.W.C.add _ (H.W.XM sk hy) _ (H.W.C.add _ (H.W.C.toMon.nsmul_mem H.W.amem k) _
                (H.W.C.toMon.nsmul_mem H.ymem h))
            · exact H.W.shifted_null
        · simp only [↓reduceIte, Bool.not_eq_true'] at hcond ⊢
          apply measure_mono_null _ H.W.C.overlap_null
          rintro x ⟨hx1, hx2, -⟩
          have : 1 - τ - x ∈ M := by simp only [Xk, hcond, Bool.false_eq_true, ↓reduceIte] at hx2; exact hx2
          exact ⟨H.W.XM sk (himg x hx1), this⟩)
    have hkey : max (ell * sr + (k * a + h * y + eta * τ)) ((if cond then 1 - τ else 1) - rl) -
        min (ell * sl + (k * a + h * y + eta * τ)) ((if cond then 1 - τ else 1) - rr) ≤
        maj.ev a τ y := by
      generalize (if cond then 1 - τ else 1 : ℝ) = Hc at e1 e2 e3 e4 ⊢
      rcases le_total (ell * sr + (k * a + h * y + eta * τ)) (Hc - rl) with z1 | z1 <;>
      rcases le_total (ell * sl + (k * a + h * y + eta * τ)) (Hc - rr) with z2 | z2 <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, z1, z2] <;> linarith
    have hell0 : (0 : ℝ) ≤ ell := Nat.cast_nonneg _
    push_cast at hbound ⊢
    unfold ivm at vs vr
    exact (add_le_add (mul_le_mul_of_nonneg_left vs hell0) vr).trans (hbound.trans hkey)

end

theorem lrhsSum_ev (c : LCert) (a t y : ℝ) :
    ∀ L : List (ℚ × LRow), (c.rhsSum L).ev a t y = (L.map (fun p => (p.1 : ℝ) * (c.rowRhs p.2).ev a t y)).sum
  | [] => by simp [LCert.rhsSum]
  | (w, r) :: rest => by simp [LCert.rhsSum, lrhsSum_ev c a t y rest]

theorem ldot_vecSum (c : LCert) (N : ℕ) (X : ℕ → ℝ) :
    ∀ L : List (ℚ × LRow), dotw (c.vecSum L) N X = (L.map (fun p => (p.1 : ℝ) * dotw (c.rowVec p.2) N X)).sum
  | [] => by simp [LCert.vecSum, dotw]
  | (w, r) :: rest => by
    have ih := ldot_vecSum c N X rest
    have : c.vecSum ((w, r) :: rest) = fun x => w * c.rowVec r x + c.vecSum rest x := rfl
    rw [this, dotw_add, dotw_smul, ih]
    simp

/-- **Soundness of the two-strip checker.** -/
theorem LCert.sound {M : Set ℝ} {τ a y : ℝ} (c : LCert) (hok : c.ok = true)
    (H : NFacts M τ a y c) (hD : domHolds c.dom a τ y) :
    intervalMass M c.d + intervalMass (Jset M) c.d ≤ c.bound := by
  simp only [LCert.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hfa⟩, -⟩, -⟩, hg4⟩, hrows⟩, hvec⟩, hrhs⟩ := hok
  have hok4 : c.gap = true → (1 / 4 : ℝ) ≤ c.d := by
    intro h; rcases hg4 with h' | h'
    · rw [h] at h'; cases h'
    · exact (Rat.cast_le (K := ℝ)).mpr h' |>.trans_eq' (by norm_num)
  have hscore : dotw LCert.target 6 (nx M a y c.d) = intervalMass M c.d + intervalMass (Jset M) c.d := by
    rw [nFd H hD, nTd H hD]
    simp [dotw, LCert.target, nx, Finset.sum_range_succ]; ring
  have hvecR : dotw (c.vecSum c.rows) 6 (nx M a y c.d) = dotw LCert.target 6 (nx M a y c.d) := by
    unfold dotw
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hvec x (List.mem_range.mpr (Finset.mem_range.mp hx))]
  rw [ldot_vecSum] at hvecR
  have hrhsR := lrhsSum_ev c a τ y c.rows
  rw [hrhs, Aff.ev_const] at hrhsR
  rw [← hscore, ← hvecR, hrhsR]
  apply List.sum_le_sum
  intro p hp
  obtain ⟨hw, hr⟩ := hrows p hp
  have := nrow_sound H hD hok4 hfa p.2 hr
  exact mul_le_mul_of_nonneg_left this (by exact_mod_cast hw)

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.Data.A23N2L`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `n2/04.json` -/
def a23n2_04 : LCert :=
  { d := (23/60 : ℚ), alo := (3/20 : ℚ), ahi := (23/120 : ℚ), tlo := (3/20 : ℚ), thi := (23/120 : ℚ), after := true, ylo := none, yhi := none, order := 0, density := 0, sign := 0, gap := false, joined := 0, fourA := 0, bound := (437/2628 : ℚ),
    rows := [
      ((44/219 : ℚ), .incl 0),
      ((112/219 : ℚ), .incl 1),
      ((97/219 : ℚ), .lowCap),
      ((92/219 : ℚ), .lowSafeZero),
      ((29/146 : ℚ), .pword false 1 [0, 2, 2] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((5/73 : ℚ), .pword false 2 [0, 4, 0] ⟨(-23/450 : ℚ), (-1/15 : ℚ), (0 : ℚ), (1/3 : ℚ)⟩ [(7, (1 : ℚ))] [(0, (2 : ℚ)), (8, (1 : ℚ))] [(1, (1/15 : ℚ)), (9, (1/3 : ℚ))] [(0, (28/5 : ℚ)), (8, (14/3 : ℚ))]),
      ((79/438 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((92/219 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))])] }
theorem a23n2_04_ok : a23n2_04.ok = true := by decide +kernel

/-- `n2/05.json` -/
def a23n2_05 : LCert :=
  { d := (23/60 : ℚ), alo := (5/32 : ℚ), ahi := (4/25 : ℚ), tlo := (5/32 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 1, gap := true, joined := 0, fourA := 3, bound := (1/6 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((13/27 : ℚ), .incl 1),
      ((16/81 : ℚ), .favoid),
      ((16/81 : ℚ), .dom 2),
      ((26/81 : ℚ), .pword false 2 [0, 4, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (4 : ℚ)), (12, (1 : ℚ))] [(1, (1/3 : ℚ)), (11, (1/3 : ℚ))] [] [(1, (17/3 : ℚ)), (11, (5/3 : ℚ))]),
      ((2/3 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))])] }
theorem a23n2_05_ok : a23n2_05.ok = true := by decide +kernel

/-- `n2/06.json` -/
def a23n2_06 : LCert :=
  { d := (23/60 : ℚ), alo := (5/32 : ℚ), ahi := (4/25 : ℚ), tlo := (5/32 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 1, gap := true, joined := 0, fourA := 1, bound := (10584/66635 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((291/13327 : ℚ), .incl 1),
      ((2328/13327 : ℚ), .incl 2),
      ((8962/13327 : ℚ), .fguard false),
      ((4882/39981 : ℚ), .dom 11),
      ((19670/39981 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((2328/13327 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))]),
      ((1746/13327 : ℚ), .recv false 2 true 1 4 1 0 0 false ⟨(588/485 : ℚ), (-228/97 : ℚ), (0 : ℚ), (-356/97 : ℚ)⟩ [(0, (160/97 : ℚ)), (9, (32/97 : ℚ))] [(1, (1235/291 : ℚ)), (11, (65/291 : ℚ))] [(1, (362/291 : ℚ)), (4, (1 : ℚ)), (11, (356/291 : ℚ))] [(1, (735/97 : ℚ)), (4, (1 : ℚ)), (11, (151/97 : ℚ))])] }
theorem a23n2_06_ok : a23n2_06.ok = true := by decide +kernel

/-- `n2/07.json` -/
def a23n2_07 : LCert :=
  { d := (23/60 : ℚ), alo := (5/32 : ℚ), ahi := (4/25 : ℚ), tlo := (5/32 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 1, gap := true, joined := 0, fourA := 2, bound := (25912/160125 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((97/2135 : ℚ), .incl 1),
      ((776/2135 : ℚ), .incl 2),
      ((136/427 : ℚ), .favoid),
      ((5998/6405 : ℚ), .dom 1),
      ((1942/6405 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((776/2135 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))]),
      ((582/2135 : ℚ), .recv false 2 true 1 4 1 0 0 false ⟨(588/485 : ℚ), (-228/97 : ℚ), (0 : ℚ), (-356/97 : ℚ)⟩ [(0, (160/97 : ℚ)), (9, (32/97 : ℚ))] [(1, (1235/291 : ℚ)), (11, (65/291 : ℚ))] [(1, (362/291 : ℚ)), (4, (1 : ℚ)), (11, (356/291 : ℚ))] [(1, (735/97 : ℚ)), (4, (1 : ℚ)), (11, (151/97 : ℚ))])] }
theorem a23n2_07_ok : a23n2_07.ok = true := by decide +kernel

/-- `n2/08.json` -/
def a23n2_08 : LCert :=
  { d := (23/60 : ℚ), alo := (5/32 : ℚ), ahi := (4/25 : ℚ), tlo := (5/32 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 2, gap := true, joined := 0, fourA := 3, bound := (5/36 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((11/54 : ℚ), .incl 1),
      ((2/27 : ℚ), .firstSafeCap),
      ((13/18 : ℚ), .favoid),
      ((5/9 : ℚ), .dom 12),
      ((2/3 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((13/54 : ℚ), .recv false 1 false 1 1 3 0 0 true ⟨(-1 : ℚ), (3 : ℚ), (1 : ℚ), (2 : ℚ)⟩ [(9, (2 : ℚ)), (12, (1 : ℚ))] [] [(9, (4 : ℚ)), (12, (2 : ℚ))] [(9, (2 : ℚ)), (12, (1 : ℚ))])] }
theorem a23n2_08_ok : a23n2_08.ok = true := by decide +kernel

/-- `n2/09.json` -/
def a23n2_09 : LCert :=
  { d := (23/60 : ℚ), alo := (5/32 : ℚ), ahi := (4/25 : ℚ), tlo := (5/32 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 2, gap := true, joined := 0, fourA := 1, bound := (403/2700 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((2/9 : ℚ), .lowSafeCap),
      ((7/9 : ℚ), .fguard false),
      ((2/3 : ℚ), .dom 1),
      ((1/9 : ℚ), .dom 12),
      ((2/3 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((1/9 : ℚ), .recv false 2 false 2 1 3 0 0 true ⟨(-7/30 : ℚ), (3 : ℚ), (1 : ℚ), (-2 : ℚ)⟩ [(12, (1 : ℚ))] [] [(12, (2 : ℚ))] [(12, (1 : ℚ))]),
      ((2/9 : ℚ), .recv false 3 true 3 1 0 3 0 false ⟨(7/30 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)⟩ [(1, (6 : ℚ)), (10, (3/2 : ℚ)), (12, (3/2 : ℚ))] [(1, (12 : ℚ)), (10, (3 : ℚ)), (12, (3 : ℚ))] [] [(1, (6 : ℚ)), (10, (3/2 : ℚ)), (12, (3/2 : ℚ))])] }
theorem a23n2_09_ok : a23n2_09.ok = true := by decide +kernel

/-- `n2/10.json` -/
def a23n2_10 : LCert :=
  { d := (23/60 : ℚ), alo := (5/32 : ℚ), ahi := (4/25 : ℚ), tlo := (5/32 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 2, gap := true, joined := 0, fourA := 2, bound := (113/750 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((1/5 : ℚ), .incl 1),
      ((2/5 : ℚ), .lowSafeCap),
      ((2/5 : ℚ), .favoid),
      ((46/15 : ℚ), .dom 1),
      ((4/15 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((2/5 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))]),
      ((2/5 : ℚ), .recv false 2 false 2 1 3 0 0 true ⟨(-7/30 : ℚ), (3 : ℚ), (1 : ℚ), (-2 : ℚ)⟩ [(12, (1 : ℚ))] [] [(12, (2 : ℚ))] [(12, (1 : ℚ))])] }
theorem a23n2_10_ok : a23n2_10.ok = true := by decide +kernel

/-- `n2/11.json` -/
def a23n2_11 : LCert :=
  { d := (23/60 : ℚ), alo := (5/32 : ℚ), ahi := (4/25 : ℚ), tlo := (5/32 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 2, density := 2, sign := 0, gap := true, joined := 0, fourA := 0, bound := (1455917/8743680 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((301/1012 : ℚ), .incl 1),
      ((1325/18216 : ℚ), .lowCap),
      ((511/6072 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (4/3 : ℚ)), (10, (1 : ℚ)), (11, (1/3 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((1179/2024 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (4/3 : ℚ)), (10, (1 : ℚ)), (11, (1/3 : ℚ))] [(0, (4/3 : ℚ)), (11, (1/3 : ℚ))] [] [(0, (4/3 : ℚ)), (11, (1/3 : ℚ))]),
      ((2555/18216 : ℚ), .recv false 2 false 2 1 2 1 0 true ⟨(-7/30 : ℚ), (2 : ℚ), (1 : ℚ), (-1 : ℚ)⟩ [(0, (3 : ℚ)), (2, (1 : ℚ))] [] [(0, (6 : ℚ)), (2, (2 : ℚ))] [(0, (3 : ℚ)), (2, (1 : ℚ))]),
      ((107/2024 : ℚ), .recv false 2 true 2 4 0 1 0 false ⟨(11/12 : ℚ), (0 : ℚ), (0 : ℚ), (-4 : ℚ)⟩ [(0, (4 : ℚ))] [] [(0, (7 : ℚ)), (2, (1 : ℚ)), (8, (3 : ℚ))] [(2, (4 : ℚ)), (10, (3 : ℚ))]),
      ((243/2024 : ℚ), .recv false 2 true 1 5 0 0 0 false ⟨(365/486 : ℚ), (-125/81 : ℚ), (-5/9 : ℚ), (-124/81 : ℚ)⟩ [(0, (2144/243 : ℚ)), (10, (5/9 : ℚ)), (11, (326/243 : ℚ))] [(0, (605/243 : ℚ)), (10, (5/9 : ℚ)), (11, (245/243 : ℚ))] [(0, (404/81 : ℚ)), (2, (4/9 : ℚ)), (8, (124/81 : ℚ))] [(0, (80/81 : ℚ)), (2, (4/9 : ℚ)), (8, (205/81 : ℚ))]),
      ((67/506 : ℚ), .recv true 2 false 1 4 1 0 0 false ⟨(4271/17280 : ℚ), (-29/36 : ℚ), (-5/9 : ℚ), (7/36 : ℚ)⟩ [(0, (517/108 : ℚ)), (2, (31/9 : ℚ)), (11, (151/108 : ℚ))] [(0, (115/36 : ℚ)), (10, (5/9 : ℚ)), (11, (5/4 : ℚ))] [(0, (157/108 : ℚ)), (2, (31/9 : ℚ)), (11, (7/108 : ℚ))] [(0, (7/36 : ℚ)), (2, (1/4 : ℚ)), (10, (29/36 : ℚ))])] }
theorem a23n2_11_ok : a23n2_11.ok = true := by decide +kernel

/-- `n2/12.json` -/
def a23n2_12 : LCert :=
  { d := (23/60 : ℚ), alo := (4/25 : ℚ), ahi := (1/6 : ℚ), tlo := (4/25 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 2, gap := true, joined := 1, fourA := 0, bound := (251/1530 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((7/17 : ℚ), .incl 1),
      ((31/153 : ℚ), .lowCap),
      ((20/153 : ℚ), .lowSafeCap),
      ((4/17 : ℚ), .jguard 0),
      ((16/51 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((6/17 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))]),
      ((20/153 : ℚ), .recv false 2 false 2 2 2 0 0 true ⟨(3/20 : ℚ), (2 : ℚ), (1 : ℚ), (-3 : ℚ)⟩ [(12, (1 : ℚ))] [] [(8, (1 : ℚ)), (12, (2 : ℚ))] [(8, (1 : ℚ)), (12, (1 : ℚ))]),
      ((1/9 : ℚ), .recv true 2 false 2 2 3 0 0 false ⟨(3/20 : ℚ), (3 : ℚ), (0 : ℚ), (-3 : ℚ)⟩ [(4, (1 : ℚ)), (12, (1 : ℚ))] [] [(8, (1 : ℚ)), (12, (2 : ℚ))] [(10, (1 : ℚ)), (12, (1 : ℚ))])] }
theorem a23n2_12_ok : a23n2_12.ok = true := by decide +kernel

/-- `n2/13.json` -/
def a23n2_13 : LCert :=
  { d := (23/60 : ℚ), alo := (4/25 : ℚ), ahi := (1/6 : ℚ), tlo := (4/25 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 2, gap := true, joined := 4, fourA := 0, bound := (1/6 : ℚ),
    rows := [
      ((3/5 : ℚ), .incl 0),
      ((1/5 : ℚ), .incl 1),
      ((6/35 : ℚ), .lowSafeCap),
      ((2/5 : ℚ), .jhole),
      ((18/35 : ℚ), .dom 1),
      ((2/5 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))]),
      ((6/35 : ℚ), .recv false 2 false 2 3 1 0 0 true ⟨(8/15 : ℚ), (1 : ℚ), (1 : ℚ), (-4 : ℚ)⟩ [(12, (1 : ℚ))] [] [(8, (2 : ℚ)), (12, (2 : ℚ))] [(8, (2 : ℚ)), (12, (1 : ℚ))]),
      ((4/35 : ℚ), .recv true 2 false 2 2 3 0 0 false ⟨(3/20 : ℚ), (3 : ℚ), (0 : ℚ), (-3 : ℚ)⟩ [(4, (1 : ℚ)), (12, (1 : ℚ))] [] [(8, (1 : ℚ)), (12, (2 : ℚ))] [(10, (1 : ℚ)), (12, (1 : ℚ))])] }
theorem a23n2_13_ok : a23n2_13.ok = true := by decide +kernel

/-- `n2/14.json` -/
def a23n2_14 : LCert :=
  { d := (23/60 : ℚ), alo := (4/25 : ℚ), ahi := (1/6 : ℚ), tlo := (4/25 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 1, gap := true, joined := 4, fourA := 0, bound := (11/69 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((19/23 : ℚ), .incl 1),
      ((70/69 : ℚ), .drecv 4 false ⟨(0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)⟩ [(0, (1 : ℚ)), (2, (1 : ℚ)), (9, (4 : ℚ))] [] [(12, (1 : ℚ))]),
      ((2/3 : ℚ), .drecv 5 true ⟨(0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)⟩ [(2, (1 : ℚ)), (9, (5 : ℚ))] [] [(4, (1 : ℚ)), (12, (1 : ℚ))]),
      ((18/23 : ℚ), .jguard 1),
      ((11/69 : ℚ), .dom 4),
      ((20/69 : ℚ), .pword false 2 [0, 4, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (4 : ℚ)), (12, (1 : ℚ))] [(8, (1/7 : ℚ)), (11, (2/7 : ℚ))] [] [(8, (17/7 : ℚ)), (11, (6/7 : ℚ))]),
      ((2/3 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))]),
      ((11/69 : ℚ), .recv false 2 false 2 1 3 0 0 true ⟨(1 : ℚ), (-5 : ℚ), (-1 : ℚ), (0 : ℚ)⟩ [(12, (1 : ℚ))] [(12, (2 : ℚ))] [] [(12, (1 : ℚ))])] }
theorem a23n2_14_ok : a23n2_14.ok = true := by decide +kernel

/-- `n2/15.json` -/
def a23n2_15 : LCert :=
  { d := (23/60 : ℚ), alo := (4/25 : ℚ), ahi := (1/6 : ℚ), tlo := (4/25 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 1, gap := true, joined := 1, fourA := 1, bound := (69/430 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((3/43 : ℚ), .incl 1),
      ((6/43 : ℚ), .incl 2),
      ((18/43 : ℚ), .lowCap),
      ((34/43 : ℚ), .fguard false),
      ((22/129 : ℚ), .dom 11),
      ((68/129 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((6/43 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))])] }
theorem a23n2_15_ok : a23n2_15.ok = true := by decide +kernel

/-- `n2/16.json` -/
def a23n2_16 : LCert :=
  { d := (23/60 : ℚ), alo := (4/25 : ℚ), ahi := (1/6 : ℚ), tlo := (4/25 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 1, gap := true, joined := 1, fourA := 2, bound := (1108763/6684030 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((54808/222801 : ℚ), .incl 1),
      ((44132/222801 : ℚ), .incl 2),
      ((19697/74267 : ℚ), .favoid),
      ((7948/222801 : ℚ), .dom 4),
      ((39632/222801 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((108902/222801 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))]),
      ((238/74267 : ℚ), .recv false 2 false 1 4 0 0 0 true ⟨(5747/9180 : ℚ), (-752/1071 : ℚ), (778/1071 : ℚ), (-2806/1071 : ℚ)⟩ [(0, (3532/1071 : ℚ)), (2, (778/1071 : ℚ)), (9, (1478/1071 : ℚ))] [(0, (20/51 : ℚ)), (9, (38/357 : ℚ)), (12, (293/1071 : ℚ))] [(0, (2585/3213 : ℚ)), (2, (1849/1071 : ℚ)), (11, (2806/3213 : ℚ))] [(4, (778/1071 : ℚ)), (8, (12217/7497 : ℚ)), (11, (1658/2499 : ℚ))]),
      ((21590/74267 : ℚ), .recv false 2 true 2 4 1 0 0 false ⟨(1355/918 : ℚ), (-632/153 : ℚ), (-20/153 : ℚ), (-532/153 : ℚ)⟩ [(0, (20/51 : ℚ)), (9, (20/51 : ℚ)), (12, (20/153 : ℚ))] [(4, (47/51 : ℚ)), (9, (8/17 : ℚ)), (12, (161/153 : ℚ))] [(4, (133/153 : ℚ)), (8, (190/153 : ℚ)), (11, (38/51 : ℚ))] [(1, (40/51 : ℚ)), (4, (133/153 : ℚ)), (8, (379/153 : ℚ))])] }
theorem a23n2_16_ok : a23n2_16.ok = true := by decide +kernel

/-- `n2/17.json` -/
def a23n2_17 : LCert :=
  { d := (23/60 : ℚ), alo := (4/25 : ℚ), ahi := (1/6 : ℚ), tlo := (4/25 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 1, gap := true, joined := 1, fourA := 3, bound := (11/75 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((1 : ℚ), .favoid),
      ((13/3 : ℚ), .dom 0),
      ((1 : ℚ), .dom 2),
      ((2/3 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (10, (1/2 : ℚ)), (12, (1/2 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))])] }
theorem a23n2_17_ok : a23n2_17.ok = true := by decide +kernel

/-- `n2/18.json` -/
def a23n2_18 : LCert :=
  { d := (23/60 : ℚ), alo := (4/25 : ℚ), ahi := (1/6 : ℚ), tlo := (4/25 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 0, sign := 0, gap := true, joined := 2, fourA := 0, bound := (67/420 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((2/3 : ℚ), .incl 1),
      ((4/21 : ℚ), .jguard 1),
      ((11/21 : ℚ), .jguard 2),
      ((2/7 : ℚ), .dom 4),
      ((2/3 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((1/3 : ℚ), .recv false 1 false 1 1 3 0 0 true ⟨(-7/10 : ℚ), (13/7 : ℚ), (5/7 : ℚ), (12/7 : ℚ)⟩ [(0, (20/7 : ℚ)), (2, (5/7 : ℚ)), (9, (5/7 : ℚ))] [(1, (8/7 : ℚ)), (10, (2/7 : ℚ))] [(0, (48/7 : ℚ)), (2, (12/7 : ℚ)), (9, (12/7 : ℚ))] [(0, (20/7 : ℚ)), (2, (5/7 : ℚ)), (9, (5/7 : ℚ))])] }
theorem a23n2_18_ok : a23n2_18.ok = true := by decide +kernel

/-- `n2/19.json` -/
def a23n2_19 : LCert :=
  { d := (23/60 : ℚ), alo := (4/25 : ℚ), ahi := (1/6 : ℚ), tlo := (4/25 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 0, sign := 0, gap := true, joined := 3, fourA := 0, bound := (179/1125 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((8/25 : ℚ), .incl 2),
      ((24/25 : ℚ), .lowCap),
      ((4/25 : ℚ), .jguard 1),
      ((7/25 : ℚ), .jguard 4),
      ((32/75 : ℚ), .dom 1),
      ((7/25 : ℚ), .dom 4),
      ((26/75 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((8/25 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))])] }
theorem a23n2_19_ok : a23n2_19.ok = true := by decide +kernel

/-- `n2/20.json` -/
def a23n2_20 : LCert :=
  { d := (23/60 : ℚ), alo := (1/6 : ℚ), ahi := (23/120 : ℚ), tlo := (1/6 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 2, gap := true, joined := 1, fourA := 0, bound := (251/1530 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((7/17 : ℚ), .incl 1),
      ((12/17 : ℚ), .lowCap),
      ((6/17 : ℚ), .lowSafeCap),
      ((4/17 : ℚ), .jguard 0),
      ((56/51 : ℚ), .dom 0),
      ((6/17 : ℚ), .dom 2),
      ((16/51 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((6/17 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))])] }
theorem a23n2_20_ok : a23n2_20.ok = true := by decide +kernel

/-- `n2/21.json` -/
def a23n2_21 : LCert :=
  { d := (23/60 : ℚ), alo := (1/6 : ℚ), ahi := (23/120 : ℚ), tlo := (1/6 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 2, gap := true, joined := 2, fourA := 0, bound := (11/72 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((1/2 : ℚ), .incl 1),
      ((1/2 : ℚ), .jguard 2),
      ((5/6 : ℚ), .dom 0),
      ((1/2 : ℚ), .dom 2),
      ((2/3 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))])] }
theorem a23n2_21_ok : a23n2_21.ok = true := by decide +kernel

/-- `n2/22.json` -/
def a23n2_22 : LCert :=
  { d := (23/60 : ℚ), alo := (1/6 : ℚ), ahi := (23/120 : ℚ), tlo := (1/6 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 2, gap := true, joined := 3, fourA := 0, bound := (137/855 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((16/171 : ℚ), .incl 1),
      ((112/171 : ℚ), .lowCap),
      ((56/171 : ℚ), .lowSafeCap),
      ((4/57 : ℚ), .jguard 1),
      ((37/171 : ℚ), .jguard 4),
      ((31/57 : ℚ), .dom 4),
      ((58/171 : ℚ), .pword false 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (1 : ℚ))]),
      ((56/171 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))])] }
theorem a23n2_22_ok : a23n2_22.ok = true := by decide +kernel

/-- `n2/23.json` -/
def a23n2_23 : LCert :=
  { d := (23/60 : ℚ), alo := (1/6 : ℚ), ahi := (23/120 : ℚ), tlo := (1/6 : ℚ), thi := (23/120 : ℚ), after := false, ylo := none, yhi := none, order := 1, density := 2, sign := 2, gap := true, joined := 4, fourA := 0, bound := (1/6 : ℚ),
    rows := [
      ((3/5 : ℚ), .incl 0),
      ((1/5 : ℚ), .incl 1),
      ((4/5 : ℚ), .lowCap),
      ((2/5 : ℚ), .lowSafeCap),
      ((2/5 : ℚ), .jhole),
      ((4/5 : ℚ), .dom 0),
      ((2/5 : ℚ), .dom 2),
      ((2/5 : ℚ), .pword true 1 [2, 0, 0] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(3, (1 : ℚ))] [(9, (1 : ℚ))] [] [(9, (1 : ℚ))])] }
theorem a23n2_23_ok : a23n2_23.ok = true := by decide +kernel

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A23N2W0`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `n2/01.json` -/
def a23n2w0_000 : WCert :=
  { d := (23/60 : ℚ), alo := (23/180 : ℚ), ahi := (7/50 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 2, m := 2, guard := 0, bound := (23/140 : ℚ),
    rows := [
      ((11/21 : ℚ), .overQ 0 [0, 3] ⟨(14/55 : ℚ), (-20/11 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (20/11 : ℚ))] [(0, (24/11 : ℚ))]),
      ((17/63 : ℚ), .Q 0 [1, 1] [(0, (2 : ℚ))]),
      ((13/63 : ℚ), .overQ 0 [2, 0] ⟨(3/20 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (1 : ℚ))] []),
      ((10/63 : ℚ), .Q 1 [2, 0] [(0, (2 : ℚ))])] }
theorem a23n2w0_000_ok : a23n2w0_000.ok = true := by decide +kernel

/-- `n2/02.json` -/
def a23n2w0_001 : WCert :=
  { d := (23/60 : ℚ), alo := (7/50 : ℚ), ahi := (3/20 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 2, m := 2, guard := 0, bound := (1/6 : ℚ),
    rows := [
      ((1/2 : ℚ), .overQ 0 [2, 0] ⟨(3/20 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (1 : ℚ))] []),
      ((1/10 : ℚ), .overQ 1 [0, 4] ⟨(11/12 : ℚ), (-6 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (6 : ℚ))] []),
      ((1/2 : ℚ), .Q 1 [1, 2] [(0, (4 : ℚ))])] }
theorem a23n2w0_001_ok : a23n2w0_001.ok = true := by decide +kernel

/-- `n2/03.json` -/
def a23n2w0_002 : WCert :=
  { d := (23/60 : ℚ), alo := (3/20 : ℚ), ahi := (5/32 : ℚ), tlo := (3/20 : ℚ), thi := (23/120 : ℚ), n := 2, m := 2, guard := 0, bound := (1/6 : ℚ),
    rows := [
      ((2/3 : ℚ), .Q 0 [2, 0] [(0, (1 : ℚ))]),
      ((2/5 : ℚ), .overQ 1 [0, 4] ⟨(5/12 : ℚ), (-8/3 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (8/3 : ℚ))] [(0, (10/3 : ℚ))])] }
theorem a23n2w0_002_ok : a23n2w0_002.ok = true := by decide +kernel

def a23n2w0_all : List WCert := [a23n2w0_000, a23n2w0_001, a23n2w0_002]
theorem a23n2w0_all_ok : ∀ c ∈ a23n2w0_all, c.ok = true := by
  intro c hc
  simp only [a23n2w0_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact a23n2w0_000_ok
  · exact a23n2w0_001_ok
  · exact a23n2w0_002_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A23N2WCover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a23n2w_all : List WCert := a23n2w0_all
theorem a23n2w_all_ok : ∀ c ∈ a23n2w_all, c.ok = true := a23n2w0_all_ok

/-- Cover statistics: {'leaves': 3, 'splits': 2} -/
def a23n2w_cover_region : List Aff := [⟨(-23/180 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(5/32 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-23/180 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/120 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩]

def a23n2w_cover : CTree :=
 (.split ⟨(-7/50 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(3/20 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 1 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (6, (1 : ℚ))], [(5, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (3 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ)), (5, (1 : ℚ))]])
 (.leaf 2 [[(0, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(5, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (3 : ℚ)), (6, (1 : ℚ))], [(3, (1 : ℚ)), (5, (1 : ℚ))]]))
 (.leaf 0 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))]]))

theorem a23n2w_cover_ok : a23n2w_cover.ok (a23n2w_all.map WCert.dom) a23n2w_cover_region = true := by decide +kernel

theorem a23n2w_db : certsDB (23/60 : ℚ) (1/6 : ℚ) a23n2w_all = true := by decide +kernel

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.N2Branch`
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open Erdos361.W0Contract

theorem domHolds_append {l1 l2 : List Aff} {a t y : ℝ} (h1 : domHolds l1 a t y)
    (h2 : domHolds l2 a t y) : domHolds (l1 ++ l2) a t y := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  exacts [h1 g h, h2 g h]

theorem domHolds_nil {a t y : ℝ} : domHolds [] a t y := fun g hg => by simp at hg

theorem domHolds_one {g : Aff} {a t y : ℝ} (h : 0 ≤ g.ev a t y) : domHolds [g] a t y := by
  intro f hf; simp at hf; rw [hf]; exact h

theorem LCert.dom_of (c : LCert) {a τ y : ℝ} (h1 : (c.alo : ℝ) ≤ a) (h2 : a ≤ c.ahi)
    (h3 : (c.tlo : ℝ) ≤ τ) (h4 : τ ≤ c.thi) (h5 : a ≤ τ) (h6 : (c.d : ℝ) / 3 ≤ a)
    (h7 : a ≤ (c.d : ℝ) / 2) (h8 : τ ≤ y) (h9 : a + y ≤ c.d) (h10 : (c.d : ℝ) / 2 ≤ y)
    (hb : c.after = false → τ + y ≤ c.d) (hb' : c.after = true → (c.d : ℝ) ≤ τ + y)
    (hylo : c.ylo = none) (hyhi : c.yhi = none)
    (ho1 : c.order = 1 → 3 * y ≤ 4 * a) (ho2 : c.order = 2 → 4 * a ≤ 3 * y)
    (hs1 : c.sign = 1 → 4 * a + τ - y ≤ 1 - c.d) (hs2 : c.sign = 2 → 1 - c.d ≤ 4 * a + τ - y) :
    domHolds c.dom a τ y := by
  unfold LCert.dom
  rw [hylo, hyhi]
  simp only [List.append_nil]
  have ev := fun (g : Aff) => g
  refine domHolds_append (domHolds_append (domHolds_append ?_ ?_) ?_) ?_
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Aff.ev_sub, Aff.ev_A, Aff.ev_T, Aff.ev_Y, Aff.ev_const] <;> push_cast <;> linarith
  · apply domHolds_one
    cases hc : c.after
    · simp only [Bool.false_eq_true, ↓reduceIte, Aff.ev_sub, Aff.ev_T, Aff.ev_Y, Aff.ev_const]
      linarith [hb hc]
    · simp only [↓reduceIte, Aff.ev_sub, Aff.ev_add, Aff.ev_T, Aff.ev_Y, Aff.ev_const]
      linarith [hb' hc]
  · split_ifs with o1 o2
    · apply domHolds_one
      simp only [Aff.ev_sub, Aff.ev_smul, Aff.ev_A, Aff.ev_Y]; push_cast; linarith [ho1 o1]
    · apply domHolds_one
      simp only [Aff.ev_sub, Aff.ev_smul, Aff.ev_A, Aff.ev_Y]; push_cast; linarith [ho2 o2]
    · exact domHolds_nil
  · split_ifs with s1 s2
    · apply domHolds_one
      simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_T, Aff.ev_Y, Aff.ev_const]
      push_cast; linarith [hs1 s1]
    · apply domHolds_one
      simp only [Aff.ev_sub, Aff.ev_add, Aff.ev_smul, Aff.ev_A, Aff.ev_T, Aff.ev_Y, Aff.ev_const]
      push_cast; linarith [hs2 s2]
    · exact domHolds_nil

/-- The two-strip source with its actual endpoint `y`. -/
structure N2S (M : Set ℝ) (τ a y : ℝ) : Prop where
  W : WCtx M τ a
  aτ : a ≤ τ
  a5 : 5 / 32 ≤ a
  τ2 : τ ≤ 23 / 120
  ymem : y ∈ M
  ay : a ≤ y
  τy : τ ≤ y
  yd : y ≤ 23 / 60 - a
  ymax : ∀ m ∈ M, y < m → m ≤ 23 / 60 - a → False

section
variable {M : Set ℝ} {τ a y : ℝ} (S : N2S M τ a y)
include S

theorem N2S.Fd : intervalMass M (23 / 60) = strip M a (23 / 60) + intervalMass M y := by
  have h1 := S.W.F_split (23 / 60)
  have h2 : intervalMass M (23 / 60 - a) = intervalMass M y := by
    apply le_antisymm _ (intervalMass_mono _ S.yd)
    apply ENNReal.toReal_mono (vol_inter_Icc_ne_top _ _) (measure_mono _)
    rintro x ⟨hx, h1, h2⟩
    refine ⟨hx, h1, ?_⟩
    by_contra hc; push Not at hc
    exact S.ymax x hx hc h2
  linarith

theorem N2S.Td : intervalMass (Jset M) (23 / 60) = strip (Jset M) a (23 / 60) + intervalMass (Jset M) y := by
  have h1 := S.W.T_split (23 / 60)
  have h2 : intervalMass (Jset M) (23 / 60 - a) = intervalMass (Jset M) y := by
    apply le_antisymm _ (intervalMass_mono _ S.yd)
    apply ENNReal.toReal_mono (vol_inter_Icc_ne_top _ _) (measure_mono _)
    rintro x ⟨hx, h1, h2⟩
    refine ⟨hx, h1, ?_⟩
    by_contra hc; push Not at hc
    exact S.ymax x hx.1 hc h2
  linarith

theorem N2S.Pay : strip M a y = intervalMass M y := by
  have := S.W.F_split y; rw [S.W.F_small (x := y - a) (by linarith [S.yd, S.a5])] at this; linarith
theorem N2S.Qay : strip (Jset M) a y = intervalMass (Jset M) y := by
  have := S.W.T_split y
  rw [S.W.T_small (x := y - a) (by linarith [S.yd, S.aτ, S.a5])] at this; linarith

/-- `q + 2p ≤ a`. -/
theorem N2S.short : strip (Jset M) a (23 / 60) + 2 * strip M a (23 / 60) ≤ a := by
  have := S.W.C.Q_word_budget S.W.amem S.W.apos (z := 23 / 60) (by linarith [S.τ2])
    (by linarith [S.W.apos]) [23 / 60, 23 / 60] (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> norm_num)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  rw [max_eq_left (by linarith [S.a5])] at this
  linarith

theorem N2S.caps :
    intervalMass M y ≤ y - a ∧ intervalMass (Jset M) y ≤ y - τ ∧
    intervalMass (Jset M) y ≤ intervalMass M y ∧ strip (Jset M) a (23 / 60) ≤ strip M a (23 / 60) := by
  refine ⟨?_, ?_, S.W.T_le_F y, ?_⟩
  · rw [S.W.F_eq S.ay]; exact ivm_le_len M S.ay
  · rw [S.W.T_eq S.τy]; exact ivm_le_len _ S.τy
  · exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)) (measure_mono (inter_subset_inter_left _ (Jset_subset S.W.C.toMon)))

/-- **Hole inequality** (LEMMAS §2) for an actual point `z` and `k ≥ 1`. -/
theorem N2S.hole (k : ℕ) (hk : 1 ≤ k) {z : ℝ} (hz : z ∈ M) :
    k * intervalMass M y + intervalMass (Jset M) y ≤
      max (k * y + z) (1 - τ) - min (k * a + z) (1 - y) := by
  have := S.W.refl_one (qs := false) (qr := true) (Or.inr rfl) (sl := a) (sr := y) (rl := τ)
    (rr := y) (σ := z) hz S.τy (ℓ := k) hk
  simp only [Bool.false_eq_true, ↓reduceIte] at this
  rw [S.W.F_eq S.ay, S.W.T_eq S.τy]
  exact this

/-- No actual point in an open `k`-hole under the strict guard `t > k (w - e)`. -/
theorem N2S.hole_empty (k : ℕ) (hk : 1 ≤ k) {z : ℝ} (hz : z ∈ M)
    (hg : k * (y - a - intervalMass M y) < intervalMass (Jset M) y)
    (h1 : 1 - τ - k * a - k * intervalMass M y - intervalMass (Jset M) y < z)
    (h2 : z < 1 - (k + 1) * y + k * intervalMass M y + intervalMass (Jset M) y) : False := by
  have hh := S.hole k hk hz
  obtain ⟨c1, c2, c3, c4⟩ := S.caps
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : (1 : ℝ) * (y - a) ≤ k * (y - a) :=
    mul_le_mul_of_nonneg_right hk1 (by linarith [S.ay])
  have hs : y - τ < k * intervalMass M y + intervalMass (Jset M) y := by
    linarith [S.aτ]
  rcases le_total (k * y + z) (1 - τ) with m1 | m1 <;>
  rcases le_total (k * a + z) (1 - y) with m2 | m2 <;>
  simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, m1, m2] at hh <;> linarith

/-- `y ≤ d/2`: `V ≤ min(a, d - 4a/3) ≤ 23/140`. -/
theorem N2S.small_y (hy : y ≤ 23 / 120) :
    intervalMass M (23 / 60) + intervalMass (Jset M) (23 / 60) ≤ 1 / 6 := by
  have hw := S.W.C.Q_word_budget S.W.amem S.W.apos (z := y) S.τy (by linarith [S.W.apos])
    (List.replicate 5 y) (by intro s hs; rw [List.eq_of_mem_replicate hs]; linarith [S.ay, S.W.apos])
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hw
  rw [S.Pay, S.Qay, max_eq_left (by push_cast; linarith [S.a5])] at hw
  have hs := S.short
  obtain ⟨c1, c2, c3, c4⟩ := S.caps
  rw [S.Fd, S.Td]
  push_cast at hw
  linarith [S.aτ]

/-- The `y`-period word: `V ≤ 2d - 2a - 4y/3` (before birth, `y ≥ d/2`). -/
theorem N2S.yword (hy : 23 / 120 ≤ y) (hb : τ + y ≤ 23 / 60) :
    intervalMass M (23 / 60) + intervalMass (Jset M) (23 / 60) ≤ 2 * (23 / 60) - 2 * a - 4 * y / 3 := by
  have hy0 : 0 < y := lt_of_lt_of_le S.W.apos S.ay
  have hw := S.W.C.Q_word_budget S.ymem hy0 (z := 23 / 60) (by linarith [S.τ2])
    (by linarith) [23 / 60, 23 / 60] (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> norm_num)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  rw [max_eq_left (by linarith)] at hw
  have sM := split_mass S.W.Mm S.W.C.nonneg hy0.le (23 / 60)
  have sJ := split_mass S.W.Jm S.W.J0 hy0.le (23 / 60)
  have hFd := S.Fd
  have hTd := S.Td
  have hE : intervalMass M (23 / 60 - y) ≤ 23 / 60 - y - a := by
    rw [S.W.F_eq (by linarith [S.yd])]; exact ivm_le_len M (by linarith [S.yd])
  have hU : intervalMass (Jset M) (23 / 60 - y) ≤ 23 / 60 - y - τ := by
    rw [S.W.T_eq (by linarith)]; exact ivm_le_len _ (by linarith)
  obtain ⟨c1, c2, c3, c4⟩ := S.caps
  have hTF := S.W.T_le_F (23 / 60)
  linarith [S.aτ]

/-- An actual point in `[d-a, 1/4]` pays the whole score. -/
theorem N2S.early_point {x : ℝ} (hx : x ∈ M) (h1 : 23 / 60 - a ≤ x) (h2 : x ≤ 1 / 4) :
    intervalMass M (23 / 60) + intervalMass (Jset M) (23 / 60) ≤ 1 / 6 := by
  have hx0 : 0 < x := by linarith [S.yd, S.ay, S.W.apos]
  have hw := S.W.C.Q_word_budget hx hx0 (z := 23 / 60) (by linarith [S.τ2]) (by linarith)
    [23 / 60, 23 / 60] (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> norm_num)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw
  rw [max_eq_left (by linarith [S.yd, S.ay])] at hw
  have sM := split_mass S.W.Mm S.W.C.nonneg hx0.le (23 / 60)
  have sJ := split_mass S.W.Jm S.W.J0 hx0.le (23 / 60)
  rw [S.W.F_small (x := 23 / 60 - x) (by linarith)] at sM
  rw [S.W.T_small (x := 23 / 60 - x) (by linarith [S.aτ])] at sJ
  have hTF := S.W.T_le_F (23 / 60)
  linarith

/-- The `4a`-avoidance alternative under the strict guard `e + t > w`. -/
theorem N2S.fourA (hH : y - a < intervalMass M y + intervalMass (Jset M) y) :
    intervalMass M y + intervalMass (Jset M) y ≤ 4 * a - 1 + 2 * y ∨
    intervalMass M y + intervalMass (Jset M) y ≤ 1 - 5 * a - τ := by
  have h4 : 4 * a ∈ M := by
    have := S.W.C.toMon.nsmul_mem S.W.amem 4; push_cast at this; exact this
  by_contra! h
  exact S.hole_empty 1 le_rfl h4 (by push_cast; linarith only [hH])
    (by push_cast; linarith only [h.2]) (by push_cast; linarith only [h.1])

/-- **Joined hole (JH).** -/
theorem N2S.jh (hgap : ∀ m ∈ M, 23 / 60 - a ≤ m → m < 1 / 4 → False)
    (ht : 3 * (y - a - intervalMass M y) < intervalMass (Jset M) y)
    (hLc : 3 / 4 - 3 * a - τ ≤ 3 * intervalMass M y + intervalMass (Jset M) y)
    (hLh : 3 * a - 1 - τ + 4 * y ≤ 3 * (intervalMass M y + intervalMass (Jset M) y)) :
    2 * strip M a (23 / 60) + intervalMass M y + intervalMass (Jset M) y ≤
      2 * (23 / 60) - 1 + 2 * y := by
  set e := intervalMass M y
  set t := intervalMass (Jset M) y
  obtain ⟨c1, c2, c3, c4⟩ := S.caps
  have he : 0 ≤ y - a - e := by linarith
  have hg1 : (1 : ℕ) * (y - a - e) < t := by push_cast; linarith
  have hg2 : (2 : ℕ) * (y - a - e) < t := by push_cast; linarith
  have hg3 : (3 : ℕ) * (y - a - e) < t := by push_cast; linarith
  set Rc := 1 - 2 * a - 2 * y + e + t with hRc
  set Rh := (1 - 2 * y + e + t) / 2 with hRh
  have hnone : ∀ m ∈ M, 1 / 4 < m → m < Rh → m ≠ Rc → False := by
    intro m hm h1 h2 h3
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · -- chain hole
      by_cases k3 : m < 1 - 4 * y + 3 * e + t
      · exact S.hole_empty 3 (by norm_num) hm hg3 (by push_cast; linarith) (by push_cast; linarith)
      by_cases k2 : m < 1 - 3 * y + 2 * e + t - a
      · have hz : m + a ∈ M := S.W.C.add _ hm _ S.W.amem
        exact S.hole_empty 2 (by norm_num) hz hg2 (by push_cast; linarith [S.aτ, S.τy])
          (by push_cast; linarith)
      · have hz : m + 2 * a ∈ M := by
          have := S.W.C.add _ hm _ (S.W.C.toMon.nsmul_mem S.W.amem 2); push_cast at this; exact this
        exact S.hole_empty 1 (by norm_num) hz hg1 (by push_cast; linarith [S.aτ, S.τy])
          (by push_cast; linarith)
    · -- halved hole
      have hz : 2 * m ∈ M := by
        have := S.W.C.toMon.nsmul_mem hm 2; push_cast at this; exact this
      exact S.hole_empty 1 (by norm_num) hz hg1 (by push_cast; linarith) (by push_cast; linarith)
  have hRh : Rh ≤ 23 / 60 := by linarith [S.a5]
  have hsub : M ∩ Ioc (23 / 60 - a) (23 / 60) ⊆ ({1 / 4, Rc} : Set ℝ) ∪ Icc Rh (23 / 60) := by
    rintro m ⟨hm, h1, h2⟩
    by_cases hq : m = 1 / 4 ∨ m = Rc
    · left; rcases hq with rfl | rfl <;> simp
    push Not at hq
    right
    refine ⟨?_, h2⟩
    by_contra hc; push Not at hc
    rcases lt_or_gt_of_ne hq.1 with hl | hl
    · exact hgap m hm h1.le hl
    · exact hnone m hm hl hc hq.2
  have hm := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  have h0 : volume ({1 / 4, Rc} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  rw [h0, zero_add, Real.volume_Icc] at hm
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  have hp : strip M a (23 / 60) = (volume (M ∩ Ioc (23 / 60 - a) (23 / 60))).toReal := rfl
  linarith

theorem N2S.leaf (c : LCert) (hok : c.ok = true) (hd : c.d = 23 / 60) (hb : c.bound ≤ 1 / 6)
    (d1 : c.density = 1 → 2 * intervalMass M y ≤ y - a)
    (d2 : c.density = 2 → y - a ≤ 2 * intervalMass M y)
    (gp : c.gap = true → ∀ m ∈ M, 23 / 60 - a ≤ m → m < 1 / 4 → False)
    (j1 : c.joined = 1 → 3 * intervalMass M y + intervalMass (Jset M) y ≤ 3 * (y - a))
    (j2 : 2 ≤ c.joined → 3 * (y - a) ≤ 3 * intervalMass M y + intervalMass (Jset M) y)
    (j2' : c.joined = 2 → 3 * intervalMass M y + intervalMass (Jset M) y ≤ 3 / 4 - 3 * a - τ)
    (j3 : 3 ≤ c.joined → 3 / 4 - 3 * a - τ ≤ 3 * intervalMass M y + intervalMass (Jset M) y)
    (j3' : c.joined = 3 → 3 * (intervalMass M y + intervalMass (Jset M) y) ≤ 3 * a - 1 - τ + 4 * y)
    (j4 : c.joined = 4 → 3 * a - 1 - τ + 4 * y ≤ 3 * (intervalMass M y + intervalMass (Jset M) y) ∧
      2 * strip M a (23 / 60) + intervalMass M y + intervalMass (Jset M) y ≤ 2 * (23 / 60) - 1 + 2 * y)
    (f1 : c.fourA = 1 → intervalMass M y + intervalMass (Jset M) y ≤ y - a)
    (f2 : 2 ≤ c.fourA → y - a ≤ intervalMass M y + intervalMass (Jset M) y)
    (f2' : c.fourA = 2 → intervalMass M y + intervalMass (Jset M) y ≤ 4 * a - 1 + 2 * y)
    (f3 : c.fourA = 3 → intervalMass M y + intervalMass (Jset M) y ≤ 1 - 5 * a - τ)
    (hD : domHolds c.dom a τ y) :
    intervalMass M (23 / 60) + intervalMass (Jset M) (23 / 60) ≤ 1 / 6 := by
  have hdR : ((c.d : ℚ) : ℝ) = 23 / 60 := by rw [hd]; norm_num
  have := LCert.sound c hok (M := M) (τ := τ) (a := a) (y := y)
    ⟨S.W, S.ymem, S.ay, (by rw [hdR]; exact S.ymax), d1, d2, (by rw [hdR]; exact gp), j1, j2, j2',
      j3, j3', (by rw [hdR]; exact j4), f1, f2, f2', f3⟩ hD
  rw [hdR] at this
  exact this.trans ((Rat.cast_le (K := ℝ)).mpr hb |>.trans_eq (by norm_num))

end

/-- Vacuous metadata hypotheses for a concrete certificate. -/
macro "vac " c:ident : term => `(fun h => absurd h (by decide))

/-- Uniform domain certificate. Only the interval, birth side, order and sign matter. -/
private theorem region23 {c : LCert} {a τ y : ℝ} {lo hi : ℚ}
    (cfg : c.d = 23/60 ∧ c.alo = lo ∧ c.ahi = hi ∧ c.tlo = lo ∧ c.thi = 23/120 ∧
      c.ylo = none ∧ c.yhi = none)
    (ha : (lo : ℝ) ≤ a) (hb : a ≤ hi) (hat : a ≤ τ) (ht : τ ≤ y) (ht2 : τ ≤ 23/120)
    (hy : y ≤ 23/60-a) (hm : 5/32 ≤ a) (hd : 23/120 ≤ y)
    (hl : c.after = false → τ+y ≤ 23/60) (hr : c.after = true → 23/60 ≤ τ+y)
    (ho : c.order = 1 → 3*y ≤ 4*a) (ho' : c.order = 2 → 4*a ≤ 3*y)
    (hs : c.sign = 1 → 4*a+τ-y ≤ 1-23/60) (hs' : c.sign = 2 → 1-23/60 ≤ 4*a+τ-y) :
    domHolds c.dom a τ y := by
  obtain ⟨d,l,h,t,u,p,q⟩ := cfg
  apply LCert.dom_of c
  · rwa [l]
  · rwa [h]
  · rw [t]; exact ha.trans hat
  · rw [u]; push_cast; exact ht2
  · exact hat
  · rw [d]; push_cast; linarith only [hm]
  · rw [d]; push_cast; linarith only [hd,hy]
  · exact ht
  · rw [d]; push_cast; linarith only [hy]
  · rw [d]; push_cast; linarith only [hd]
  · rw [d]; push_cast; exact hl
  · rw [d]; push_cast; exact hr
  · exact p
  · exact q
  · exact ho
  · exact ho'
  · rw [d]; push_cast; exact hs
  · rw [d]; push_cast; exact hs'

theorem a23_n2 : A23N2 := by
  intro M τ a W haτ hτd ⟨ha1, hτ2⟩ hT
  unfold Tset
  -- lower minimum: words
  rcases le_total a (5 / 32) with hal | hal
  · have := word_branch Data.a23n2w_all_ok Data.a23n2w_db Data.a23n2w_cover_ok W (by
      intro g hg
      simp only [Data.a23n2w_cover_region, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [Aff.ev] <;> linarith)
    push_cast at this; exact this
  -- the actual endpoint
  set SL : ℝ := 23 / 60 - a with hSL
  have hτSL : τ ≤ SL := by linarith
  set Sy := M ∩ Icc a SL
  have hSne : Sy.Nonempty := ⟨τ, W.C.τmem, haτ, hτSL⟩
  have hSb : BddAbove Sy := ⟨SL, fun x hx => hx.2.2⟩
  have hScl : IsClosed Sy := W.C.closed.inter isClosed_Icc
  set y := sSup Sy
  have hyS : y ∈ Sy := hScl.csSup_mem hSne hSb
  have hτy : τ ≤ y := le_csSup hSb ⟨W.C.τmem, haτ, hτSL⟩
  have S : N2S M τ a y := ⟨W, haτ, hal, hτ2, hyS.1, hyS.2.1, hτy, hyS.2.2, fun m hm h1 h2 => by
    have := le_csSup hSb ⟨hm, by linarith [hyS.2.1], h2⟩; linarith⟩
  have hyd : y ≤ 23 / 60 - a := hyS.2.2
  have hay : a ≤ y := hyS.2.1
  -- 1. `y ≤ d/2`
  rcases le_total y (23 / 120) with hy2 | hy2
  · exact S.small_y hy2
  -- 2. late safe birth
  rcases le_total (23 / 60) (τ + y) with hbirth | hbirth
  · exact S.leaf Data.a23n2_04 Data.a23n2_04_ok rfl (by norm_num [Data.a23n2_04])
      (vac Data.a23n2_04) (vac Data.a23n2_04) (vac Data.a23n2_04) (vac Data.a23n2_04)
      (vac Data.a23n2_04) (vac Data.a23n2_04) (vac Data.a23n2_04) (vac Data.a23n2_04)
      (vac Data.a23n2_04) (vac Data.a23n2_04) (vac Data.a23n2_04) (vac Data.a23n2_04)
      (vac Data.a23n2_04) (region23 (lo := 3/20) (hi := 23/120) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact by linarith only [hal]) (by push_cast; exact by linarith only [hyd,hy2]) haτ hτy hτ2 hyd hal hy2
                (vac Data.a23n2_04) (fun _ => hbirth) (vac Data.a23n2_04) (vac Data.a23n2_04) (vac Data.a23n2_04) (vac Data.a23n2_04))
  -- 3. sparse bottom source
  rcases le_total (2 * intervalMass M y) (y - a) with hsp | hdn
  · have hw := S.yword hy2 hbirth
    have hs := S.short
    obtain ⟨c1, c2, c3, c4⟩ := S.caps
    rw [S.Fd, S.Td] at hw ⊢
    linarith [S.aτ]
  -- 4. an actual point in `[d-a, 1/4]`
  by_cases hpt : ∃ x ∈ M, 23 / 60 - a ≤ x ∧ x ≤ 1 / 4
  · obtain ⟨x, hx, h1, h2⟩ := hpt
    exact S.early_point hx h1 h2
  push Not at hpt
  have hgap : ∀ m ∈ M, 23 / 60 - a ≤ m → m < 1 / 4 → False :=
    fun m hm h1 h2 => absurd h2.le (not_le.mpr (hpt m hm h1))
  set e := intervalMass M y with he
  set t := intervalMass (Jset M) y with ht
  -- 5. endpoint order `3y ≥ 4a`
  rcases le_total (4 * a) (3 * y) with hord | hord
  · rcases le_total (4 / 25) a with ha4 | ha4
    · have := S.yword hy2 hbirth; linarith
    · exact S.leaf Data.a23n2_11 Data.a23n2_11_ok rfl (by norm_num [Data.a23n2_11])
        (vac Data.a23n2_11) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_11)
        (vac Data.a23n2_11) (vac Data.a23n2_11) (vac Data.a23n2_11) (vac Data.a23n2_11)
        (vac Data.a23n2_11) (vac Data.a23n2_11) (vac Data.a23n2_11) (vac Data.a23n2_11)
        (vac Data.a23n2_11) (region23 (lo := 5/32) (hi := 4/25) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hal) (by push_cast; exact ha4) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_11) (vac Data.a23n2_11) (fun _ => hord) (vac Data.a23n2_11) (vac Data.a23n2_11))
  -- 6. `3y ≤ 4a`
  have hHw : intervalMass M y + intervalMass (Jset M) y ≤ 2 * (y - a) := by
    obtain ⟨c1, c2, c3, c4⟩ := S.caps; linarith [S.aτ]
  rcases le_total a (4 / 25) with hlo | hlo
  · -- lower interval: sign of `Z` and the `4a` tree
    rcases le_total (4 * a + τ - y) (1 - 23 / 60) with hz | hz
    · by_cases hstrict : y - a < e + t
      · rcases S.fourA hstrict with hfa | hfa
        · exact S.leaf Data.a23n2_07 Data.a23n2_07_ok rfl (by norm_num [Data.a23n2_07])
              (vac Data.a23n2_07) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_07) (vac Data.a23n2_07) (vac Data.a23n2_07) (vac Data.a23n2_07) (vac Data.a23n2_07) (vac Data.a23n2_07) (vac Data.a23n2_07) (fun _ => hstrict.le) (fun _ => hfa) (vac Data.a23n2_07)
              (region23 (lo := 5/32) (hi := 4/25) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hal) (by push_cast; exact hlo) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_07) (fun _ => hord) (vac Data.a23n2_07) (fun _ => hz) (vac Data.a23n2_07))
        · exact S.leaf Data.a23n2_05 Data.a23n2_05_ok rfl (by norm_num [Data.a23n2_05])
              (vac Data.a23n2_05) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_05) (vac Data.a23n2_05) (vac Data.a23n2_05) (vac Data.a23n2_05) (vac Data.a23n2_05) (vac Data.a23n2_05) (vac Data.a23n2_05) (fun _ => hstrict.le) (vac Data.a23n2_05) (fun _ => hfa)
              (region23 (lo := 5/32) (hi := 4/25) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hal) (by push_cast; exact hlo) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_05) (fun _ => hord) (vac Data.a23n2_05) (fun _ => hz) (vac Data.a23n2_05))
      · push Not at hstrict
        have hbad := hstrict
        exact S.leaf Data.a23n2_06 Data.a23n2_06_ok rfl (by norm_num [Data.a23n2_06])
              (vac Data.a23n2_06) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_06) (vac Data.a23n2_06) (vac Data.a23n2_06) (vac Data.a23n2_06) (vac Data.a23n2_06) (vac Data.a23n2_06) (fun _ => hbad) (vac Data.a23n2_06) (vac Data.a23n2_06) (vac Data.a23n2_06)
              (region23 (lo := 5/32) (hi := 4/25) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hal) (by push_cast; exact hlo) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_06) (fun _ => hord) (vac Data.a23n2_06) (fun _ => hz) (vac Data.a23n2_06))
    · by_cases hstrict : y - a < e + t
      · rcases S.fourA hstrict with hfa | hfa
        · exact S.leaf Data.a23n2_10 Data.a23n2_10_ok rfl (by norm_num [Data.a23n2_10])
              (vac Data.a23n2_10) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_10) (vac Data.a23n2_10) (vac Data.a23n2_10) (vac Data.a23n2_10) (vac Data.a23n2_10) (vac Data.a23n2_10) (vac Data.a23n2_10) (fun _ => hstrict.le) (fun _ => hfa) (vac Data.a23n2_10)
              (region23 (lo := 5/32) (hi := 4/25) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hal) (by push_cast; exact hlo) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_10) (fun _ => hord) (vac Data.a23n2_10) (vac Data.a23n2_10) (fun _ => hz))
        · exact S.leaf Data.a23n2_08 Data.a23n2_08_ok rfl (by norm_num [Data.a23n2_08])
              (vac Data.a23n2_08) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_08) (vac Data.a23n2_08) (vac Data.a23n2_08) (vac Data.a23n2_08) (vac Data.a23n2_08) (vac Data.a23n2_08) (vac Data.a23n2_08) (fun _ => hstrict.le) (vac Data.a23n2_08) (fun _ => hfa)
              (region23 (lo := 5/32) (hi := 4/25) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hal) (by push_cast; exact hlo) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_08) (fun _ => hord) (vac Data.a23n2_08) (vac Data.a23n2_08) (fun _ => hz))
      · push Not at hstrict
        have hbad := hstrict
        exact S.leaf Data.a23n2_09 Data.a23n2_09_ok rfl (by norm_num [Data.a23n2_09])
              (vac Data.a23n2_09) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_09) (vac Data.a23n2_09) (vac Data.a23n2_09) (vac Data.a23n2_09) (vac Data.a23n2_09) (vac Data.a23n2_09) (fun _ => hbad) (vac Data.a23n2_09) (vac Data.a23n2_09) (vac Data.a23n2_09)
              (region23 (lo := 5/32) (hi := 4/25) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hal) (by push_cast; exact hlo) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_09) (fun _ => hord) (vac Data.a23n2_09) (vac Data.a23n2_09) (fun _ => hz))
  rcases le_total a (1 / 6) with hmid | hup
  · -- core interval: the joined-hole tree
    by_cases hj : 3 * (y - a - e) < t
    · have hj2 : 3 * (y - a) ≤ 3 * e + t := by linarith
      by_cases hlc : 3 * e + t < 3 / 4 - 3 * a - τ
      · exact S.leaf Data.a23n2_18 Data.a23n2_18_ok rfl (by norm_num [Data.a23n2_18])
              (vac Data.a23n2_18) (vac Data.a23n2_18) (fun _ => hgap) (vac Data.a23n2_18) (fun _ => hj2) (fun _ => hlc.le) (vac Data.a23n2_18) (vac Data.a23n2_18) (vac Data.a23n2_18) (vac Data.a23n2_18) (vac Data.a23n2_18) (vac Data.a23n2_18) (vac Data.a23n2_18)
              (region23 (lo := 4/25) (hi := 1/6) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hlo) (by push_cast; exact hmid) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_18) (fun _ => hord) (vac Data.a23n2_18) (vac Data.a23n2_18) (vac Data.a23n2_18))
      · push Not at hlc
        have hlc' := hlc
        by_cases hlh : 3 * (e + t) < 3 * a - 1 - τ + 4 * y
        · exact S.leaf Data.a23n2_19 Data.a23n2_19_ok rfl (by norm_num [Data.a23n2_19])
              (vac Data.a23n2_19) (vac Data.a23n2_19) (fun _ => hgap) (vac Data.a23n2_19) (fun _ => hj2) (vac Data.a23n2_19) (fun _ => hlc') (fun _ => hlh.le) (vac Data.a23n2_19) (vac Data.a23n2_19) (vac Data.a23n2_19) (vac Data.a23n2_19) (vac Data.a23n2_19)
              (region23 (lo := 4/25) (hi := 1/6) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hlo) (by push_cast; exact hmid) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_19) (fun _ => hord) (vac Data.a23n2_19) (vac Data.a23n2_19) (vac Data.a23n2_19))
        · push Not at hlh
          have hlh' := hlh
          have hjh := S.jh hgap hj hlc hlh
          rcases le_total (4 * a + τ - y) (1 - 23 / 60) with hz | hz
          · exact S.leaf Data.a23n2_14 Data.a23n2_14_ok rfl (by norm_num [Data.a23n2_14])
              (vac Data.a23n2_14) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_14) (fun _ => hj2) (vac Data.a23n2_14) (fun _ => hlc') (vac Data.a23n2_14) (fun _ => ⟨hlh', hjh⟩) (vac Data.a23n2_14) (vac Data.a23n2_14) (vac Data.a23n2_14) (vac Data.a23n2_14)
              (region23 (lo := 4/25) (hi := 1/6) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hlo) (by push_cast; exact hmid) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_14) (fun _ => hord) (vac Data.a23n2_14) (fun _ => hz) (vac Data.a23n2_14))
          · exact S.leaf Data.a23n2_13 Data.a23n2_13_ok rfl (by norm_num [Data.a23n2_13])
              (vac Data.a23n2_13) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_13) (fun _ => hj2) (vac Data.a23n2_13) (fun _ => hlc') (vac Data.a23n2_13) (fun _ => ⟨hlh', hjh⟩) (vac Data.a23n2_13) (vac Data.a23n2_13) (vac Data.a23n2_13) (vac Data.a23n2_13)
              (region23 (lo := 4/25) (hi := 1/6) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hlo) (by push_cast; exact hmid) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_13) (fun _ => hord) (vac Data.a23n2_13) (vac Data.a23n2_13) (fun _ => hz))
    · push Not at hj
      have hjb : 3 * e + t ≤ 3 * (y - a) := by linarith
      rcases le_total (4 * a + τ - y) (1 - 23 / 60) with hz | hz
      · by_cases hstrict : y - a < e + t
        · rcases S.fourA hstrict with hfa | hfa
          · exact S.leaf Data.a23n2_16 Data.a23n2_16_ok rfl (by norm_num [Data.a23n2_16])
              (vac Data.a23n2_16) (fun _ => hdn) (fun _ => hgap) (fun _ => hjb) (vac Data.a23n2_16) (vac Data.a23n2_16) (vac Data.a23n2_16) (vac Data.a23n2_16) (vac Data.a23n2_16) (vac Data.a23n2_16) (fun _ => hstrict.le) (fun _ => hfa) (vac Data.a23n2_16)
              (region23 (lo := 4/25) (hi := 1/6) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hlo) (by push_cast; exact hmid) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_16) (fun _ => hord) (vac Data.a23n2_16) (fun _ => hz) (vac Data.a23n2_16))
          · exact S.leaf Data.a23n2_17 Data.a23n2_17_ok rfl (by norm_num [Data.a23n2_17])
              (vac Data.a23n2_17) (fun _ => hdn) (fun _ => hgap) (fun _ => hjb) (vac Data.a23n2_17) (vac Data.a23n2_17) (vac Data.a23n2_17) (vac Data.a23n2_17) (vac Data.a23n2_17) (vac Data.a23n2_17) (fun _ => hstrict.le) (vac Data.a23n2_17) (fun _ => hfa)
              (region23 (lo := 4/25) (hi := 1/6) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hlo) (by push_cast; exact hmid) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_17) (fun _ => hord) (vac Data.a23n2_17) (fun _ => hz) (vac Data.a23n2_17))
        · push Not at hstrict
          have hbad := hstrict
          exact S.leaf Data.a23n2_15 Data.a23n2_15_ok rfl (by norm_num [Data.a23n2_15])
              (vac Data.a23n2_15) (fun _ => hdn) (fun _ => hgap) (fun _ => hjb) (vac Data.a23n2_15) (vac Data.a23n2_15) (vac Data.a23n2_15) (vac Data.a23n2_15) (vac Data.a23n2_15) (fun _ => hbad) (vac Data.a23n2_15) (vac Data.a23n2_15) (vac Data.a23n2_15)
              (region23 (lo := 4/25) (hi := 1/6) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hlo) (by push_cast; exact hmid) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_15) (fun _ => hord) (vac Data.a23n2_15) (fun _ => hz) (vac Data.a23n2_15))
      · exact S.leaf Data.a23n2_12 Data.a23n2_12_ok rfl (by norm_num [Data.a23n2_12])
              (vac Data.a23n2_12) (fun _ => hdn) (fun _ => hgap) (fun _ => hjb) (vac Data.a23n2_12) (vac Data.a23n2_12) (vac Data.a23n2_12) (vac Data.a23n2_12) (vac Data.a23n2_12) (vac Data.a23n2_12) (vac Data.a23n2_12) (vac Data.a23n2_12) (vac Data.a23n2_12)
              (region23 (lo := 4/25) (hi := 1/6) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hlo) (by push_cast; exact hmid) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_12) (fun _ => hord) (vac Data.a23n2_12) (vac Data.a23n2_12) (fun _ => hz))
  · -- upper interval: `Z ≥ 0` automatically
    have hz : 1 - 23 / 60 ≤ 4 * a + τ - y := by linarith
    by_cases hj : 3 * (y - a - e) < t
    · have hj2 : 3 * (y - a) ≤ 3 * e + t := by linarith
      by_cases hlc : 3 * e + t < 3 / 4 - 3 * a - τ
      · exact S.leaf Data.a23n2_21 Data.a23n2_21_ok rfl (by norm_num [Data.a23n2_21])
              (vac Data.a23n2_21) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_21) (fun _ => hj2) (fun _ => hlc.le) (vac Data.a23n2_21) (vac Data.a23n2_21) (vac Data.a23n2_21) (vac Data.a23n2_21) (vac Data.a23n2_21) (vac Data.a23n2_21) (vac Data.a23n2_21)
              (region23 (lo := 1/6) (hi := 23/120) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hup) (by push_cast; exact by linarith only [hyd,hy2]) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_21) (fun _ => hord) (vac Data.a23n2_21) (vac Data.a23n2_21) (fun _ => hz))
      · push Not at hlc
        have hlc' := hlc
        by_cases hlh : 3 * (e + t) < 3 * a - 1 - τ + 4 * y
        · exact S.leaf Data.a23n2_22 Data.a23n2_22_ok rfl (by norm_num [Data.a23n2_22])
              (vac Data.a23n2_22) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_22) (fun _ => hj2) (vac Data.a23n2_22) (fun _ => hlc') (fun _ => hlh.le) (vac Data.a23n2_22) (vac Data.a23n2_22) (vac Data.a23n2_22) (vac Data.a23n2_22) (vac Data.a23n2_22)
              (region23 (lo := 1/6) (hi := 23/120) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hup) (by push_cast; exact by linarith only [hyd,hy2]) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_22) (fun _ => hord) (vac Data.a23n2_22) (vac Data.a23n2_22) (fun _ => hz))
        · push Not at hlh
          have hlh' := hlh
          have hjh := S.jh hgap hj hlc hlh
          exact S.leaf Data.a23n2_23 Data.a23n2_23_ok rfl (by norm_num [Data.a23n2_23])
              (vac Data.a23n2_23) (fun _ => hdn) (fun _ => hgap) (vac Data.a23n2_23) (fun _ => hj2) (vac Data.a23n2_23) (fun _ => hlc') (vac Data.a23n2_23) (fun _ => ⟨hlh', hjh⟩) (vac Data.a23n2_23) (vac Data.a23n2_23) (vac Data.a23n2_23) (vac Data.a23n2_23)
              (region23 (lo := 1/6) (hi := 23/120) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hup) (by push_cast; exact by linarith only [hyd,hy2]) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_23) (fun _ => hord) (vac Data.a23n2_23) (vac Data.a23n2_23) (fun _ => hz))
    · push Not at hj
      have hjb : 3 * e + t ≤ 3 * (y - a) := by linarith
      exact S.leaf Data.a23n2_20 Data.a23n2_20_ok rfl (by norm_num [Data.a23n2_20])
              (vac Data.a23n2_20) (fun _ => hdn) (fun _ => hgap) (fun _ => hjb) (vac Data.a23n2_20) (vac Data.a23n2_20) (vac Data.a23n2_20) (vac Data.a23n2_20) (vac Data.a23n2_20) (vac Data.a23n2_20) (vac Data.a23n2_20) (vac Data.a23n2_20) (vac Data.a23n2_20)
              (region23 (lo := 1/6) (hi := 23/120) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by push_cast; exact hup) (by push_cast; exact by linarith only [hyd,hy2]) haτ hτy hτ2 hyd hal hy2
                (fun _ => hbirth) (vac Data.a23n2_20) (fun _ => hord) (vac Data.a23n2_20) (vac Data.a23n2_20) (fun _ => hz))

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.Data.A23RW0`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `remaining/001_word_n3_m1.json` -/
def a23rw0_000 : WCert :=
  { d := (23/60 : ℚ), alo := (31/1000 : ℚ), ahi := (23/120 : ℚ), tlo := (31/1000 : ℚ), thi := (13/35 : ℚ), n := 3, m := 1, guard := 0, bound := (391/2600 : ℚ),
    rows := [
      ((19/65 : ℚ), .plast),
      ((23/130 : ℚ), .P [1, 1, 0] [(3, (1 : ℚ)), (5, (2 : ℚ))]),
      ((23/130 : ℚ), .Q 0 [0, 1, 2] [(5, (6 : ℚ))]),
      ((23/130 : ℚ), .overQ 0 [1, 0, 2] ⟨(13/60 : ℚ), (-39/23 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (39/23 : ℚ))] [(5, (76/23 : ℚ))]),
      ((42/65 : ℚ), .Q 0 [1, 1, 0] [(5, (2 : ℚ))])] }
theorem a23rw0_000_ok : a23rw0_000.ok = true := by decide +kernel

/-- `remaining/002_word_n4_m1.json` -/
def a23rw0_001 : WCert :=
  { d := (23/60 : ℚ), alo := (31/1000 : ℚ), ahi := (23/120 : ℚ), tlo := (31/1000 : ℚ), thi := (13/35 : ℚ), n := 4, m := 1, guard := 0, bound := (161/1080 : ℚ),
    rows := [
      ((2/3 : ℚ), .Q 0 [1, 1, 0, 0] [(5, (2 : ℚ))]),
      ((1/3 : ℚ), .Q 0 [1, 0, 0, 2] [(5, (7 : ℚ))]),
      ((1/3 : ℚ), .Q 0 [0, 1, 1, 1] [(5, (7 : ℚ))]),
      ((2/9 : ℚ), .Q 0 [0, 0, 3, 0] [(5, (7 : ℚ))]),
      ((14/9 : ℚ), .dom 6)] }
theorem a23rw0_001_ok : a23rw0_001.ok = true := by decide +kernel

/-- `remaining/003_word_n4_m2.json` -/
def a23rw0_002 : WCert :=
  { d := (23/60 : ℚ), alo := (31/1000 : ℚ), ahi := (23/120 : ℚ), tlo := (31/1000 : ℚ), thi := (13/35 : ℚ), n := 4, m := 2, guard := 0, bound := (1/6 : ℚ),
    rows := [
      ((1 : ℚ), .Q 0 [1, 1, 0, 0] [(5, (2 : ℚ))]),
      ((33/46 : ℚ), .Q 1 [0, 2, 0, 1] [(5, (7 : ℚ))]),
      ((1/46 : ℚ), .Q 1 [0, 0, 0, 5] [(5, (17 : ℚ))]),
      ((40/23 : ℚ), .dom 6)] }
theorem a23rw0_002_ok : a23rw0_002.ok = true := by decide +kernel

/-- `remaining/004_word_n5_m1.json` -/
def a23rw0_003 : WCert :=
  { d := (23/60 : ℚ), alo := (31/1000 : ℚ), ahi := (23/120 : ℚ), tlo := (31/1000 : ℚ), thi := (13/35 : ℚ), n := 5, m := 1, guard := 0, bound := (23/150 : ℚ),
    rows := [
      ((1/2 : ℚ), .Q 0 [1, 0, 1, 0, 0] [(5, (3 : ℚ))]),
      ((1/2 : ℚ), .Q 0 [0, 2, 0, 0, 0] [(5, (3 : ℚ))]),
      ((1/2 : ℚ), .Q 0 [1, 0, 0, 0, 2] [(5, (9 : ℚ))]),
      ((1/2 : ℚ), .Q 0 [0, 0, 1, 2, 0] [(5, (9 : ℚ))]),
      ((2 : ℚ), .dom 6)] }
theorem a23rw0_003_ok : a23rw0_003.ok = true := by decide +kernel

/-- `remaining/005_word_n5_m2.json` -/
def a23rw0_004 : WCert :=
  { d := (23/60 : ℚ), alo := (31/1000 : ℚ), ahi := (23/120 : ℚ), tlo := (31/1000 : ℚ), thi := (13/35 : ℚ), n := 5, m := 2, guard := 0, bound := (1/6 : ℚ),
    rows := [
      ((85/46 : ℚ), .Q 0 [1, 0, 1, 0, 0] [(5, (3 : ℚ))]),
      ((15/46 : ℚ), .Q 1 [0, 1, 0, 0, 3] [(5, (15 : ℚ))]),
      ((50/23 : ℚ), .dom 6)] }
theorem a23rw0_004_ok : a23rw0_004.ok = true := by decide +kernel

/-- `remaining/006_word_n5_m3.json` -/
def a23rw0_005 : WCert :=
  { d := (23/60 : ℚ), alo := (31/1000 : ℚ), ahi := (23/120 : ℚ), tlo := (31/1000 : ℚ), thi := (13/35 : ℚ), n := 5, m := 3, guard := 0, bound := (322/1989 : ℚ),
    rows := [
      ((1/221 : ℚ), .Q 0 [1, 0, 0, 0, 2] [(5, (9 : ℚ))]),
      ((71/663 : ℚ), .overQ 0 [1, 1, 0, 0, 0] ⟨(2/15 : ℚ), (-40/23 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (40/23 : ℚ))] [(5, (6/23 : ℚ))]),
      ((73/221 : ℚ), .overQ 1 [1, 0, 0, 0, 3] ⟨(2/15 : ℚ), (-40/23 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (40/23 : ℚ))] [(5, (282/23 : ℚ))]),
      ((148/221 : ℚ), .Q 1 [1, 1, 0, 0, 0] [(5, (3 : ℚ))]),
      ((148/663 : ℚ), .Q 2 [0, 1, 1, 1, 0] [(5, (9 : ℚ))]),
      ((515/663 : ℚ), .overQ 2 [1, 0, 1, 1, 0] ⟨(2/15 : ℚ), (-40/23 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (40/23 : ℚ))] [(5, (144/23 : ℚ))])] }
theorem a23rw0_005_ok : a23rw0_005.ok = true := by decide +kernel

/-- `remaining/007_word_n3_m2_a23_240.json` -/
def a23rw0_006 : WCert :=
  { d := (23/60 : ℚ), alo := (23/240 : ℚ), ahi := (1/10 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 3, m := 2, guard := 0, bound := (8/55 : ℚ),
    rows := [
      ((1 : ℚ), .Q 0 [1, 1, 0] [(5, (2 : ℚ))]),
      ((3/11 : ℚ), .Q 1 [0, 2, 1] [(5, (6 : ℚ))]),
      ((2/11 : ℚ), .Q 1 [0, 0, 4] [(5, (10 : ℚ))]),
      ((16/11 : ℚ), .dom 1)] }
theorem a23rw0_006_ok : a23rw0_006.ok = true := by decide +kernel

/-- `remaining/008_word_n3_m2_a1_10.json` -/
def a23rw0_007 : WCert :=
  { d := (23/60 : ℚ), alo := (1/10 : ℚ), ahi := (11/100 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 3, m := 2, guard := 0, bound := (4/25 : ℚ),
    rows := [
      ((1 : ℚ), .Q 0 [1, 1, 0] [(0, (2 : ℚ))]),
      ((3/11 : ℚ), .Q 1 [0, 2, 1] [(0, (6 : ℚ))]),
      ((2/11 : ℚ), .Q 1 [0, 0, 4] [(0, (10 : ℚ))]),
      ((16/11 : ℚ), .dom 1)] }
theorem a23rw0_007_ok : a23rw0_007.ok = true := by decide +kernel

/-- `remaining/009_word_n3_m2_a11_100.json` -/
def a23rw0_008 : WCert :=
  { d := (23/60 : ℚ), alo := (11/100 : ℚ), ahi := (3/25 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 3, m := 2, guard := 0, bound := (33/200 : ℚ),
    rows := [
      ((11/8 : ℚ), .dom 1),
      ((1/8 : ℚ), .Q 0 [1, 0, 2] [(0, (5 : ℚ))]),
      ((1/2 : ℚ), .Q 0 [1, 1, 0] [(0, (2 : ℚ))]),
      ((3/4 : ℚ), .Q 1 [1, 1, 1] [(0, (5 : ℚ))])] }
theorem a23rw0_008_ok : a23rw0_008.ok = true := by decide +kernel

/-- `remaining/010_word_1_8.json` -/
def a23rw0_009 : WCert :=
  { d := (23/60 : ℚ), alo := (1/8 : ℚ), ahi := (23/180 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 3, m := 2, guard := 0, bound := (79/480 : ℚ),
    rows := [
      ((1 : ℚ), .plast),
      ((7/4 : ℚ), .dom 0),
      ((1 : ℚ), .Q 0 [1, 1, 0] [(0, (2 : ℚ))]),
      ((1/4 : ℚ), .Q 1 [0, 3, 0] [(0, (5 : ℚ))])] }
theorem a23rw0_009_ok : a23rw0_009.ok = true := by decide +kernel

/-- `remaining/011_word_n3_m3_a23_240.json` -/
def a23rw0_010 : WCert :=
  { d := (23/60 : ℚ), alo := (23/240 : ℚ), ahi := (1/10 : ℚ), tlo := (31/1000 : ℚ), thi := (13/35 : ℚ), n := 3, m := 3, guard := 0, bound := (9/55 : ℚ),
    rows := [
      ((6/11 : ℚ), .Q 1 [2, 0, 0] [(5, (2 : ℚ))]),
      ((10/11 : ℚ), .Q 0 [0, 1, 2] [(5, (6 : ℚ))]),
      ((2/11 : ℚ), .Q 2 [0, 3, 0] [(5, (6 : ℚ))]),
      ((18/11 : ℚ), .dom 1)] }
theorem a23rw0_010_ok : a23rw0_010.ok = true := by decide +kernel

/-- `remaining/012_word_n4_m3_a23_300.json` -/
def a23rw0_011 : WCert :=
  { d := (23/60 : ℚ), alo := (23/300 : ℚ), ahi := (2/25 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 4, m := 3, guard := 0, bound := (26/175 : ℚ),
    rows := [
      ((29/35 : ℚ), .Q 0 [1, 1, 0, 0] [(5, (2 : ℚ))]),
      ((17/35 : ℚ), .Q 1 [0, 1, 2, 0] [(5, (7 : ℚ))]),
      ((12/35 : ℚ), .Q 2 [1, 0, 2, 0] [(5, (7 : ℚ))]),
      ((1/5 : ℚ), .Q 1 [0, 0, 0, 5] [(5, (17 : ℚ))]),
      ((13/7 : ℚ), .dom 1)] }
theorem a23rw0_011_ok : a23rw0_011.ok = true := by decide +kernel

/-- `remaining/013_word_n4_m3_a2_25.json` -/
def a23rw0_012 : WCert :=
  { d := (23/60 : ℚ), alo := (2/25 : ℚ), ahi := (17/200 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 4, m := 3, guard := 0, bound := (221/1400 : ℚ),
    rows := [
      ((29/35 : ℚ), .Q 0 [1, 1, 0, 0] [(0, (2 : ℚ))]),
      ((17/35 : ℚ), .Q 1 [0, 1, 2, 0] [(0, (7 : ℚ))]),
      ((12/35 : ℚ), .Q 2 [1, 0, 2, 0] [(0, (7 : ℚ))]),
      ((1/5 : ℚ), .Q 1 [0, 0, 0, 5] [(0, (17 : ℚ))]),
      ((13/7 : ℚ), .dom 1)] }
theorem a23rw0_012_ok : a23rw0_012.ok = true := by decide +kernel

/-- `remaining/014_word_n4_m3_a17_200.json` -/
def a23rw0_013 : WCert :=
  { d := (23/60 : ℚ), alo := (17/200 : ℚ), ahi := (9/100 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 4, m := 3, guard := 0, bound := (81/500 : ℚ),
    rows := [
      ((1/5 : ℚ), .Q 0 [1, 1, 0, 0] [(0, (2 : ℚ))]),
      ((4/5 : ℚ), .Q 1 [2, 0, 0, 0] [(0, (2 : ℚ))]),
      ((1/5 : ℚ), .Q 1 [0, 1, 1, 2] [(0, (11 : ℚ))]),
      ((3/5 : ℚ), .Q 2 [0, 1, 2, 1] [(0, (11 : ℚ))]),
      ((9/5 : ℚ), .dom 1)] }
theorem a23rw0_013_ok : a23rw0_013.ok = true := by decide +kernel

/-- `remaining/015_word_n4_m3_a9_100.json` -/
def a23rw0_014 : WCert :=
  { d := (23/60 : ℚ), alo := (9/100 : ℚ), ahi := (23/240 : ℚ), tlo := (7/100 : ℚ), thi := (23/120 : ℚ), n := 4, m := 3, guard := 0, bound := (437/2700 : ℚ),
    rows := [
      ((19/45 : ℚ), .plast),
      ((13/15 : ℚ), .Q 0 [0, 1, 2, 0] [(0, (6 : ℚ))]),
      ((2/15 : ℚ), .Q 0 [1, 0, 1, 1] [(0, (6 : ℚ))]),
      ((4/9 : ℚ), .Q 1 [1, 1, 0, 1] [(0, (6 : ℚ))]),
      ((8/45 : ℚ), .Q 1 [2, 0, 0, 0] [(0, (2 : ℚ))]),
      ((1/15 : ℚ), .Q 2 [1, 1, 1, 0] [(0, (6 : ℚ))])] }
theorem a23rw0_014_ok : a23rw0_014.ok = true := by decide +kernel

/-- `remaining/023_word_006_word.json` -/
def a23rw0_015 : WCert :=
  { d := (23/60 : ℚ), alo := (1/10 : ℚ), ahi := (21/200 : ℚ), tlo := (1/10 : ℚ), thi := (29/240 : ℚ), n := 3, m := 3, guard := 0, bound := (203/1220 : ℚ),
    rows := [
      ((1/61 : ℚ), .Q 0 [1, 1, 0] [(0, (2 : ℚ))]),
      ((1/61 : ℚ), .Q 1 [0, 2, 1] [(0, (6 : ℚ))]),
      ((60/61 : ℚ), .Q 1 [2, 0, 0] [(0, (2 : ℚ))]),
      ((17/183 : ℚ), .Q 2 [0, 0, 5] [(0, (13 : ℚ))]),
      ((29/61 : ℚ), .overQ 2 [0, 2, 2] ⟨(7/20 : ℚ), (-10/3 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (10/3 : ℚ))] [(0, (17/3 : ℚ))])] }
theorem a23rw0_015_ok : a23rw0_015.ok = true := by decide +kernel

/-- `remaining/024_word_008_word.json` -/
def a23rw0_016 : WCert :=
  { d := (23/60 : ℚ), alo := (1/10 : ℚ), ahi := (21/200 : ℚ), tlo := (29/240 : ℚ), thi := (17/120 : ℚ), n := 3, m := 3, guard := 0, bound := (203/1220 : ℚ),
    rows := [
      ((1 : ℚ), .Q 1 [2, 0, 0] [(0, (2 : ℚ))]),
      ((17/183 : ℚ), .Q 2 [0, 0, 5] [(0, (13 : ℚ))]),
      ((29/61 : ℚ), .overQ 2 [0, 2, 2] ⟨(7/20 : ℚ), (-10/3 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (10/3 : ℚ))] [(0, (17/3 : ℚ))]),
      ((1/61 : ℚ), .Q 2 [0, 3, 0] [(0, (6 : ℚ))])] }
theorem a23rw0_016_ok : a23rw0_016.ok = true := by decide +kernel

/-- `remaining/027_word_015_word.json` -/
def a23rw0_017 : WCert :=
  { d := (23/60 : ℚ), alo := (43/400 : ℚ), ahi := (11/100 : ℚ), tlo := (43/400 : ℚ), thi := (271/2400 : ℚ), n := 3, m := 3, guard := 0, bound := (33/200 : ℚ),
    rows := [
      ((3/2 : ℚ), .dom 1),
      ((1 : ℚ), .Q 0 [1, 0, 2] [(0, (5 : ℚ))]),
      ((1/2 : ℚ), .Q 1 [0, 3, 0] [(0, (5 : ℚ))])] }
theorem a23rw0_017_ok : a23rw0_017.ok = true := by decide +kernel

/-- `remaining/029_word_017_word.json` -/
def a23rw0_018 : WCert :=
  { d := (23/60 : ℚ), alo := (43/400 : ℚ), ahi := (11/100 : ℚ), tlo := (271/2400 : ℚ), thi := (29/240 : ℚ), n := 3, m := 3, guard := 0, bound := (33/200 : ℚ),
    rows := [
      ((3/2 : ℚ), .dom 1),
      ((1 : ℚ), .Q 0 [1, 0, 2] [(0, (5 : ℚ))]),
      ((1/2 : ℚ), .Q 1 [0, 3, 0] [(0, (5 : ℚ))])] }
theorem a23rw0_018_ok : a23rw0_018.ok = true := by decide +kernel

/-- `remaining/031_word_019_word.json` -/
def a23rw0_019 : WCert :=
  { d := (23/60 : ℚ), alo := (43/400 : ℚ), ahi := (11/100 : ℚ), tlo := (29/240 : ℚ), thi := (21/160 : ℚ), n := 3, m := 3, guard := 0, bound := (33/200 : ℚ),
    rows := [
      ((3/2 : ℚ), .dom 1),
      ((1 : ℚ), .Q 0 [0, 2, 1] [(0, (5 : ℚ))]),
      ((1/2 : ℚ), .Q 2 [2, 0, 1] [(0, (5 : ℚ))])] }
theorem a23rw0_019_ok : a23rw0_019.ok = true := by decide +kernel

/-- `remaining/046_word_032_word.json` -/
def a23rw0_020 : WCert :=
  { d := (23/60 : ℚ), alo := (11/100 : ℚ), ahi := (177/1600 : ℚ), tlo := (11/100 : ℚ), thi := (17/150 : ℚ), n := 3, m := 3, guard := 0, bound := (531/3200 : ℚ),
    rows := [
      ((1 : ℚ), .Q 0 [0, 2, 1] [(0, (5 : ℚ))]),
      ((1/2 : ℚ), .Q 2 [2, 0, 1] [(0, (5 : ℚ))]),
      ((3/2 : ℚ), .dom 1)] }
theorem a23rw0_020_ok : a23rw0_020.ok = true := by decide +kernel

/-- `remaining/063_word_low_a_word.json` -/
def a23rw0_021 : WCert :=
  { d := (23/60 : ℚ), alo := (177/1600 : ℚ), ahi := (1/9 : ℚ), tlo := (177/1600 : ℚ), thi := (43/384 : ℚ), n := 3, m := 3, guard := 0, bound := (1/6 : ℚ),
    rows := [
      ((1 : ℚ), .Q 0 [0, 2, 1] [(0, (5 : ℚ))]),
      ((1/2 : ℚ), .Q 2 [2, 0, 1] [(0, (5 : ℚ))]),
      ((3/2 : ℚ), .dom 1)] }
theorem a23rw0_021_ok : a23rw0_021.ok = true := by decide +kernel

def a23rw0_all : List WCert := [a23rw0_000, a23rw0_001, a23rw0_002, a23rw0_003, a23rw0_004, a23rw0_005, a23rw0_006, a23rw0_007, a23rw0_008, a23rw0_009, a23rw0_010, a23rw0_011, a23rw0_012, a23rw0_013, a23rw0_014, a23rw0_015, a23rw0_016, a23rw0_017, a23rw0_018, a23rw0_019, a23rw0_020, a23rw0_021]
theorem a23rw0_all_ok : ∀ c ∈ a23rw0_all, c.ok = true := by
  intro c hc
  simp only [a23rw0_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a23rw0_000_ok
  · exact a23rw0_001_ok
  · exact a23rw0_002_ok
  · exact a23rw0_003_ok
  · exact a23rw0_004_ok
  · exact a23rw0_005_ok
  · exact a23rw0_006_ok
  · exact a23rw0_007_ok
  · exact a23rw0_008_ok
  · exact a23rw0_009_ok
  · exact a23rw0_010_ok
  · exact a23rw0_011_ok
  · exact a23rw0_012_ok
  · exact a23rw0_013_ok
  · exact a23rw0_014_ok
  · exact a23rw0_015_ok
  · exact a23rw0_016_ok
  · exact a23rw0_017_ok
  · exact a23rw0_018_ok
  · exact a23rw0_019_ok
  · exact a23rw0_020_ok
  · exact a23rw0_021_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A23RLn4s0`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `remaining/058_last_left.json` -/
def a23rln4s_0_000 : PCert :=
  { d := (23/60 : ℚ),
    dom := [⟨(-17/200 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(7/80 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-17/200 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/120 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(-23/300 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/240 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-23/60 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (0 : ℚ), (-1 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-11 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/15 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-10 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(2/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-9 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-8 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (3 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(5/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (5 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (4 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-6 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (6 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (5 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-5 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (7 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(8/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/60 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(7/11 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(2/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (8 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/60 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(5/7 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(11/15 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (9 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/60 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(4/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (5 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(11/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (10 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/60 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(12/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(14/15 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (11 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/60 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (11 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (8 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)⟩],
    ord := [[(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(1, (7 : ℚ))], [(0, (11 : ℚ))], [], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(1, (7 : ℚ))], [(0, (10 : ℚ))], [(0, (2 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(1, (7 : ℚ))], [(0, (9 : ℚ))], [(0, (3 : ℚ))], [(10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (7 : ℚ))], [(0, (8 : ℚ))], [(0, (4 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [], [(1, (7 : ℚ))], [(0, (12 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(1, (7 : ℚ))], [(0, (6 : ℚ))], [(0, (6 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(1, (7 : ℚ))], [(0, (12 : ℚ))], [(1, (7 : ℚ))], [], [], [(0, (3 : ℚ))], [(1, (7 : ℚ))], [(0, (4 : ℚ))], [(0, (8 : ℚ))], [(1, (7 : ℚ))], [(1, (1 : ℚ))], [(0, (4 : ℚ))], [(1, (4 : ℚ))], [(1, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (9 : ℚ))], [(1, (7 : ℚ))], [(1, (2 : ℚ))], [(0, (5 : ℚ))], [(1, (7 : ℚ))], [(0, (2 : ℚ))], [(0, (10 : ℚ))], [(1, (7 : ℚ))], [(10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [], [(0, (11 : ℚ))], [(1, (7 : ℚ))], [(10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (12 : ℚ))], [(10, (1 : ℚ))], [(1, (7 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))]],
    iA := 7, iT := 8, iD := 28, last := true, n := 4, iY := 9, iSL := 10, density := 1, bound := (212/1285 : ℚ),
    rows := [
      ((48/257 : ℚ), .box true 39),
      ((24/257 : ℚ), .box true 42),
      ((24/257 : ℚ), .box true 43),
      ((48/257 : ℚ), .box true 73),
      ((48/257 : ℚ), .box true 74),
      ((48/257 : ℚ), .box true 76),
      ((48/257 : ℚ), .box true 78),
      ((48/257 : ℚ), .box true 79),
      ((96/257 : ℚ), .circle ⟨0, false, 2, 0, some (false, [(0, (5 : ℚ)), (10, (1 : ℚ))])⟩ ⟨0, false, 13, 7, none⟩ ⟨0, false, 15, 9, none⟩ [] [(0, (6 : ℚ)), (8, (1 : ℚ)), (10, (1 : ℚ))] []),
      ((48/257 : ℚ), .circle ⟨0, false, 9, 2, none⟩ ⟨0, false, 31, 25, none⟩ ⟨0, false, 39, 33, none⟩ [] [(0, (2 : ℚ)), (8, (1 : ℚ)), (10, (1 : ℚ))] []),
      ((8/257 : ℚ), .circle ⟨0, false, 9, 2, none⟩ ⟨0, false, 42, 37, none⟩ ⟨0, false, 52, 46, none⟩ [(10, (1 : ℚ))] [(8, (1 : ℚ))] []),
      ((44/1285 : ℚ), .circle ⟨0, false, 10, 3, none⟩ ⟨0, false, 25, 19, none⟩ ⟨0, false, 34, 28, none⟩ [] [(0, (3 : ℚ)), (8, (1 : ℚ))] []),
      ((118/1285 : ℚ), .circle ⟨0, false, 10, 3, none⟩ ⟨0, false, 31, 25, none⟩ ⟨0, false, 40, 34, none⟩ [] [(0, (2 : ℚ)), (8, (1 : ℚ))] []),
      ((17/1285 : ℚ), .circle ⟨0, false, 17, 11, none⟩ ⟨0, false, 37, 31, none⟩ ⟨0, false, 54, 47, none⟩ [] [(0, (7 : ℚ)), (8, (1 : ℚ))] []),
      ((78/1285 : ℚ), .circle ⟨0, false, 19, 13, none⟩ ⟨0, false, 42, 37, none⟩ ⟨0, false, 62, 56, none⟩ [] [(1, (6 : ℚ)), (8, (1 : ℚ))] []),
      ((63/1285 : ℚ), .circle ⟨0, false, 25, 19, none⟩ ⟨0, false, 31, 25, none⟩ ⟨0, false, 56, 49, none⟩ [] [(1, (5 : ℚ)), (8, (1 : ℚ))] []),
      ((53/2570 : ℚ), .circle ⟨0, true, 10, 3, none⟩ ⟨0, false, 25, 19, none⟩ ⟨0, true, 34, 28, none⟩ [] [] [(8, (1 : ℚ))]),
      ((179/2570 : ℚ), .circle ⟨0, true, 11, 4, none⟩ ⟨0, false, 25, 19, none⟩ ⟨0, true, 35, 30, none⟩ [] [(0, (7 : ℚ))] [(1, (7 : ℚ)), (8, (1 : ℚ))]),
      ((343/2570 : ℚ), .circle ⟨0, true, 16, 10, none⟩ ⟨0, false, 19, 13, none⟩ ⟨0, true, 34, 28, none⟩ [] [] [(0, (1 : ℚ)), (8, (1 : ℚ))]),
      ((84/1285 : ℚ), .circle ⟨0, true, 17, 11, none⟩ ⟨0, false, 37, 31, none⟩ ⟨0, true, 54, 47, none⟩ [] [(0, (4 : ℚ))] [(1, (6 : ℚ)), (8, (1 : ℚ))]),
      ((57/2570 : ℚ), .circle ⟨0, true, 19, 13, none⟩ ⟨0, false, 17, 11, none⟩ ⟨0, true, 35, 30, none⟩ [] [(0, (7 : ℚ))] [(0, (6 : ℚ)), (8, (1 : ℚ))]),
      ((124/1285 : ℚ), .circle ⟨0, true, 22, 16, none⟩ ⟨0, false, 19, 13, none⟩ ⟨0, true, 40, 34, none⟩ [] [(1, (1 : ℚ))] [(0, (2 : ℚ)), (8, (1 : ℚ))]),
      ((17/1285 : ℚ), .circle ⟨0, true, 23, 17, none⟩ ⟨0, false, 37, 31, none⟩ ⟨0, true, 60, 54, none⟩ [] [(0, (3 : ℚ))] [(1, (5 : ℚ)), (8, (1 : ℚ))]),
      ((118/1285 : ℚ), .circle ⟨0, true, 25, 19, none⟩ ⟨0, false, 23, 17, none⟩ ⟨0, true, 47, 41, none⟩ [] [(0, (5 : ℚ))] [(0, (7 : ℚ)), (8, (1 : ℚ))]),
      ((19/1285 : ℚ), .circle ⟨0, true, 30, 23, none⟩ ⟨0, false, 25, 19, none⟩ ⟨0, true, 54, 47, none⟩ [] [(0, (4 : ℚ))] [(1, (4 : ℚ)), (8, (1 : ℚ))]),
      ((61/1285 : ℚ), .circle ⟨0, true, 30, 23, none⟩ ⟨0, false, 31, 25, none⟩ ⟨0, true, 60, 54, none⟩ [] [(0, (3 : ℚ))] [(1, (4 : ℚ)), (8, (1 : ℚ))]),
      ((118/1285 : ℚ), .circle ⟨0, true, 31, 25, none⟩ ⟨0, false, 11, 4, none⟩ ⟨0, true, 41, 35, none⟩ [] [(0, (6 : ℚ))] [(0, (8 : ℚ)), (8, (1 : ℚ))]),
      ((2/1285 : ℚ), .circle ⟨0, true, 37, 31, none⟩ ⟨0, false, 9, 2, none⟩ ⟨0, true, 46, 40, none⟩ [(10, (1 : ℚ))] [(1, (2 : ℚ))] [(0, (9 : ℚ)), (8, (1 : ℚ))]),
      ((2/1285 : ℚ), .circle ⟨0, true, 42, 37, none⟩ ⟨0, false, 9, 2, none⟩ ⟨0, true, 52, 46, none⟩ [(10, (1 : ℚ))] [(1, (3 : ℚ))] [(0, (10 : ℚ)), (8, (1 : ℚ))]),
      ((42/1285 : ℚ), .circle ⟨0, true, 52, 46, none⟩ ⟨0, false, 9, 2, none⟩ ⟨0, true, 63, 57, none⟩ [(0, (2 : ℚ)), (10, (1 : ℚ))] [(1, (2 : ℚ))] [(0, (7 : ℚ)), (8, (1 : ℚ))]),
      ((48/257 : ℚ), .circle ⟨2, false, 15, 7, none⟩ ⟨2, false, 15, 7, none⟩ ⟨2, false, 33, 25, none⟩ [(0, (5 : ℚ)), (10, (1 : ℚ))] [(1, (1 : ℚ)), (8, (1 : ℚ))] []),
      ((48/257 : ℚ), .circle ⟨2, true, 39, 31, none⟩ ⟨2, false, 39, 31, none⟩ ⟨2, true, 80, 73, none⟩ [(1, (7 : ℚ)), (10, (1 : ℚ))] [] [(0, (5 : ℚ)), (9, (1 : ℚ))]),
      ((10/257 : ℚ), .word 0 (some ⟨0, true, 28, 22, none⟩) [(0, ⟨0, false, 28, 22, none⟩), (0, ⟨0, false, 22, 16, none⟩), (2, ⟨0, false, 16, 10, none⟩), (2, ⟨0, false, 10, 3, none⟩)] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (3 : ℚ)), (8, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (11 : ℚ))]),
      ((196/257 : ℚ), .word 0 (some ⟨0, true, 28, 22, none⟩) [(1, ⟨0, false, 28, 22, none⟩), (1, ⟨0, false, 22, 16, none⟩), (0, ⟨0, false, 16, 10, none⟩), (0, ⟨0, false, 10, 3, none⟩)] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (3 : ℚ)), (8, (1 : ℚ))] [(0, (1 : ℚ))] [] [(0, (2 : ℚ))]),
      ((94/257 : ℚ), .word 0 (some ⟨0, true, 22, 16, none⟩) [(0, ⟨0, false, 28, 22, none⟩), (0, ⟨0, false, 22, 16, none⟩), (3, ⟨0, false, 16, 10, none⟩), (1, ⟨0, false, 10, 3, none⟩)] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (8, (1 : ℚ))] [(0, (2 : ℚ))] [] [(0, (11 : ℚ))]),
      ((159/1285 : ℚ), .word 0 (some ⟨0, true, 22, 16, none⟩) [(0, ⟨0, false, 28, 22, none⟩), (1, ⟨0, false, 22, 16, none⟩), (1, ⟨0, false, 16, 10, none⟩), (2, ⟨0, false, 10, 3, none⟩)] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (8, (1 : ℚ))] [(0, (2 : ℚ))] [] [(0, (11 : ℚ))]),
      ((42/1285 : ℚ), .orefl 0 1 false true false true 10 12 61 63 [] []),
      ((78/1285 : ℚ), .orefl 0 1 false true false true 11 17 56 62 [] []),
      ((42/1285 : ℚ), .orefl 0 1 false true false true 12 16 57 61 [] []),
      ((21/1285 : ℚ), .orefl 0 1 false true true false 13 23 49 60 [] []),
      ((57/1285 : ℚ), .orefl 0 1 false true true false 13 28 44 60 [] []),
      ((63/1285 : ℚ), .orefl 0 1 false true false true 17 28 44 56 [] []),
      ((42/1285 : ℚ), .orefl 0 1 false true true false 19 23 49 54 [] []),
      ((2244/1285 : ℚ), .amin),
      ((1169/1285 : ℚ), .alast true),
      ((1169/1285 : ℚ), .birth 7 []),
      ((48/257 : ℚ), .stail 75 [(4, (1 : ℚ)), (9, (1 : ℚ))]),
      ((48/257 : ℚ), .stail 77 [(0, (8 : ℚ))]),
      ((-78/1285 : ℚ), .sym 11 12 61 62 []),
      ((-78/1285 : ℚ), .sym 12 13 60 61 [(1, (2 : ℚ))])] }
theorem a23rln4s_0_000_ok : a23rln4s_0_000.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)

/-- `remaining/059_last_right.json` -/
def a23rln4s_0_001 : PCert :=
  { d := (23/60 : ℚ),
    dom := [⟨(-7/80 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(9/100 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-7/80 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/120 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(-23/300 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/240 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-23/60 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (0 : ℚ), (-1 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-4 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-4 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-2 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (3 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(3/7 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (5 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (4 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (6 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (5 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(3/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (7 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (6 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (2 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(9/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (8 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (7 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (3 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(10/13 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(7/9 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (9 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (8 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (5 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/60 : ℚ), (4 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(37/60 : ℚ), (4 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(37/60 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(1 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(37/60 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (12 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)⟩],
    ord := [[(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(0, (9 : ℚ)), (10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(0, (9 : ℚ)), (10, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(0, (6 : ℚ)), (10, (1 : ℚ))], [(0, (3 : ℚ))], [(10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(0, (5 : ℚ)), (10, (1 : ℚ))], [(0, (4 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (4 : ℚ)), (10, (1 : ℚ))], [(0, (5 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(0, (9 : ℚ)), (10, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(0, (2 : ℚ)), (10, (1 : ℚ))], [(0, (7 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (10, (1 : ℚ))], [(0, (8 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [], [(0, (9 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(0, (2 : ℚ)), (10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (9 : ℚ)), (10, (1 : ℚ))], [(10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (16 : ℚ)), (10, (1 : ℚ))], [(1, (11 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))]],
    iA := 6, iT := 7, iD := 29, last := true, n := 4, iY := 8, iSL := 9, density := 1, bound := (4209/25370 : ℚ),
    rows := [
      ((440/2537 : ℚ), .dens),
      ((614/2537 : ℚ), .box true 28),
      ((737/15222 : ℚ), .box false 41),
      ((1387/15222 : ℚ), .box true 41),
      ((130/2537 : ℚ), .box true 61),
      ((130/2537 : ℚ), .box true 62),
      ((130/2537 : ℚ), .box true 63),
      ((260/2537 : ℚ), .box false 69),
      ((260/2537 : ℚ), .box false 70),
      ((260/2537 : ℚ), .box false 71),
      ((260/2537 : ℚ), .box false 72),
      ((1366/2537 : ℚ), .box true 78),
      ((1366/2537 : ℚ), .shift 0 true true 76 78 80 82),
      ((419/5074 : ℚ), .circle ⟨0, false, 15, 9, none⟩ ⟨0, false, 19, 12, none⟩ ⟨0, false, 36, 29, none⟩ [] [(0, (3 : ℚ)), (8, (1 : ℚ))] []),
      ((260/7611 : ℚ), .circle ⟨0, false, 17, 11, none⟩ ⟨0, false, 53, 46, none⟩ ⟨0, false, 73, 67, none⟩ [(0, (2 : ℚ)), (10, (1 : ℚ))] [(8, (1 : ℚ))] []),
      ((419/5074 : ℚ), .circle ⟨0, false, 19, 12, none⟩ ⟨0, false, 22, 15, none⟩ ⟨0, false, 42, 36, none⟩ [] [(0, (2 : ℚ)), (8, (1 : ℚ))] []),
      ((260/7611 : ℚ), .circle ⟨0, false, 19, 12, none⟩ ⟨0, false, 31, 24, none⟩ ⟨0, false, 51, 44, none⟩ [] [(0, (5 : ℚ)), (8, (1 : ℚ)), (10, (1 : ℚ))] []),
      ((260/7611 : ℚ), .circle ⟨0, false, 24, 17, none⟩ ⟨0, false, 46, 39, none⟩ ⟨0, false, 73, 67, none⟩ [(0, (2 : ℚ)), (10, (1 : ℚ))] [(8, (1 : ℚ))] []),
      ((260/7611 : ℚ), .circle ⟨0, false, 26, 19, none⟩ ⟨0, false, 31, 24, none⟩ ⟨0, false, 58, 51, none⟩ [] [(0, (4 : ℚ)), (8, (1 : ℚ)), (10, (1 : ℚ))] []),
      ((1098/2537 : ℚ), .circle ⟨0, true, 12, 6, none⟩ ⟨0, false, 2, 0, some (false, [(0, (5 : ℚ)), (10, (1 : ℚ))])⟩ ⟨0, true, 14, 8, none⟩ [] [(0, (3 : ℚ)), (10, (1 : ℚ))] [(0, (5 : ℚ)), (8, (1 : ℚ))]),
      ((260/7611 : ℚ), .circle ⟨0, true, 15, 9, none⟩ ⟨0, false, 33, 26, none⟩ ⟨0, true, 49, 42, none⟩ [] [(1, (2 : ℚ))] [(0, (1 : ℚ)), (8, (1 : ℚ))]),
      ((260/7611 : ℚ), .circle ⟨0, true, 15, 9, none⟩ ⟨0, false, 39, 33, none⟩ ⟨0, true, 56, 49, none⟩ [] [(1, (3 : ℚ))] [(0, (1 : ℚ)), (8, (1 : ℚ))]),
      ((737/15222 : ℚ), .circle ⟨0, true, 15, 9, none⟩ ⟨0, false, 41, 35, none⟩ ⟨0, true, 58, 51, none⟩ [] [(0, (1 : ℚ)), (10, (1 : ℚ))] [(0, (1 : ℚ)), (8, (1 : ℚ))]),
      ((549/5074 : ℚ), .circle ⟨0, true, 19, 12, none⟩ ⟨0, false, 15, 9, none⟩ ⟨0, true, 36, 29, none⟩ [] [] [(0, (6 : ℚ)), (8, (1 : ℚ))]),
      ((231/5074 : ℚ), .circle ⟨0, true, 19, 12, none⟩ ⟨0, false, 22, 15, none⟩ ⟨0, true, 42, 36, none⟩ [] [(1, (1 : ℚ))] [(0, (6 : ℚ)), (8, (1 : ℚ))]),
      ((142/7611 : ℚ), .circle ⟨0, true, 19, 12, none⟩ ⟨0, false, 31, 24, none⟩ ⟨0, true, 51, 44, none⟩ [] [(0, (2 : ℚ)), (10, (1 : ℚ))] [(0, (6 : ℚ)), (8, (1 : ℚ))]),
      ((260/7611 : ℚ), .circle ⟨0, true, 19, 12, none⟩ ⟨0, false, 61, 53, none⟩ ⟨0, true, 80, 76, none⟩ [(1, (11 : ℚ))] [] [(0, (6 : ℚ)), (8, (1 : ℚ))]),
      ((25/2537 : ℚ), .circle ⟨0, true, 22, 15, none⟩ ⟨0, false, 19, 12, none⟩ ⟨0, true, 42, 36, none⟩ [] [(1, (1 : ℚ))] [(0, (2 : ℚ)), (8, (1 : ℚ))]),
      ((650/7611 : ℚ), .circle ⟨0, true, 26, 19, none⟩ ⟨0, false, 31, 24, none⟩ ⟨0, true, 58, 51, none⟩ [] [(0, (1 : ℚ)), (10, (1 : ℚ))] [(0, (7 : ℚ)), (8, (1 : ℚ))]),
      ((130/7611 : ℚ), .circle ⟨0, true, 33, 26, none⟩ ⟨0, false, 22, 15, none⟩ ⟨0, true, 56, 49, none⟩ [] [(1, (3 : ℚ))] [(0, (8 : ℚ)), (8, (1 : ℚ))]),
      ((542/7611 : ℚ), .circle ⟨0, true, 35, 28, none⟩ ⟨0, false, 22, 15, none⟩ ⟨0, true, 58, 51, none⟩ [] [(0, (1 : ℚ)), (10, (1 : ℚ))] [(0, (4 : ℚ)), (9, (1 : ℚ))]),
      ((130/7611 : ℚ), .circle ⟨0, true, 39, 33, none⟩ ⟨0, false, 22, 15, none⟩ ⟨0, true, 64, 56, none⟩ [] [(1, (4 : ℚ))] [(0, (9 : ℚ)), (8, (1 : ℚ))]),
      ((1387/15222 : ℚ), .circle ⟨0, true, 41, 35, none⟩ ⟨0, false, 15, 9, none⟩ ⟨0, true, 58, 51, none⟩ [] [(0, (1 : ℚ)), (10, (1 : ℚ))] [(0, (5 : ℚ)), (9, (1 : ℚ))]),
      ((130/7611 : ℚ), .circle ⟨0, true, 46, 39, none⟩ ⟨0, false, 15, 9, none⟩ ⟨0, true, 64, 56, none⟩ [] [(1, (4 : ℚ))] [(0, (10 : ℚ)), (8, (1 : ℚ))]),
      ((272/7611 : ℚ), .circle ⟨0, true, 49, 42, none⟩ ⟨0, false, 31, 24, none⟩ ⟨0, true, 80, 76, none⟩ [(0, (2 : ℚ)), (10, (1 : ℚ))] [] [(0, (6 : ℚ)), (8, (1 : ℚ))]),
      ((130/7611 : ℚ), .circle ⟨0, true, 53, 46, none⟩ ⟨0, false, 9, 3, none⟩ ⟨0, true, 64, 56, none⟩ [] [(1, (4 : ℚ))] [(0, (11 : ℚ)), (8, (1 : ℚ))]),
      ((704/2537 : ℚ), .circle ⟨0, true, 58, 51, none⟩ ⟨0, false, 22, 15, none⟩ ⟨0, true, 80, 76, none⟩ [(0, (2 : ℚ)), (10, (1 : ℚ))] [] [(0, (3 : ℚ)), (9, (1 : ℚ))]),
      ((130/7611 : ℚ), .circle ⟨0, true, 61, 53, none⟩ ⟨0, false, 19, 12, none⟩ ⟨0, true, 80, 76, none⟩ [(1, (11 : ℚ))] [] [(0, (12 : ℚ)), (8, (1 : ℚ))]),
      ((46/2537 : ℚ), .circle ⟨2, false, 1, 0, some (false, [(0, (1 : ℚ)), (9, (1 : ℚ))])⟩ ⟨2, false, 28, 19, none⟩ ⟨2, false, 31, 22, none⟩ [(8, (1 : ℚ))] [(0, (4 : ℚ)), (8, (1 : ℚ))] []),
      ((482/2537 : ℚ), .circle ⟨2, false, 14, 6, none⟩ ⟨2, false, 14, 6, none⟩ ⟨2, false, 31, 22, none⟩ [(10, (1 : ℚ))] [(0, (4 : ℚ)), (8, (1 : ℚ))] []),
      ((260/7611 : ℚ), .circle ⟨2, false, 35, 26, none⟩ ⟨2, false, 35, 26, none⟩ ⟨2, false, 73, 65, none⟩ [(0, (2 : ℚ)), (10, (2 : ℚ))] [(1, (4 : ℚ)), (9, (1 : ℚ))] []),
      ((134/2537 : ℚ), .circle ⟨2, true, 14, 6, none⟩ ⟨2, false, 28, 19, none⟩ ⟨2, true, 44, 36, none⟩ [(10, (1 : ℚ))] [(1, (1 : ℚ))] [(0, (1 : ℚ)), (9, (1 : ℚ))]),
      ((922/7611 : ℚ), .circle ⟨2, true, 28, 19, none⟩ ⟨2, false, 28, 19, none⟩ ⟨2, true, 58, 49, none⟩ [(10, (1 : ℚ))] [(1, (3 : ℚ))] [(0, (3 : ℚ)), (9, (1 : ℚ))]),
      ((1324/7611 : ℚ), .circle ⟨2, true, 58, 49, none⟩ ⟨2, false, 24, 15, none⟩ ⟨2, true, 82, 76, none⟩ [(0, (2 : ℚ)), (10, (1 : ℚ))] [] [(0, (3 : ℚ)), (9, (1 : ℚ))]),
      ((1988/2537 : ℚ), .word 0 (some ⟨0, true, 22, 15, none⟩) [(2, ⟨0, false, 29, 22, none⟩), (0, ⟨0, false, 22, 15, none⟩), (0, ⟨0, false, 15, 9, none⟩), (0, ⟨0, false, 9, 3, none⟩)] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (2 : ℚ)), (8, (1 : ℚ))] [(0, (2 : ℚ))] [] [(0, (2 : ℚ))]),
      ((1918/7611 : ℚ), .word 0 (some ⟨0, true, 15, 9, none⟩) [(0, ⟨0, false, 29, 22, none⟩), (0, ⟨0, false, 22, 15, none⟩), (3, ⟨0, false, 15, 9, none⟩), (2, ⟨0, false, 9, 3, none⟩)] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(0, (1 : ℚ)), (8, (1 : ℚ))] [(0, (3 : ℚ))] [] [(0, (15 : ℚ))]),
      ((416/7611 : ℚ), .word 0 (some ⟨0, true, 9, 3, none⟩) [(0, ⟨0, false, 29, 22, none⟩), (1, ⟨0, false, 22, 15, none⟩), (2, ⟨0, false, 15, 9, none⟩), (2, ⟨0, false, 9, 3, none⟩)] ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(8, (1 : ℚ))] [(0, (4 : ℚ))] [] [(0, (15 : ℚ))]),
      ((260/2537 : ℚ), .orefl 0 1 false true false true 7 9 67 69 [] []),
      ((260/7611 : ℚ), .orefl 0 1 false true true false 9 11 65 67 [] []),
      ((4194/2537 : ℚ), .amin),
      ((6013/7611 : ℚ), .alast true),
      ((3499/7611 : ℚ), .birth 6 []),
      ((1366/2537 : ℚ), .stail 79 [(0, (12 : ℚ))]),
      ((5422/7611 : ℚ), .stail 80 [(0, (1 : ℚ))]),
      ((5422/7611 : ℚ), .stail 81 [(2, (1 : ℚ))]),
      ((-260/2537 : ℚ), .sym 7 8 68 69 [(0, (3 : ℚ)), (10, (1 : ℚ))]),
      ((-260/2537 : ℚ), .sym 8 9 67 68 [(0, (3 : ℚ))]),
      ((-8285/15222 : ℚ), .sym 9 10 66 67 [(0, (7 : ℚ)), (8, (1 : ℚ))])] }
theorem a23rln4s_0_001_ok : a23rln4s_0_001.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)

def a23rln4s_0_all : List PCert := [a23rln4s_0_000, a23rln4s_0_001]
theorem a23rln4s_0_all_ok : ∀ c ∈ a23rln4s_0_all, c.ok = true := by
  intro c hc
  simp only [a23rln4s_0_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact a23rln4s_0_000_ok
  · exact a23rln4s_0_001_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A23RLn3criticals0`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `remaining/060_last_sparse.json` -/
def a23rln3criticals_0_000 : PCert :=
  { d := (23/60 : ℚ),
    dom := [⟨(-93/800 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(47/400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-93/800 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(71/600 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(-23/240 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/180 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-23/60 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-2 : ℚ), (0 : ℚ), (-1 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-8 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (-7 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-6 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-7 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-8 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(23/60 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-3 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (-8 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-7 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (-6 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-5 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-6 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-7 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-7 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(1 : ℚ), (-8 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-2 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (-7 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-6 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (-5 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-4 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-5 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-6 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-6 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(1 : ℚ), (-7 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (4 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (-6 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-5 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-3 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-4 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-5 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-5 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(1 : ℚ), (-6 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (5 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (-1 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (-5 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-2 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-4 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(1 : ℚ), (-5 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (6 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (5 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-3 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(1 : ℚ), (-4 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (7 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (6 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (1 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-2 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(1 : ℚ), (-3 : ℚ), (0 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (8 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (7 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (1 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (7 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (4 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (8 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (8 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (5 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)⟩, ⟨(0 : ℚ), (9 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (9 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (6 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/60 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)⟩],
    ord := [[(4, (1 : ℚ))], [(0, (1 : ℚ)), (3, (4 : ℚ))], [(4, (2 : ℚ))], [(4, (1 : ℚ))], [(0, (3 : ℚ)), (3, (8 : ℚ))], [(4, (1 : ℚ))], [(4, (5 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (12 : ℚ)), (10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (4 : ℚ)), (3, (9 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (4 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (13 : ℚ)), (3, (1 : ℚ)), (10, (1 : ℚ))], [(4, (1 : ℚ))], [(10, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (3 : ℚ)), (3, (8 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (3 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (13 : ℚ)), (3, (1 : ℚ)), (10, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (2 : ℚ))], [(4, (1 : ℚ))], [(0, (2 : ℚ)), (3, (5 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (2 : ℚ)), (3, (7 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (2 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (13 : ℚ)), (3, (1 : ℚ)), (10, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (2 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (3 : ℚ)), (3, (6 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (2 : ℚ)), (3, (7 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (13 : ℚ)), (3, (1 : ℚ)), (10, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (3 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (4 : ℚ)), (3, (7 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (3, (6 : ℚ))], [(4, (1 : ℚ))], [(4, (2 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (13 : ℚ)), (3, (1 : ℚ)), (10, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (4 : ℚ))], [(4, (1 : ℚ))], [(0, (3 : ℚ)), (3, (6 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (3, (6 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (13 : ℚ)), (3, (1 : ℚ)), (10, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(4, (5 : ℚ))], [(4, (1 : ℚ))], [(0, (4 : ℚ)), (3, (7 : ℚ))], [(4, (1 : ℚ))], [(4, (3 : ℚ))], [(3, (5 : ℚ))], [(4, (1 : ℚ))], [(0, (9 : ℚ))], [(4, (1 : ℚ))], [(4, (7 : ℚ))], [(0, (5 : ℚ)), (3, (8 : ℚ))], [(4, (5 : ℚ))], [(0, (1 : ℚ)), (3, (6 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(0, (11 : ℚ)), (2, (1 : ℚ)), (10, (1 : ℚ))], [(4, (9 : ℚ))], [(0, (6 : ℚ)), (3, (9 : ℚ))], [(4, (6 : ℚ))], [(0, (2 : ℚ)), (3, (7 : ℚ))], [(4, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))]],
    iA := 12, iT := 13, iD := 45, last := true, n := 3, iY := 14, iSL := 15, density := 1, bound := (3433701/20844200 : ℚ),
    rows := [
      ((4294/8017 : ℚ), .dens),
      ((56274/104221 : ℚ), .box true 26),
      ((100858/521105 : ℚ), .box true 74),
      ((1241/521105 : ℚ), .box false 90),
      ((21097/521105 : ℚ), .box true 90),
      ((3723/104221 : ℚ), .box true 107),
      ((3723/104221 : ℚ), .box true 116),
      ((3723/40085 : ℚ), .box false 119),
      ((13651/80170 : ℚ), .box true 120),
      ((13651/80170 : ℚ), .box true 121),
      ((13651/80170 : ℚ), .box true 122),
      ((13651/80170 : ℚ), .box true 123),
      ((90593/1042210 : ℚ), .box true 124),
      ((90593/1042210 : ℚ), .box true 125),
      ((1241/16034 : ℚ), .box true 126),
      ((1241/16034 : ℚ), .box true 127),
      ((1241/521105 : ℚ), .shift 0 true true 15 16 29 30),
      ((1241/521105 : ℚ), .shift 0 true true 20 21 34 35),
      ((100858/521105 : ℚ), .shift 0 false false 30 32 46 47),
      ((3723/104221 : ℚ), .shift 0 false false 114 117 122 124),
      ((28114/104221 : ℚ), .shift 1 true true 15 17 30 31),
      ((3723/104221 : ℚ), .shift 1 false false 17 18 31 32),
      ((17374/521105 : ℚ), .shift 1 true true 90 92 106 107),
      ((3723/104221 : ℚ), .refl false 18 19 92 93 [(0, (1 : ℚ)), (2, (5 : ℚ))]),
      ((8687/208442 : ℚ), .refl true 51 52 74 75 [(0, (5 : ℚ))]),
      ((8687/208442 : ℚ), .refl true 52 56 70 74 [(1, (4 : ℚ))]),
      ((3723/208442 : ℚ), .refl true 60 65 60 65 [(0, (4 : ℚ)), (4, (5 : ℚ))]),
      ((3723/104221 : ℚ), .refl true 65 66 59 60 [(2, (4 : ℚ))]),
      ((40953/521105 : ℚ), .refl true 75 76 49 51 [(1, (1 : ℚ)), (3, (4 : ℚ))]),
      ((40953/521105 : ℚ), .refl true 76 77 48 49 [(3, (5 : ℚ))]),
      ((40953/521105 : ℚ), .refl true 77 78 47 48 [(0, (1 : ℚ)), (3, (6 : ℚ))]),
      ((141811/521105 : ℚ), .refl true 78 83 43 47 [(0, (3 : ℚ)), (4, (4 : ℚ))]),
      ((122596/521105 : ℚ), .circle ⟨0, false, 26, 0, some (true, [])⟩ ⟨0, false, 29, 15, none⟩ ⟨0, false, 62, 45, none⟩ [] [(3, (1 : ℚ))] []),
      ((23579/521105 : ℚ), .circle ⟨0, false, 26, 0, some (true, [])⟩ ⟨0, false, 45, 29, none⟩ ⟨0, false, 80, 62, none⟩ [] [(1, (1 : ℚ)), (3, (1 : ℚ))] []),
      ((1670/104221 : ℚ), .circle ⟨0, false, 26, 0, some (true, [])⟩ ⟨0, false, 62, 45, none⟩ ⟨0, false, 94, 80, none⟩ [] [(1, (2 : ℚ)), (3, (1 : ℚ))] []),
      ((23579/521105 : ℚ), .circle ⟨0, false, 29, 15, none⟩ ⟨0, false, 74, 56, none⟩ ⟨0, false, 109, 94, none⟩ [] [(1, (3 : ℚ)), (3, (1 : ℚ))] []),
      ((15229/521105 : ℚ), .circle ⟨0, false, 40, 26, none⟩ ⟨0, false, 45, 29, none⟩ ⟨0, false, 94, 80, none⟩ [] [(1, (2 : ℚ)), (3, (1 : ℚ))] []),
      ((6798/40085 : ℚ), .circle ⟨0, true, 26, 0, some (true, [])⟩ ⟨0, false, 29, 15, none⟩ ⟨0, true, 62, 45, none⟩ [] [] [(0, (2 : ℚ)), (3, (1 : ℚ))]),
      ((34822/521105 : ℚ), .circle ⟨0, true, 29, 15, none⟩ ⟨0, false, 74, 56, none⟩ ⟨0, true, 109, 94, none⟩ [] [(1, (3 : ℚ))] [(1, (1 : ℚ)), (3, (1 : ℚ))]),
      ((66036/521105 : ℚ), .circle ⟨0, true, 40, 26, none⟩ ⟨0, false, 45, 29, none⟩ ⟨0, true, 94, 80, none⟩ [] [(1, (2 : ℚ))] [(0, (3 : ℚ)), (3, (1 : ℚ))]),
      ((179041/521105 : ℚ), .circle ⟨0, true, 45, 29, none⟩ ⟨0, false, 26, 0, some (true, [])⟩ ⟨0, true, 80, 62, none⟩ [] [(1, (1 : ℚ))] [(3, (1 : ℚ))]),
      ((11861/104221 : ℚ), .circle ⟨0, true, 45, 29, none⟩ ⟨0, false, 40, 26, none⟩ ⟨0, true, 94, 80, none⟩ [] [(1, (2 : ℚ))] [(3, (1 : ℚ))]),
      ((73293/521105 : ℚ), .circle ⟨0, true, 45, 29, none⟩ ⟨0, false, 56, 40, none⟩ ⟨0, true, 109, 94, none⟩ [] [(1, (3 : ℚ))] [(3, (1 : ℚ))]),
      ((4964/104221 : ℚ), .circle ⟨0, true, 45, 29, none⟩ ⟨0, false, 74, 56, none⟩ ⟨0, true, 117, 109, none⟩ [] [(1, (4 : ℚ))] [(3, (1 : ℚ))]),
      ((2482/521105 : ℚ), .circle ⟨0, true, 45, 29, none⟩ ⟨0, false, 91, 75, none⟩ ⟨0, true, 126, 119, none⟩ [(1, (3 : ℚ)), (3, (2 : ℚ))] [(4, (1 : ℚ))] [(3, (1 : ℚ))]),
      ((2482/521105 : ℚ), .circle ⟨0, true, 51, 35, none⟩ ⟨0, false, 90, 74, none⟩ ⟨0, true, 126, 119, none⟩ [] [(4, (1 : ℚ))] [(1, (4 : ℚ)), (3, (2 : ℚ))]),
      ((10740/104221 : ℚ), .circle ⟨0, true, 56, 40, none⟩ ⟨0, false, 29, 15, none⟩ ⟨0, true, 94, 80, none⟩ [] [(1, (2 : ℚ))] [(0, (4 : ℚ)), (3, (1 : ℚ))]),
      ((13577/521105 : ℚ), .circle ⟨0, true, 56, 40, none⟩ ⟨0, false, 45, 29, none⟩ ⟨0, true, 109, 94, none⟩ [] [(1, (3 : ℚ))] [(0, (4 : ℚ)), (3, (1 : ℚ))]),
      ((57349/521105 : ℚ), .circle ⟨0, true, 74, 56, none⟩ ⟨0, false, 29, 15, none⟩ ⟨0, true, 109, 94, none⟩ [] [(1, (3 : ℚ))] [(0, (5 : ℚ)), (3, (1 : ℚ))]),
      ((7446/104221 : ℚ), .circle ⟨0, true, 90, 74, none⟩ ⟨0, false, 29, 15, none⟩ ⟨0, true, 117, 109, none⟩ [] [(1, (4 : ℚ))] [(0, (6 : ℚ)), (3, (1 : ℚ))]),
      ((8687/104221 : ℚ), .circle ⟨0, true, 119, 112, none⟩ ⟨0, false, 5, 0, some (true, [(0, (2 : ℚ)), (2, (8 : ℚ))])⟩ ⟨0, true, 124, 117, none⟩ [(0, (5 : ℚ)), (2, (9 : ℚ))] [(1, (5 : ℚ))] [(0, (1 : ℚ)), (3, (2 : ℚ))]),
      ((3723/104221 : ℚ), .circle ⟨1, true, 59, 42, none⟩ ⟨1, false, 84, 66, none⟩ ⟨1, true, 128, 120, none⟩ [] [] [(2, (3 : ℚ))]),
      ((8687/208442 : ℚ), .circle ⟨1, true, 75, 56, none⟩ ⟨1, false, 70, 51, none⟩ ⟨1, true, 128, 120, none⟩ [] [] [(0, (4 : ℚ))]),
      ((18758/104221 : ℚ), .word 2 (some ⟨2, true, 45, 27, none⟩) [(2, ⟨2, false, 45, 27, none⟩), (0, ⟨2, false, 14, 0, some (true, [(0, (1 : ℚ))])⟩)] ⟨(4887/33200 : ℚ), (0 : ℚ), (0 : ℚ), (-81/83 : ℚ)⟩ [(3, (1 : ℚ))] [(2, (1 : ℚ)), (9, (1 : ℚ))] [(0, (162/83 : ℚ)), (10, (81/83 : ℚ))] [(2, (2/83 : ℚ)), (9, (2/83 : ℚ))]),
      ((3723/104221 : ℚ), .orefl 0 1 false true false true 12 20 106 113 [(4, (1 : ℚ))] []),
      ((19856/521105 : ℚ), .orefl 0 1 false true true false 12 21 106 113 [] []),
      ((3723/104221 : ℚ), .orefl 0 1 false true false true 13 17 108 112 [(4, (1 : ℚ))] []),
      ((1241/521105 : ℚ), .orefl 0 1 false true false true 13 31 93 112 [(4, (1 : ℚ))] []),
      ((3723/521105 : ℚ), .orefl 0 1 false true true false 13 35 91 112 [] []),
      ((28114/104221 : ℚ), .orefl 0 1 false true false true 17 43 83 109 [] [(0, (5 : ℚ)), (3, (8 : ℚ))]),
      ((3723/104221 : ℚ), .orefl 0 1 false true true false 19 42 84 107 [] []),
      ((1241/521105 : ℚ), .orefl 0 1 false true true false 20 31 93 107 [(4, (1 : ℚ))] [(4, (4 : ℚ))]),
      ((1241/40085 : ℚ), .orefl 0 1 false true false true 20 31 93 107 [(4, (1 : ℚ))] [(4, (4 : ℚ))]),
      ((21097/521105 : ℚ), .orefl 0 1 false true false true 21 34 91 106 [(4, (1 : ℚ))] []),
      ((1241/521105 : ℚ), .orefl 0 1 false true true false 34 36 90 92 [] [(4, (3 : ℚ))]),
      ((1241/521105 : ℚ), .orefl 0 1 false true false true 36 43 83 90 [] []),
      ((100858/521105 : ℚ), .orefl 1 1 false true false true 32 34 75 78 [(4, (1 : ℚ))] []),
      ((141880/104221 : ℚ), .dom 0),
      ((12410/104221 : ℚ), .amin),
      ((149068/521105 : ℚ), .alast false),
      ((409152/521105 : ℚ), .alast true),
      ((82575/104221 : ℚ), .birth 12 []),
      ((-19856/521105 : ℚ), .cond 112 []),
      ((3723/104221 : ℚ), .cond 113 [(4, (1 : ℚ))]),
      ((-3723/104221 : ℚ), .cond 116 [(2, (9 : ℚ))]),
      ((3723/104221 : ℚ), .cond 122 [(0, (9 : ℚ)), (2, (1 : ℚ))]),
      ((3723/104221 : ℚ), .cond 123 [(2, (10 : ℚ))]),
      ((3723/40085 : ℚ), .sym 0 1 119 120 [(0, (1 : ℚ)), (3, (1 : ℚ))]),
      ((3723/104221 : ℚ), .sym 5 8 115 116 [(0, (7 : ℚ)), (2, (1 : ℚ))]),
      ((3723/104221 : ℚ), .sym 8 9 114 115 [(0, (8 : ℚ))]),
      ((3723/104221 : ℚ), .sym 9 12 113 114 [(1, (1 : ℚ))]),
      ((38471/1042210 : ℚ), .sym 51 52 74 75 [(0, (5 : ℚ))]),
      ((38471/1042210 : ℚ), .sym 52 56 70 74 [(1, (4 : ℚ))]),
      ((3723/208442 : ℚ), .sym 56 57 69 70 [(1, (3 : ℚ)), (3, (1 : ℚ))]),
      ((3723/208442 : ℚ), .sym 57 58 67 69 [(1, (1 : ℚ)), (3, (3 : ℚ))]),
      ((3723/208442 : ℚ), .sym 58 59 66 67 [(3, (4 : ℚ))]),
      ((-3723/208442 : ℚ), .sym 59 60 65 66 [(0, (1 : ℚ)), (3, (5 : ℚ))])] }
theorem a23rln3criticals_0_000_ok : a23rln3criticals_0_000.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)

def a23rln3criticals_0_all : List PCert := [a23rln3criticals_0_000]
theorem a23rln3criticals_0_all_ok : ∀ c ∈ a23rln3criticals_0_all, c.ok = true := by
  intro c hc
  simp only [a23rln3criticals_0_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · exact a23rln3criticals_0_000_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A23RCover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a23r_words : List WCert := a23rw0_all
theorem a23r_words_ok : ∀ c ∈ a23r_words, c.ok = true := a23rw0_all_ok
def a23r_joints : List PCert := a23rj0_all ++ a23rj1_all ++ a23rj2_all ++ a23rj3_all ++ a23rj4_all ++ a23rj5_all
theorem a23r_joints_ok : ∀ c ∈ a23r_joints, c.ok = true := (pall_ok_append (pall_ok_append (pall_ok_append (pall_ok_append (pall_ok_append a23rj0_all_ok a23rj1_all_ok) a23rj2_all_ok) a23rj3_all_ok) a23rj4_all_ok) a23rj5_all_ok)
theorem a23r_words_db : certsDB (23/60 : ℚ) (1/6 : ℚ) a23r_words = true := by decide +kernel
theorem a23r_joints_db : pcertsDB2 (23/60 : ℚ) (1/6 : ℚ) a23r_joints = true := by decide +kernel
def a23r_box_n4 : WCert := { d := (23/60 : ℚ), alo := (17/200 : ℚ), ahi := (9/100 : ℚ), tlo := (17/200 : ℚ), thi := (23/120 : ℚ), n := 4, m := 4, guard := 0, bound := 0, rows := [] }
def a23r_box_n3critical : WCert := { d := (23/60 : ℚ), alo := (93/800 : ℚ), ahi := (47/400 : ℚ), tlo := (93/800 : ℚ), thi := (71/600 : ℚ), n := 3, m := 3, guard := 0, bound := 0, rows := [] }
def a23r_box_n3left : WCert := { d := (23/60 : ℚ), alo := (1/9 : ℚ), ahi := (89/800 : ℚ), tlo := (1/9 : ℚ), thi := (43/384 : ℚ), n := 3, m := 3, guard := 0, bound := 0, rows := [] }
def a23r_boxes : List WCert := [a23r_box_n4, a23r_box_n3critical, a23r_box_n3left]
def a23r_doms : List (List Aff) := a23r_words.map WCert.dom ++ a23r_joints.map PCert.dom ++ a23r_boxes.map WCert.dom
def a23r_region : List Aff := [⟨(-7/100 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(23/180 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-7/100 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(23/120 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩]
/-- planar cover: {'leaves': 63, 'splits': 62} -/
def a23r_cover : CTree :=
 (.split ⟨(-23/240 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-11/100 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(3/25 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-23/60 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 8 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (7, (1 : ℚ))]])
 (.split ⟨(-9/80 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-23/200 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(47/400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-151/1200 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-41/300 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 33 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (2 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(5, (1 : ℚ))]])
 (.leaf 37 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (3, (3 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))]]))
 (.split ⟨(-289/2400 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 40 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(1, (1 : ℚ)), (2, (2 : ℚ))]])
 (.split ⟨(93/800 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 44 [[(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ)), (14, (1 : ℚ))], [(1, (1 : ℚ))], [(14, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (4 : ℚ)), (14, (1 : ℚ))], [(0, (2 : ℚ)), (1, (1 : ℚ))]])
 (.split ⟨(-71/600 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 46 [[(1, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(2, (1 : ℚ)), (4, (2 : ℚ))]])
 (.leaf 56 [[(1, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (15, (1 : ℚ))], [(0, (1 : ℚ))], [(15, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (4 : ℚ)), (15, (1 : ℚ))], [(0, (1 : ℚ)), (4, (2 : ℚ))]])))))
 (.split ⟨(-151/1200 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(41/300 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 38 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (6, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1 : ℚ)), (6, (2 : ℚ))]])
 (.leaf 33 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(5, (1 : ℚ))]]))
 (.split ⟨(-73/600 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 42 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(1, (1 : ℚ)), (6, (2 : ℚ))]])
 (.leaf 41 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ)), (13, (1 : ℚ))], [(0, (1 : ℚ))], [(13, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (4 : ℚ)), (13, (1 : ℚ))], [(0, (1 : ℚ)), (6, (2 : ℚ))]]))))
 (.split ⟨(-37/300 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-41/300 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 33 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (2 : ℚ)), (4, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(4, (1 : ℚ))]])
 (.leaf 36 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (3, (3 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))]]))
 (.leaf 34 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ))], [(11, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (4 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))]])))
 (.split ⟨(-37/300 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-41/300 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 33 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (5, (2 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (5, (3 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 35 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (2, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (5, (3 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))]]))
 (.split ⟨(-7/60 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 39 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (5, (3 : ℚ))], [(1, (1 : ℚ)), (2, (2 : ℚ))]])
 (.split ⟨(-89/800 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 43 [[(0, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (12, (1 : ℚ))], [(1, (1 : ℚ))], [(12, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (4 : ℚ)), (12, (1 : ℚ))], [(1, (1 : ℚ)), (3, (2 : ℚ))]])
 (.split ⟨(-17/150 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 45 [[(7, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (1, (1 : ℚ))], [(7, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (7, (3 : ℚ))], [(1, (2 : ℚ)), (2, (1 : ℚ))]])
 (.split ⟨(177/1600 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 20 [[(8, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ)), (14, (1 : ℚ))], [(1, (1 : ℚ))], [(14, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (4 : ℚ)), (14, (1 : ℚ))], [(0, (2 : ℚ)), (1, (1 : ℚ))]])
 (.split ⟨(-43/384 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 47 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(2, (1 : ℚ)), (3, (2 : ℚ))]])
 (.split ⟨(1/9 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 21 [[(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (16, (1 : ℚ))], [(1, (1 : ℚ))], [(16, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (4 : ℚ)), (16, (1 : ℚ))], [(0, (2 : ℚ)), (1, (1 : ℚ))]])
 (.leaf 57 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (16, (1 : ℚ))], [(1, (1 : ℚ))], [(16, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (4 : ℚ)), (16, (1 : ℚ))], [(1, (1 : ℚ)), (4, (2 : ℚ))]]))))))))))
 (.split ⟨(-49/400 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-1/8 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-23/60 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 9 [[(1, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (7, (2 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(1, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ))], [(7, (1 : ℚ)), (9, (1 : ℚ))]])
 (.leaf 49 [[(1, (1 : ℚ))], [(7, (1 : ℚ))], [(1, (1 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(10, (1 : ℚ))], [(1, (1 : ℚ))], [(7, (1 : ℚ))], [(1, (4 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-23/60 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 23 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (9, (1 : ℚ))]])
 (.split ⟨(223/1800 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-913/7200 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-79/600 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 50 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (5, (2 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (5, (3 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 52 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (2, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (5, (3 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))]]))
 (.split ⟨(-59/480 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 54 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (13, (1 : ℚ))], [(1, (1 : ℚ))], [(13, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (4 : ℚ)), (13, (1 : ℚ))], [(1, (1 : ℚ)), (2, (2 : ℚ))]])
 (.leaf 53 [[(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ)), (13, (1 : ℚ))], [(1, (1 : ℚ))], [(13, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (4 : ℚ)), (13, (1 : ℚ))], [(0, (2 : ℚ)), (1, (1 : ℚ))]])))
 (.leaf 49 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (11, (1 : ℚ))], [(0, (2 : ℚ)), (1, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (4 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]]))))
 (.split ⟨(-23/60 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 22 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (8, (1 : ℚ))]])
 (.split ⟨(439/3600 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(79/600 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 51 [[(4, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ))], [(11, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (4 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))]])
 (.leaf 50 [[(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (4, (2 : ℚ))], [(0, (1 : ℚ)), (1, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (4, (3 : ℚ))], [(2, (1 : ℚ))]]))
 (.split ⟨(-913/7200 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-79/600 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 50 [[(2, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 52 [[(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (4, (1 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1 : ℚ)), (4, (2 : ℚ))]]))
 (.leaf 53 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ))], [(11, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (4 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (3, (2 : ℚ))]]))))))
 (.split ⟨(-1/10 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-17/120 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(11/60 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(23/60 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 28 [[(3, (1 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ)), (4, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ)), (3, (3 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 7 [[(3, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (4, (3 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (4, (1 : ℚ))]]))
 (.leaf 7 [[(2, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))], [(3, (1 : ℚ)), (8, (1 : ℚ))]]))
 (.split ⟨(21/200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-29/240 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 16 [[(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (1, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(1, (2 : ℚ)), (2, (1 : ℚ))]])
 (.leaf 15 [[(3, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))], [(10, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (4 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))]]))
 (.split ⟨(-43/400 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-29/240 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(21/160 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 19 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (6, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1 : ℚ)), (6, (2 : ℚ))]])
 (.leaf 29 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(4, (1 : ℚ)), (6, (2 : ℚ))]]))
 (.split ⟨(-271/2400 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 18 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(1, (1 : ℚ)), (6, (2 : ℚ))]])
 (.leaf 17 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ)), (12, (1 : ℚ))], [(0, (1 : ℚ))], [(12, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (4 : ℚ)), (12, (1 : ℚ))], [(0, (1 : ℚ)), (6, (2 : ℚ))]])))
 (.split ⟨(-29/240 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-21/160 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 29 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))]])
 (.leaf 32 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (3, (3 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))]]))
 (.split ⟨(-271/2400 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 31 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(1, (1 : ℚ)), (2, (2 : ℚ))]])
 (.leaf 30 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ)), (12, (1 : ℚ))], [(0, (1 : ℚ))], [(12, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (4 : ℚ)), (12, (1 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))]]))))))
 (.split ⟨(23/60 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 10 [[(3, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ)), (8, (1 : ℚ))], [(7, (1 : ℚ))], [(8, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (4 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 6 [[(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (7, (1 : ℚ))]]))))
 (.split ⟨(-2/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-17/200 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-9/100 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-23/60 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 14 [[(1, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (3 : ℚ))], [(8, (1 : ℚ))], [(9, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (2 : ℚ)), (8, (1 : ℚ))]])
 (.leaf 25 [[(1, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(9, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (5 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-23/60 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 13 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (1, (4 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (8, (1 : ℚ))]])
 (.leaf 55 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(9, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (5 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))]])))
 (.split ⟨(-23/60 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 12 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (1, (4 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (7, (1 : ℚ))]])
 (.leaf 24 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(8, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (5 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))]])))
 (.split ⟨(23/300 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-23/60 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(23/60 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 26 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (4 : ℚ))], [(0, (1 : ℚ)), (5, (3 : ℚ))], [(9, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 5 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (2, (4 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (8, (1 : ℚ))]]))
 (.leaf 27 [[(4, (1 : ℚ))], [(1, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (4, (4 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (5 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(23/60 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 24 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(8, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (5 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 11 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (2, (4 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (7, (1 : ℚ))]])))))
theorem a23r_cover_ok : a23r_cover.ok a23r_doms a23r_region = true := by decide +kernel

def a23r_box_n4_sparse : List PCert := a23rln4s_0_all
theorem a23r_box_n4_sparse_ok : ∀ c ∈ a23r_box_n4_sparse, c.ok = true := a23rln4s_0_all_ok
theorem a23r_box_n4_sparse_db : pcertsDB3 (23/60 : ℚ) (1/6 : ℚ) 4 1 a23r_box_n4_sparse = true := by decide +kernel
/-- 3-D cover: {'leaves': 2, 'splits': 1} -/
def a23r_box_n4_sparse_cover : CTree :=
 (.split ⟨(7/80 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 0 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (3 : ℚ)), (9, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (4 : ℚ)), (3, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(11, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (5, (1 : ℚ))], [(0, (3 : ℚ)), (9, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (5 : ℚ)), (5, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))], [(11, (1 : ℚ))]]))
theorem a23r_box_n4_sparse_cover_ok : a23r_box_n4_sparse_cover.ok (a23r_box_n4_sparse.map PCert.dom) (box3 a23r_box_n4) = true := by decide +kernel

def a23r_box_n4_dense : List PCert := a23rln4d_0_all
theorem a23r_box_n4_dense_ok : ∀ c ∈ a23r_box_n4_dense, c.ok = true := a23rln4d_0_all_ok
theorem a23r_box_n4_dense_db : pcertsDB3 (23/60 : ℚ) (1/6 : ℚ) 4 2 a23r_box_n4_dense = true := by decide +kernel
/-- 3-D cover: {'leaves': 3, 'splits': 2} -/
def a23r_box_n4_dense_cover : CTree :=
 (.split ⟨(-1 : ℚ), (0 : ℚ), (1 : ℚ), (10 : ℚ)⟩
 (.split ⟨(1 : ℚ), (-10 : ℚ), (0 : ℚ), (-1 : ℚ)⟩
 (.leaf 1 [[(2, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(2, (3 : ℚ)), (10, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (4 : ℚ)), (4, (1 : ℚ))], [(10, (1 : ℚ))], [(11, (1 : ℚ))], [(12, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 0 [[(0, (1/7 : ℚ)), (12, (1/7 : ℚ))], [(3, (1 : ℚ))], [(0, (1/7 : ℚ)), (6, (1 : ℚ)), (12, (1/7 : ℚ))], [(0, (3/7 : ℚ)), (10, (1 : ℚ)), (12, (3/7 : ℚ))], [(6, (1 : ℚ))], [(0, (1/7 : ℚ)), (12, (1/7 : ℚ))], [(3, (1 : ℚ))], [(0, (5/7 : ℚ)), (6, (1 : ℚ)), (12, (5/7 : ℚ))], [(10, (1 : ℚ))], [(11, (1 : ℚ))], [(12, (1 : ℚ))], [(0, (10 : ℚ)), (3, (99 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 2 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1/11 : ℚ)), (10, (10/11 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (4 : ℚ)), (3, (1 : ℚ))], [(0, (1/11 : ℚ)), (2, (3 : ℚ)), (10, (10/11 : ℚ))], [(10, (1 : ℚ))], [(0, (1/10 : ℚ)), (2, (29/10 : ℚ)), (5, (1/10 : ℚ))], [(0, (1 : ℚ))], [(0, (1/10 : ℚ)), (2, (99/10 : ℚ)), (5, (1/10 : ℚ))]]))
theorem a23r_box_n4_dense_cover_ok : a23r_box_n4_dense_cover.ok (a23r_box_n4_dense.map PCert.dom) (box3 a23r_box_n4) = true := by decide +kernel

def a23r_box_n3critical_sparse : List PCert := a23rln3criticals_0_all
theorem a23r_box_n3critical_sparse_ok : ∀ c ∈ a23r_box_n3critical_sparse, c.ok = true := a23rln3criticals_0_all_ok
theorem a23r_box_n3critical_sparse_db : pcertsDB3 (23/60 : ℚ) (1/6 : ℚ) 3 1 a23r_box_n3critical_sparse = true := by decide +kernel
/-- 3-D cover: {'leaves': 1, 'splits': 0} -/
def a23r_box_n3critical_sparse_cover : CTree :=
 (.leaf 0 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (3 : ℚ)), (2, (1 : ℚ))], [(1, (2 : ℚ)), (3, (1 : ℚ))], [(9, (1 : ℚ))], [(10, (1 : ℚ))]])
theorem a23r_box_n3critical_sparse_cover_ok : a23r_box_n3critical_sparse_cover.ok (a23r_box_n3critical_sparse.map PCert.dom) (box3 a23r_box_n3critical) = true := by decide +kernel

def a23r_box_n3critical_dense : List PCert := a23rln3criticald_0_all
theorem a23r_box_n3critical_dense_ok : ∀ c ∈ a23r_box_n3critical_dense, c.ok = true := a23rln3criticald_0_all_ok
theorem a23r_box_n3critical_dense_db : pcertsDB3 (23/60 : ℚ) (1/6 : ℚ) 3 2 a23r_box_n3critical_dense = true := by decide +kernel
/-- 3-D cover: {'leaves': 2, 'splits': 1} -/
def a23r_box_n3critical_dense_cover : CTree :=
 (.split ⟨(-1 : ℚ), (1 : ℚ), (1 : ℚ), (6 : ℚ)⟩
 (.leaf 1 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (3 : ℚ)), (3, (1 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))], [(0, (1/6 : ℚ)), (2, (1/6 : ℚ)), (4, (7/6 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 0 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (3 : ℚ)), (3, (1 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))], [(10, (1 : ℚ))], [(0, (1/6 : ℚ)), (2, (5/3 : ℚ)), (5, (1/6 : ℚ))], [(0, (1 : ℚ))]]))
theorem a23r_box_n3critical_dense_cover_ok : a23r_box_n3critical_dense_cover.ok (a23r_box_n3critical_dense.map PCert.dom) (box3 a23r_box_n3critical) = true := by decide +kernel

def a23r_box_n3left_sparse : List PCert := a23rln3lefts_0_all
theorem a23r_box_n3left_sparse_ok : ∀ c ∈ a23r_box_n3left_sparse, c.ok = true := a23rln3lefts_0_all_ok
theorem a23r_box_n3left_sparse_db : pcertsDB3 (23/60 : ℚ) (1/6 : ℚ) 3 1 a23r_box_n3left_sparse = true := by decide +kernel
/-- 3-D cover: {'leaves': 3, 'splits': 2} -/
def a23r_box_n3left_sparse_cover : CTree :=
 (.split ⟨(-23/60 : ℚ), (1 : ℚ), (0 : ℚ), (2 : ℚ)⟩
 (.leaf 2 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (3 : ℚ)), (3, (1 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))], [(0, (1/2 : ℚ)), (2, (1/2 : ℚ)), (4, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(23/60 : ℚ), (0 : ℚ), (-1 : ℚ), (-2 : ℚ)⟩
 (.leaf 0 [[(2, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (3 : ℚ)), (4, (1 : ℚ))], [(3, (2 : ℚ)), (5, (1 : ℚ))], [(11, (1 : ℚ))], [(1, (1/2 : ℚ)), (3, (3/2 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 1 [[(2, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (3 : ℚ)), (4, (1 : ℚ))], [(3, (2 : ℚ)), (5, (1 : ℚ))], [(0, (1/2 : ℚ)), (5, (3/2 : ℚ))], [(1, (1/2 : ℚ)), (3, (3/2 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])))
theorem a23r_box_n3left_sparse_cover_ok : a23r_box_n3left_sparse_cover.ok (a23r_box_n3left_sparse.map PCert.dom) (box3 a23r_box_n3left) = true := by decide +kernel

def a23r_box_n3left_dense : List PCert := a23rln3leftd_0_all
theorem a23r_box_n3left_dense_ok : ∀ c ∈ a23r_box_n3left_dense, c.ok = true := a23rln3leftd_0_all_ok
theorem a23r_box_n3left_dense_db : pcertsDB3 (23/60 : ℚ) (1/6 : ℚ) 3 2 a23r_box_n3left_dense = true := by decide +kernel
/-- 3-D cover: {'leaves': 2, 'splits': 1} -/
def a23r_box_n3left_dense_cover : CTree :=
 (.split ⟨(-1 : ℚ), (0 : ℚ), (1 : ℚ), (7 : ℚ)⟩
 (.leaf 1 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (3 : ℚ)), (3, (1 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))], [(0, (1/7 : ℚ)), (4, (8/7 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 0 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (3 : ℚ)), (3, (1 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))], [(10, (1 : ℚ))], [(0, (1/7 : ℚ)), (2, (13/7 : ℚ)), (5, (1/7 : ℚ))], [(0, (1 : ℚ))]]))
theorem a23r_box_n3left_dense_cover_ok : a23r_box_n3left_dense_cover.ok (a23r_box_n3left_dense.map PCert.dom) (box3 a23r_box_n3left) = true := by decide +kernel

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.A23Rem`
set_option autoImplicit false
noncomputable section

namespace Leanify.ScalarR4
open Erdos361.W0Contract Data

theorem a23r_boxes_pay : ∀ b ∈ a23r_boxes, BoxPays (23 / 60) (1 / 6) b := by
  intro b hb
  simp only [a23r_boxes, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact box_pays _ rfl rfl a23r_box_n4_sparse_ok a23r_box_n4_sparse_db
      a23r_box_n4_sparse_cover_ok a23r_box_n4_dense_ok a23r_box_n4_dense_db
      a23r_box_n4_dense_cover_ok
  · exact box_pays _ rfl rfl a23r_box_n3critical_sparse_ok a23r_box_n3critical_sparse_db
      a23r_box_n3critical_sparse_cover_ok a23r_box_n3critical_dense_ok a23r_box_n3critical_dense_db
      a23r_box_n3critical_dense_cover_ok
  · exact box_pays _ rfl rfl a23r_box_n3left_sparse_ok a23r_box_n3left_sparse_db
      a23r_box_n3left_sparse_cover_ok a23r_box_n3left_dense_ok a23r_box_n3left_dense_db
      a23r_box_n3left_dense_cover_ok

theorem a23_rem : A23Rem := by
  intro M τ a W haτ hτd ⟨h1, h2, h3⟩ hT
  have := mixed_branch a23r_words_ok a23r_words_db a23r_joints_ok a23r_joints_db a23r_boxes_pay
    a23r_cover_ok W haτ (by
      intro g hg
      simp only [a23r_region, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [Aff.ev] <;> linarith)
  push_cast at this
  exact this

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.A23`
set_option autoImplicit false

namespace Leanify.ScalarR4

/-- **The 23/60 anchor.** -/
theorem anchor23_60 (hpk : PackingIntegral) : Anchor23_60 :=
  anchor23_60_of a23_large_min (a23_packing_of hpk) a23_n2 a23_rem

end Leanify.ScalarR4


namespace Leanify.ScalarR4


end Leanify.ScalarR4
end
