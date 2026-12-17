module
public import Leanify.ScalarR4.Aff

@[expose] public section


/-!
# ScalarR4 · PhysCheck: verified checker for physical-ledger certificates

Transcription of `verify_joint_physical.py` and `verify_joint_last_source.py` (the rows used
by the 23/60, 59/140, 37/84 and W* ledgers).  Variables are the masses
`x[k][i] = |X_k ∩ [p_i, p_{i+1}]|` (`X_0 = M`, `X_1 = J`) between affine breakpoints
`p_0 = 0 ≤ p_1 ≤ ⋯ ≤ p_K` in the parameters `(a, τ, y)`.

Profiles carry their start index (or a clip certificate), so the checker never searches.
Equality rows (`amin`, `alast`, `birth`, `cond`, `stail`, `sym`) may carry any weight.
-/

set_option autoImplicit false

namespace Leanify.ScalarR4

/-- A circle profile `|X_kind ∩ [p_start, p_i]|` for the period `hid` (`0` a, `1` τ, `2` y).
Either `p_start = p_i - h` exactly (`clip = none`), or `start = 0` and
`p_i - h ≤ 0` (`clip = some (false, dual)`) or `p_i - h ≤ a` (`clip = some (true, dual)`). -/
structure Prof where
  hid : ℕ
  kind : Bool
  i : ℕ
  start : ℕ
  clip : Option (Bool × Dual)
  deriving Repr

inductive PRow where
  | amin
  | alast (kind : Bool)
  | dens
  | box (kind : Bool) (i : ℕ)
  | nonneg (kind : Bool) (i : ℕ)
  | incl (i : ℕ)
  | birth (i : ℕ) (g : Dual)
  | cond (i : ℕ) (g : Dual)
  | stail (i : ℕ) (g : Dual)
  | shift (hid : ℕ) (u v : Bool) (i j r s : ℕ)
  | refl (cid : Bool) (i j r s : ℕ) (g : Dual)
  | sym (i j r s : ℕ) (g : Dual)
  | dil (ell : ℕ) (kind : Bool) (i j r s : ℕ)
  | pmono (p q : Prof) (g : Dual)
  | plip (p q : Prof) (g : Dual)
  | circle (p q z : Prof) (g1 g2 g3 : Dual)
  | asum (u : Bool) (i j : ℕ) (v : Bool) (r s L R : ℕ) (g1 g2 : Dual)
  | orefl (k ell : ℕ) (hy cid u v : Bool) (i j L R : ℕ) (g1 g2 : Dual)
  | dimage (r ka kt ky : ℕ) (kind : Bool) (L R : ℕ) (g1 g2 : Dual)
  | drefl (r ka kt ky : ℕ) (cid kind : Bool) (L R : ℕ) (g1 g2 : Dual)
  | dhull (r : ℕ) (cid : Bool) (start j : ℕ) (maj : Aff) (gd g1 g2 g3 g4 : Dual)
  | word (hid : ℕ) (safe : Option Prof) (ps : List (ℕ × Prof)) (maj : Aff) (gs gz g1 g2 : Dual)
  | dom (k : ℕ)
  | bsum (k l : ℕ) (u : Bool) (i j : ℕ) (v : Bool) (r s L R : ℕ) (g1 g2 : Dual)
  | zpre (i : ℕ) (g : Dual)
  | zint (i j q : ℕ) (g1 g2 : Dual)
  | pres (u v : Bool) (i j L R : ℕ) (g1 g2 : Dual)
  | apush (k ell : ℕ) (kind : Bool) (i j L R : ℕ) (g1 g2 : Dual)
  | gsum (u : Bool) (ka kt ky i j : ℕ) (v : Bool) (ka' kt' ky' r s L R : ℕ) (g1 g2 : Dual)
  | dfill (r mode i j : ℕ) (maj : Aff) (g0 g1 g2 g3 g4 : Dual)
  | dcond (r : ℕ) (maj : Aff) (g1 g2 : Dual)
  | awin (i j : ℕ) (g1 g2 : Dual)
  | third
  deriving Repr

structure PCert where
  d : ℚ
  dom : List Aff
  pts : List Aff
  ord : List Dual
  iA : ℕ
  iT : ℕ
  iD : ℕ
  last : Bool
  n : ℕ
  iY : ℕ
  iSL : ℕ
  density : ℕ
  bound : ℚ
  rows : List (ℚ × PRow)
  /-- Source premise: no ordinary mass on `[0, zp]`. -/
  zp : Option Aff := none
  /-- Source premise: no ordinary mass on these intervals. -/
  zints : List (Aff × Aff) := []
  /-- Source premise: an actual point in `[pa, pb]`. -/
  pres : Option (Aff × Aff) := none
  /-- Source premise: no actual point of `M` in `[d - a, 3d - 1]`. -/
  win : Bool := false
  /-- Source premise `third = 1`: `3 F(y) ≤ y - a`. -/
  third : ℕ := 0
  deriving Repr

namespace PCert
variable (c : PCert)

def K : ℕ := c.pts.length - 1
def pt (i : ℕ) : Aff := c.pts.getD i Aff.zero

def per (hid : ℕ) : Aff := if hid = 0 then Aff.A else if hid = 1 then Aff.T else Aff.Y
def Cc : Aff := Aff.const 1 - Aff.T
def One : Aff := Aff.const 1
def kindOff (kind : Bool) : ℕ := if kind then c.K else 0

/-- `interval(kind, i, j)` as a vector over the `2K` variables. -/
def ivec (kind : Bool) (i j : ℕ) : ℕ → ℚ :=
  fun x => if c.kindOff kind + i ≤ x ∧ x < c.kindOff kind + j then 1 else 0

def vadd (v w : ℕ → ℚ) : ℕ → ℚ := fun x => v x + w x
def vsub (v w : ℕ → ℚ) : ℕ → ℚ := fun x => v x - w x
def vsmul (k : ℚ) (v : ℕ → ℚ) : ℕ → ℚ := fun x => k * v x
def vzero : ℕ → ℚ := fun _ => 0

def profVec (p : Prof) : ℕ → ℚ := c.ivec p.kind p.start p.i

def profOK (p : Prof) : Bool :=
  decide (p.hid ≤ 2) && decide (p.start ≤ p.i) && decide (p.i ≤ c.K) &&
  (match p.clip with
   | none => decide (c.pt p.start = c.pt p.i - PCert.per p.hid)
   | some (false, g) => decide (p.start = 0) && leOK c.dom (c.pt p.i - PCert.per p.hid) Aff.zero g
   | some (true, g) => decide (p.start = 0) && leOK c.dom (c.pt p.i - PCert.per p.hid) Aff.A g)

/-- Shift of a dense image: `ka a + kt τ + ky y`. -/
def dshift (ka kt ky : ℕ) : Aff := (ka : ℚ) • Aff.A + (kt : ℚ) • Aff.T + (ky : ℚ) • Aff.Y
def extra (r : ℕ) : Aff := ((r : ℚ) - 1) • (Aff.Y - Aff.A)
/-- Growth of `rA`: `(2r-1) e` (sparse) or `e + (r-1) w` (dense). -/
def gmul (r : ℕ) : ℚ := if c.density = 1 then 2 * (r : ℚ) - 1 else 1
def gext (r : ℕ) : Aff := if c.density = 1 then Aff.zero else PCert.extra r
/-- The filled interval `[(r-1)a + y, a + (r-1)y]`, reflected for `mode = 1, 2`. -/
def fillLo (r mode : ℕ) : Aff :=
  if mode = 0 then ((r : ℚ) - 1) • Aff.A + Aff.Y
  else (if mode = 1 then PCert.Cc else PCert.One) - (Aff.A + ((r : ℚ) - 1) • Aff.Y)
def fillHi (r mode : ℕ) : Aff :=
  if mode = 0 then Aff.A + ((r : ℚ) - 1) • Aff.Y
  else (if mode = 1 then PCert.Cc else PCert.One) - (((r : ℚ) - 1) • Aff.A + Aff.Y)
def failAff (r : ℕ) : Aff := (1 / 4 : ℚ) • (Aff.A - ((r : ℚ) - 4) • (Aff.Y - Aff.A))
def succAff (r : ℕ) : Aff :=
  (1 / 2 : ℚ) • ((r : ℚ) • Aff.A + (2 : ℚ) • (Aff.Y - Aff.A) + Aff.T - Aff.const 1)

def wordVec (safe : Option Prof) : List (ℕ × Prof) → ℕ → ℚ
  | [] => match safe with | none => vzero | some p => c.profVec p
  | (k, p) :: rest => PCert.vadd (PCert.vsmul (k : ℚ) (c.profVec p)) (wordVec safe rest)

def wordClock (safe : Option Prof) : List (ℕ × Prof) → Aff
  | [] => match safe with | none => Aff.zero | some p => c.pt p.i
  | (k, p) :: rest => (k : ℚ) • c.pt p.i + wordClock safe rest

def isEq : PRow → Bool
  | .amin => true | .alast _ => true | .birth _ _ => true | .cond _ _ => true
  | .stail _ _ => true | .sym _ _ _ _ _ => true | .zpre _ _ => true | .zint _ _ _ _ _ => true
  | .awin _ _ _ _ => true
  | _ => false

def rowVec : PRow → ℕ → ℚ
  | .amin => c.ivec false 0 c.iA
  | .alast kind => c.ivec kind c.iY c.iSL
  | .dens => PCert.vsmul (if c.density = 1 then 2 else -2) (c.ivec false 0 c.iY)
  | .box kind i => c.ivec kind i (i + 1)
  | .nonneg kind i => PCert.vsmul (-1) (c.ivec kind i (i + 1))
  | .incl i => PCert.vsub (c.ivec true i (i + 1)) (c.ivec false i (i + 1))
  | .birth i _ => c.ivec true i (i + 1)
  | .cond i _ => c.ivec false i (i + 1)
  | .stail i _ => c.ivec true i (i + 1)
  | .shift _ u v i j r s => PCert.vsub (c.ivec u i j) (c.ivec v r s)
  | .refl cid i j r s _ => PCert.vadd (c.ivec cid i j) (c.ivec false r s)
  | .sym i j r s _ => PCert.vadd (PCert.vsub (c.ivec false i j) (c.ivec true i j))
      (PCert.vsub (c.ivec true r s) (c.ivec false r s))
  | .dil ell kind i j r s => PCert.vsub (PCert.vsmul (ell : ℚ) (c.ivec kind i j)) (c.ivec kind r s)
  | .pmono p q _ => PCert.vsub (c.profVec p) (c.profVec q)
  | .plip p q _ => PCert.vsub (c.profVec q) (c.profVec p)
  | .circle p q z _ _ _ => PCert.vsub (PCert.vadd (c.profVec p) (c.profVec q)) (c.profVec z)
  | .asum u i j v r s L R _ _ => PCert.vsub (PCert.vadd (c.ivec u i j) (c.ivec v r s)) (c.ivec (u || v) L R)
  | .orefl _ ell _ _ u v i j L R _ _ => PCert.vadd (PCert.vsmul (ell : ℚ) (c.ivec u i j)) (c.ivec v L R)
  | .dimage r _ _ _ kind L R _ _ =>
      PCert.vsub (PCert.vsmul (c.gmul r) (c.ivec false 0 c.iY)) (c.ivec kind L R)
  | .drefl r _ _ _ _ kind L R _ _ =>
      PCert.vadd (PCert.vsmul (c.gmul r) (c.ivec false 0 c.iY)) (c.ivec kind L R)
  | .dhull r cid start j _ _ _ _ _ _ =>
      PCert.vadd (PCert.vsmul (c.gmul r) (c.ivec false 0 c.iY)) (c.ivec cid start j)
  | .word _ safe ps _ _ _ _ _ => c.wordVec safe ps
  | .dom _ => PCert.vzero
  | .bsum _ _ u i j v r s L R _ _ =>
      PCert.vsub (PCert.vadd (c.ivec u i j) (c.ivec v r s)) (c.ivec (u || v) L R)
  | .zpre i _ => c.ivec false 0 i
  | .zint i j _ _ _ => c.ivec false i j
  | .pres u v i j L R _ _ => PCert.vadd (c.ivec u L R) (c.ivec v i j)
  | .apush _ ell kind i j L R _ _ =>
      PCert.vsub (PCert.vsmul (ell : ℚ) (c.ivec kind i j)) (c.ivec kind L R)
  | .gsum u _ _ _ i j v _ _ _ r s L R _ _ =>
      PCert.vsub (PCert.vadd (c.ivec u i j) (c.ivec v r s)) (c.ivec (u || v) L R)
  | .dfill _ mode i j _ _ _ _ _ _ =>
      if mode = 0 then PCert.vsmul (-1) (c.ivec false i j) else c.ivec (decide (mode = 2)) i j
  | .dcond _ _ _ _ => c.ivec false 0 c.iY
  | .awin i j _ _ => c.ivec false i j
  | .third => PCert.vsmul 3 (c.ivec false 0 c.iY)

def rowRhs : PRow → Aff
  | .amin => Aff.zero
  | .alast _ => Aff.zero
  | .dens => (if c.density = 1 then (1 : ℚ) else -1) • (Aff.Y - Aff.A)
  | .box _ i => c.pt (i + 1) - c.pt i
  | .nonneg _ _ => Aff.zero
  | .incl _ => Aff.zero
  | .birth _ _ => Aff.zero
  | .cond i _ => c.pt (i + 1) - c.pt i
  | .stail i _ => c.pt (i + 1) - c.pt i
  | .shift _ _ _ _ _ _ _ => Aff.zero
  | .refl _ i j _ _ _ => c.pt j - c.pt i
  | .sym _ _ _ _ _ => Aff.zero
  | .dil _ _ _ _ _ _ => Aff.zero
  | .pmono _ _ _ => Aff.zero
  | .plip p q _ => c.pt q.i - c.pt p.i
  | .circle _ _ _ _ _ _ => Aff.zero
  | .asum _ _ _ _ _ _ _ _ _ _ => Aff.zero
  | .orefl _ _ _ _ _ _ _ _ L R _ _ => c.pt R - c.pt L
  | .dimage r _ _ _ _ _ _ _ _ => Aff.zero - c.gext r
  | .drefl r _ _ _ _ _ L R _ _ => c.pt R - c.pt L - c.gext r
  | .dhull r _ _ _ maj _ _ _ _ _ => maj - c.gext r
  | .word hid _ _ maj _ _ _ _ => PCert.per hid + maj
  | .dom k => c.dom.getD k Aff.zero
  | .bsum _ _ _ _ _ _ _ _ _ _ _ _ => Aff.zero
  | .zpre _ _ => Aff.zero
  | .zint _ _ _ _ _ => Aff.zero
  | .pres _ _ _ _ L R _ _ => c.pt R - c.pt L
  | .apush _ _ _ _ _ _ _ _ _ => Aff.zero
  | .gsum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Aff.zero
  | .dfill _ mode i j maj _ _ _ _ _ => if mode = 0 then maj - (c.pt j - c.pt i) else maj
  | .dcond _ maj _ _ => maj
  | .awin _ _ _ _ => Aff.zero
  | .third => Aff.Y - Aff.A

/-- The presence interval (or `[0,0]` when absent). -/
def presLo : Aff := match c.pres with | none => Aff.zero | some p => p.1
def presHi : Aff := match c.pres with | none => Aff.zero | some p => p.2

def ivOK (i j : ℕ) : Bool := decide (i ≤ j) && decide (j ≤ c.K)

def rowOK : PRow → Bool
  | .amin => decide (c.iA ≤ c.K) && decide (c.pt c.iA = Aff.A)
  | .alast _ => c.last && c.ivOK c.iY c.iSL
  | .dens => c.last && (decide (c.density = 1) || decide (c.density = 2)) && decide (c.iY ≤ c.K)
  | .box _ i => decide (i < c.K)
  | .nonneg _ i => decide (i < c.K)
  | .incl i => decide (i < c.K)
  | .birth i g => decide (i < c.K) && leOK c.dom (c.pt (i + 1)) Aff.T g
  | .cond i g => decide (i < c.K) && leOK c.dom PCert.Cc (c.pt i) g
  | .stail i g => decide (i < c.K) && leOK c.dom PCert.One (c.pt i) g
  | .shift hid u v i j r s =>
      decide (hid ≤ 2) && (c.last || decide (hid ≤ 1)) &&
      ((u == v) || (hid == 1 && !u && v)) && c.ivOK i j && c.ivOK r s &&
      decide (c.pt r = c.pt i + PCert.per hid) && decide (c.pt s = c.pt j + PCert.per hid)
  | .refl cid i j r s g => c.ivOK i j && c.ivOK r s &&
      leOK c.dom (c.pt j) (if cid then PCert.One else PCert.Cc) g &&
      decide (c.pt r = (if cid then PCert.One else PCert.Cc) - c.pt j) &&
      decide (c.pt s = (if cid then PCert.One else PCert.Cc) - c.pt i)
  | .sym i j r s g => c.ivOK i j && c.ivOK r s && leOK c.dom (c.pt j) PCert.One g &&
      decide (c.pt r = PCert.One - c.pt j) && decide (c.pt s = PCert.One - c.pt i)
  | .dil ell _ i j r s => decide (1 ≤ ell) && c.ivOK i j && c.ivOK r s &&
      decide (c.pt r = (ell : ℚ) • c.pt i) && decide (c.pt s = (ell : ℚ) • c.pt j)
  | .pmono p q g => c.profOK p && c.profOK q && decide (p.hid = q.hid) && (p.kind == q.kind) &&
      (c.last || decide (p.hid ≤ 1)) && leOK c.dom (c.pt p.i) (c.pt q.i) g
  | .plip p q g => c.profOK p && c.profOK q && decide (p.hid = q.hid) && (p.kind == q.kind) &&
      (c.last || decide (p.hid ≤ 1)) && leOK c.dom (c.pt p.i) (c.pt q.i) g
  | .circle p q z g1 g2 g3 => c.profOK p && c.profOK q && c.profOK z &&
      decide (p.hid = q.hid) && decide (p.hid = z.hid) && (c.last || decide (p.hid ≤ 1)) &&
      (p.kind == z.kind) && !q.kind &&
      leOK c.dom (c.pt p.i + c.pt q.i) (c.pt z.i) g1 &&
      leOK c.dom (c.pt z.i) ((if p.kind then PCert.One else PCert.Cc) + PCert.per p.hid) g2 &&
      (!p.kind || leOK c.dom Aff.T (c.pt p.i) g3)
  | .asum u i j v r s L R g1 g2 => c.ivOK i j && c.ivOK r s && c.ivOK L R &&
      decide (c.pt i = (if u then Aff.T else Aff.A)) && decide (c.pt r = (if v then Aff.T else Aff.A)) &&
      leOK c.dom (c.pt L) (c.pt i + c.pt r) g1 && leOK c.dom (c.pt j + c.pt s) (c.pt R) g2
  | .orefl k ell hy cid u v i j L R g1 g2 => decide (1 ≤ ell) && (c.last || !hy) &&
      c.ivOK i j && c.ivOK L R &&
      (if cid then ((u && !v) || (!u && v)) else (!u && !v)) &&
      (let center := (if cid then PCert.One else PCert.Cc) - (k : ℚ) • (if hy then Aff.Y else Aff.A)
       leOK c.dom (c.pt L) (center - (ell : ℚ) • c.pt j) g1 &&
       leOK c.dom (center - (ell : ℚ) • c.pt i) (c.pt R) g2)
  | .dimage r ka kt ky kind L R g1 g2 => c.last && (decide (c.density = 1) || decide (c.density = 2)) &&
      decide (1 ≤ r) &&
      (!kind || decide (1 ≤ kt)) && c.ivOK L R && decide (c.iY ≤ c.K) &&
      leOK c.dom (c.pt L) ((r : ℚ) • Aff.A + PCert.dshift ka kt ky) g1 &&
      leOK c.dom ((r : ℚ) • Aff.Y + PCert.dshift ka kt ky) (c.pt R) g2
  | .drefl r ka kt ky cid kind L R g1 g2 => c.last && (decide (c.density = 1) || decide (c.density = 2)) &&
      decide (1 ≤ r) &&
      (if cid then (kind || decide (1 ≤ kt)) else !kind) && c.ivOK L R && decide (c.iY ≤ c.K) &&
      (let center := if cid then PCert.One else PCert.Cc
       leOK c.dom (c.pt L) (center - ((r : ℚ) • Aff.Y + PCert.dshift ka kt ky)) g1 &&
       leOK c.dom (center - ((r : ℚ) • Aff.A + PCert.dshift ka kt ky)) (c.pt R) g2)
  | .dhull r cid start j maj gd g1 g2 g3 g4 => c.last && (decide (c.density = 1) || decide (c.density = 2)) &&
      decide (1 ≤ r) &&
      decide (start = (if cid then c.iT else c.iA)) && c.ivOK start j && decide (c.iY ≤ c.K) &&
      leOK c.dom (c.pt j) (Aff.const c.d) gd &&
      (let base := if cid then PCert.One else PCert.Cc
       leOK c.dom ((r : ℚ) • Aff.Y - (r : ℚ) • Aff.A) maj g1 &&
       leOK c.dom ((r : ℚ) • Aff.Y - (base - c.pt j)) maj g2 &&
       leOK c.dom ((base - c.pt start) - (r : ℚ) • Aff.A) maj g3 &&
       leOK c.dom ((base - c.pt start) - (base - c.pt j)) maj g4)
  | .word hid safe ps maj gs gz g1 g2 => decide (hid ≤ 2) && (c.last || decide (hid ≤ 1)) &&
      ps.all (fun p => c.profOK p.2 && decide (p.2.hid = hid) && !p.2.kind) &&
      (match safe with
       | none => leOK c.dom Aff.zero maj g1 &&
           leOK c.dom (c.wordClock safe ps - (PCert.Cc + PCert.per hid)) maj g2
       | some q => c.profOK q && decide (q.hid = hid) && q.kind &&
           leOK c.dom Aff.T (c.pt q.i) gs && leOK c.dom (c.pt q.i) (PCert.One + PCert.per hid) gz &&
           leOK c.dom Aff.zero maj g1 &&
           leOK c.dom (c.wordClock safe ps - (PCert.One + PCert.per hid)) maj g2)
  | .dom k => decide (k < c.dom.length)
  | .bsum k l u i j v r s L R g1 g2 => decide (1 ≤ k) && decide (1 ≤ l) &&
      c.ivOK i j && c.ivOK r s && c.ivOK L R &&
      decide (c.pt i = (k : ℚ) • Aff.T) && decide (c.pt r = (l : ℚ) • Aff.T) &&
      leOK c.dom (c.pt L) (((k : ℚ) + l) • Aff.T) g1 && leOK c.dom (c.pt j + c.pt s) (c.pt R) g2
  | .zpre i g => decide (i ≤ c.K) &&
      (match c.zp with | none => false | some v => leOK c.dom (c.pt i) v g)
  | .zint i j q g1 g2 => c.ivOK i j && decide (q < c.zints.length) &&
      leOK c.dom (c.zints.getD q (Aff.zero, Aff.zero)).1 (c.pt i) g1 &&
      leOK c.dom (c.pt j) (c.zints.getD q (Aff.zero, Aff.zero)).2 g2
  | .pres u v i j L R g1 g2 => c.ivOK i j && c.ivOK L R && ((u && !v) || (!u && v)) &&
      c.pres.isSome &&
      leOK c.dom (c.pt L) (PCert.One - c.presHi - c.pt j) g1 &&
      leOK c.dom (PCert.One - c.presLo - c.pt i) (c.pt R) g2
  | .apush k ell _ i j L R g1 g2 => decide (1 ≤ ell) && c.ivOK i j && c.ivOK L R &&
      (decide (k = 0) || c.pres.isSome) &&
      leOK c.dom (c.pt L) ((k : ℚ) • c.presLo + (ell : ℚ) • c.pt i) g1 &&
      leOK c.dom ((k : ℚ) • c.presHi + (ell : ℚ) • c.pt j) (c.pt R) g2
  | .gsum u ka kt ky i j v ka' kt' ky' r s L R g1 g2 =>
      c.ivOK i j && c.ivOK r s && c.ivOK L R &&
      decide (c.pt i = PCert.dshift ka kt ky) && decide (c.pt r = PCert.dshift ka' kt' ky') &&
      (!u || decide (1 ≤ kt)) && (!v || decide (1 ≤ kt')) &&
      leOK c.dom (c.pt L) (c.pt i + c.pt r) g1 && leOK c.dom (c.pt j + c.pt s) (c.pt R) g2
  | .dfill r mode i j maj g0 g1 g2 g3 g4 =>
      c.last && decide (c.density = 2) && decide (2 ≤ r) && decide (mode ≤ 2) &&
      c.ivOK i j && decide (c.iY ≤ c.K) &&
      leOK c.dom (PCert.fillLo r 0) (PCert.fillHi r 0) g0 &&
      leOK c.dom Aff.zero maj g1 &&
      leOK c.dom (PCert.fillLo r mode - c.pt i) maj g2 &&
      leOK c.dom (c.pt j - PCert.fillHi r mode) maj g3 &&
      leOK c.dom ((PCert.fillLo r mode - c.pt i) + (c.pt j - PCert.fillHi r mode)) maj g4
  | .dcond r maj g1 g2 => c.last && decide (c.density = 2) && decide (2 ≤ r) &&
      decide (c.iY ≤ c.K) && leOK c.dom (PCert.failAff r) maj g1 &&
      leOK c.dom (PCert.succAff r) maj g2
  | .awin i j g1 g2 => c.win && c.ivOK i j &&
      leOK c.dom (Aff.const c.d - Aff.A) (c.pt i) g1 &&
      leOK c.dom (c.pt j) (Aff.const (3 * c.d - 1)) g2
  | .third => c.last && decide (c.third = 1) && decide (c.density = 1) && decide (c.iY ≤ c.K)

def rhsSum : List (ℚ × PRow) → Aff
  | [] => Aff.zero
  | (w, r) :: rest => w • c.rowRhs r + rhsSum rest

def vecSum : List (ℚ × PRow) → ℕ → ℚ
  | [], _ => 0
  | (w, r) :: rest, x => w * c.rowVec r x + vecSum rest x

def target : ℕ → ℚ := PCert.vadd (c.ivec false 0 c.iD) (c.ivec true 0 c.iD)

/-- **The checker.** -/
def ok : Bool :=
  decide (2 ≤ c.pts.length) && decide (c.pt 0 = Aff.zero) &&
  decide (c.ord.length = c.K) &&
  (List.range c.K).all (fun i => leOK c.dom (c.pt i) (c.pt (i + 1)) (c.ord.getD i [])) &&
  decide (c.iT ≤ c.K) && decide (c.pt c.iT = Aff.T) &&
  decide (c.iD ≤ c.K) && decide (c.pt c.iD = Aff.const c.d) &&
  decide (0 < c.d) && decide (c.d ≤ 1 / 2) &&
  (!c.last || (decide (2 ≤ c.n) && decide (c.iY ≤ c.K) && decide (c.pt c.iY = Aff.Y) &&
     decide (c.iSL ≤ c.K) && decide (c.pt c.iSL = Aff.const c.d - ((c.n : ℚ) - 1) • Aff.A))) &&
  c.rows.all (fun p => (PCert.isEq p.2 || decide (0 < p.1)) && c.rowOK p.2) &&
  (List.range c.K).all (fun i =>
    decide (0 ≤ c.vecSum c.rows i - c.target i) &&
    decide (0 ≤ c.vecSum c.rows i - c.target i + (c.vecSum c.rows (c.K+i) - c.target (c.K+i)))) &&
  decide (c.rhsSum c.rows = Aff.const c.bound)

end PCert

end Leanify.ScalarR4
