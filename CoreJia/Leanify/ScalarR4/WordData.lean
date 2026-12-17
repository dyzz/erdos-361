module
public import Leanify.ScalarR4.Aff

@[expose] public section


/-! Pure rational checker for weighted strip words.
    The measure-theoretic implication is proved in WordSound. -/
set_option autoImplicit false
noncomputable section
namespace Leanify.ScalarR4
/-! ### Data -/

/-- A source or receiver: kind (`false` = `M`/`P`, `true` = `J`/`Q`) and strip range `[i,j)`;
`j = len` means the full prefix down to the actual minimum / birth. -/
structure Src where
  q : Bool
  i : ℕ
  j : ℕ
  deriving DecidableEq, Repr

inductive WRow where
  | nonneg (i : ℕ)
  | box (i : ℕ)
  | pmono (i : ℕ)
  | qmono (i : ℕ)
  | plast
  | qlast
  | incl (i : ℕ)
  | dom (k : ℕ)
  | pss (i j : ℕ) (maj : Aff) (g1 g2 : Dual)
  | ssk (i k : ℕ) (maj : Aff) (g1 g2 : Dual)
  | dil (q : Bool) (ell i j : ℕ) (maj : Aff) (g1 g2 : Dual)
  | recv (s r : Src) (ell k eta : ℕ) (cond : Bool) (maj : Aff) (g1 g2 g3 g4 : Dual)
  | P (counts : List ℕ) (g : Dual)
  | overP (counts : List ℕ) (maj : Aff) (g1 g2 : Dual)
  | overQ (src : ℕ) (counts : List ℕ) (maj : Aff) (g1 g2 : Dual)
  | Q (src : ℕ) (counts : List ℕ) (g : Dual)
  deriving Repr

structure WCert where
  d : ℚ
  alo : ℚ
  ahi : ℚ
  tlo : ℚ
  thi : ℚ
  n : ℕ
  m : ℕ
  guard : ℕ
  bound : ℚ
  rows : List (ℚ × WRow)
  deriving Repr

namespace WCert
variable (c : WCert)

open Aff in
/-- The polygon (`standard_domain` plus the optional guard), as nonnegative forms. -/
def dom : List Aff :=
  [A - const c.alo, const c.ahi - A, T - const c.tlo, const c.thi - T, T - A,
    A - const (c.d / (c.n + 1)), const (c.d / c.n) - A,
    (c.m : ℚ) • A + T - const c.d, const c.d - ((c.m : ℚ) - 1) • A - T] ++
  (if c.guard = 1 then [T - (2 : ℚ) • A] else if c.guard = 2 then [(2 : ℚ) • A - T] else [])

/-- `t_i = d - i a`. -/
def tm (i : ℕ) : Aff := Aff.const c.d - (i : ℚ) • Aff.A

def len (q : Bool) : ℕ := if q then c.m else c.n
def off (q : Bool) : ℕ := if q then c.n else 0

/-! Vectors over the `n + m` variables. -/
def vind (j : ℕ) : ℕ → ℚ := fun x => if x = j then 1 else 0
def vrng (lo hi : ℕ) : ℕ → ℚ := fun x => if lo ≤ x ∧ x < hi then 1 else 0

def srcVec (s : Src) : ℕ → ℚ := vrng (c.off s.q + s.i) (c.off s.q + s.j)
def srcLo (s : Src) : Aff :=
  if s.j = c.len s.q then (if s.q then Aff.T else Aff.A) else c.tm s.j
def srcHi (s : Src) : Aff := c.tm s.i
def srcOK (s : Src) : Bool := decide (s.i < s.j) && decide (s.j ≤ c.len s.q)

def pword (counts : List ℕ) : ℕ → ℚ := fun x => if x < c.n then (counts.getD x 0 : ℚ) else 0

def clock : List ℕ → ℕ → Aff
  | _, 0 => Aff.zero
  | counts, k + 1 =>
    if counts.getD k 0 = 0 then clock counts k
    else clock counts k + ((counts.getD k 0 : ℕ) : ℚ) • c.tm k

theorem clock_succ (v : List ℕ) (k : ℕ) :
    c.clock v (k+1) = c.clock v k + ((v.getD k 0 : ℕ) : ℚ) • c.tm k := by
  rw [clock]
  split
  · rename_i h
    rw [h]
    have eq (x y : Aff) (a : x.c0 = y.c0) (b : x.ca = y.ca) (t : x.ct = y.ct) (z : x.cy = y.cy) : x = y := by
      cases x; cases y; simp_all
    apply eq <;> simp
  · rfl

def ccut : Aff := Aff.const 1 + Aff.A - Aff.T
def rcut : Aff := Aff.const 1 + Aff.A

def rowVec : WRow → ℕ → ℚ
  | .nonneg i => fun x => -(vind i x)
  | .box i => vind i
  | .pmono i => fun x => vind (i + 1) x - vind i x
  | .qmono i => fun x => vind (c.n + i + 1) x - vind (c.n + i) x
  | .plast => vind (c.n - 1)
  | .qlast => vind (c.n + c.m - 1)
  | .incl i => fun x => vind (c.n + i) x - vind i x
  | .dom _ => fun _ => 0
  | .pss i j _ _ _ => fun x =>
      vrng i c.n x - (if j < c.m then vrng (c.n + j) (c.n + c.m) x else 0)
  | .ssk i k _ _ _ => fun x =>
      vind i x - (if i - k < c.m then vind (c.n + (i - k)) x else 0)
  | .dil q ell i j _ _ _ => fun x =>
      (ell : ℚ) * c.srcVec ⟨q, i, c.len q⟩ x - c.srcVec ⟨q, j, c.len q⟩ x
  | .recv s r ell _ _ _ _ _ _ _ _ => fun x => (ell : ℚ) * c.srcVec s x + c.srcVec r x
  | .P counts _ => c.pword counts
  | .overP counts _ _ _ => c.pword counts
  | .overQ src counts _ _ _ => fun x => c.pword counts x + vind (c.n + src) x
  | .Q src counts _ => fun x => c.pword counts x + vind (c.n + src) x

def rowRhs : WRow → Aff
  | .nonneg _ => Aff.zero
  | .box _ => Aff.A
  | .pmono _ => Aff.zero
  | .qmono _ => Aff.zero
  | .plast => Aff.const c.d - (c.n : ℚ) • Aff.A
  | .qlast => c.tm (c.m - 1) - Aff.T
  | .incl _ => Aff.zero
  | .dom k => c.dom.getD k Aff.zero
  | .pss _ _ maj _ _ => maj
  | .ssk _ _ maj _ _ => maj
  | .dil _ _ _ _ maj _ _ => maj
  | .recv _ _ _ _ _ _ maj _ _ _ _ => maj
  | .P _ _ => Aff.A
  | .overP _ maj _ _ => Aff.A + maj
  | .overQ _ _ maj _ _ => Aff.A + maj
  | .Q _ _ _ => Aff.A

/-- Hull branches of a receiver row. -/
def recvCenter (cond : Bool) : Aff := if cond then Aff.const 1 - Aff.T else Aff.const 1
def recvShift (k eta : ℕ) : Aff := (k : ℚ) • Aff.A + (eta : ℚ) • Aff.T

def rowOK : WRow → Bool
  | .nonneg i => decide (i < c.n + c.m)
  | .box i => decide (i < c.n + c.m)
  | .pmono i => decide (i + 1 < c.n)
  | .qmono i => decide (i + 1 < c.m)
  | .plast => true
  | .qlast => true
  | .incl i => decide (i < c.m)
  | .dom k => decide (k < c.dom.length)
  | .pss i j maj g1 g2 => decide (j ≤ i) && decide (i < c.n) &&
      leOK c.dom Aff.zero maj g1 && leOK c.dom (c.tm i + Aff.T - c.tm j) maj g2
  | .ssk i k maj g1 g2 => decide (1 ≤ k) && decide (k ≤ i) && decide (i < c.n) &&
      leOK c.dom Aff.zero maj g1 && leOK c.dom (c.tm i + Aff.T - c.tm (i - k)) maj g2
  | .dil q ell i j maj g1 g2 => decide (1 ≤ ell) && decide (i < c.len q) && decide (j < c.len q) &&
      leOK c.dom Aff.zero maj g1 && leOK c.dom ((ell : ℚ) • c.tm i - c.tm j) maj g2
  | .recv s r ell k eta cond maj g1 g2 g3 g4 =>
      c.srcOK s && c.srcOK r && decide (1 ≤ ell) && decide (eta ≤ 1) &&
      (if cond then !r.q else (r.q || s.q || decide (eta = 1))) &&
      (let il := (ell : ℚ) • c.srcLo s + recvShift k eta
       let ir := (ell : ℚ) • c.srcHi s + recvShift k eta
       let rl := recvCenter cond - c.srcHi r
       let rr := recvCenter cond - c.srcLo r
       leOK c.dom (ir - il) maj g1 && leOK c.dom (ir - rl) maj g2 &&
       leOK c.dom (rr - il) maj g3 && leOK c.dom (rr - rl) maj g4)
  | .P counts g => decide (counts.length = c.n) && leOK c.dom (c.clock counts c.n) WCert.ccut g
  | .overP counts maj g1 g2 => decide (counts.length = c.n) &&
      leOK c.dom Aff.zero maj g1 && leOK c.dom (c.clock counts c.n - WCert.ccut) maj g2
  | .overQ src counts maj g1 g2 => decide (src < c.m) && decide (counts.length = c.n) &&
      leOK c.dom Aff.zero maj g1 && leOK c.dom (c.tm src + c.clock counts c.n - WCert.rcut) maj g2
  | .Q src counts g => decide (src < c.m) && decide (counts.length = c.n) &&
      leOK c.dom (c.tm src + c.clock counts c.n) WCert.rcut g

def rhsSum : List (ℚ × WRow) → Aff
  | [] => Aff.zero
  | (w, r) :: rest => w • c.rowRhs r + rhsSum rest

def vecSum : List (ℚ × WRow) → ℕ → ℚ
  | [], _ => 0
  | (w, r) :: rest, x =>
    let coeff := c.rowVec r x
    if coeff = 0 then vecSum rest x else w * coeff + vecSum rest x

/-- A surplus of the J-column is saved for a later J-strip. A deficit is
    paid from the M-column at the same index, since J ⊆ M. -/
def pass (a b : ℕ → ℚ) : ℕ → Option (ℚ × ℚ)
  | 0 => some (0,0)
  | i+1 => do
    let (u,v) ← pass a b i
    let t := v + b i
    let s := u + a i + min t 0
    if s < 0 then none else some (s, t - min t 0)

def excessP (i : ℕ) : ℚ := c.vecSum c.rows i - 1
def excessJ (i : ℕ) : ℚ := if i < c.m then c.vecSum c.rows (c.n + i) - 1 else 0

/-- **The checker.** -/
def ok : Bool :=
  decide (1 ≤ c.m) && decide (c.m ≤ c.n) && decide (0 < c.alo) && decide (c.alo < c.ahi) &&
  decide (c.ahi ≤ c.d) && decide (0 < c.tlo) && decide (c.tlo < c.thi) && decide (c.thi < c.d) &&
  decide (c.d ≤ 1 / 2) &&
  c.rows.all (fun p => decide (0 < p.1) && c.rowOK p.2) &&
  (pass c.excessP c.excessJ c.n).isSome &&
  decide (c.rhsSum c.rows = Aff.const c.bound)

end WCert

end Leanify.ScalarR4
end
