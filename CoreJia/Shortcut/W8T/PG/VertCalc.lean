module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/VertCalc.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Shortcut.W8T.PG.Poly

@[expose] public section


/-! # Part G: the vertex enumeration program for the symmetric subadditive polytope `P_τ` of `ZMod n`.

Untrusted pieces (`nullVec`) only produce certificates that are re-checked. -/

set_option autoImplicit false

namespace Shortcut.W8T.PG.Calc

open Shortcut.W8T.PG.Poly (boxLo boxHi)

def dot (q : ℕ) (g p : Array ℤ) : ℤ :=
  (List.range (q+1)).foldl (fun s k => s + g.getD k 0 * p.getD k 0) 0

/-- linear part of `g` against a direction `d` (indexed from 0) -/
def dotLin (q : ℕ) (g d : Array ℤ) : ℤ :=
  (List.range q).foldl (fun s k => s + g.getD (k+1) 0 * d.getD k 0) 0

/-- free coordinates: the `i ∈ [1,n)` with `i < τ - i (mod n)` -/
def ids (n τ : ℕ) : List ℕ :=
  (List.range n).filter (fun i => 1 ≤ i && i < (τ + n - i) % n)

def unitArr (q k : ℕ) (a : ℤ) : Array ℤ := ((List.range (q+1)).map (fun j => if j = k then a else 0)).toArray

/-- the affine form `2 π_i` in the free coordinates -/
def label (n τ i : ℕ) : Array ℤ :=
  let I := ids n τ
  let q := I.length
  let j := (τ + n - i) % n
  if i = j then unitArr q 0 1
  else match I.idxOf? i with
  | some k => unitArr q (k+1) 2
  | none => match I.idxOf? j with
    | some k => ((List.range (q+1)).map (fun m => if m = 0 then (2:ℤ) else if m = k+1 then -2 else 0)).toArray
    | none => if i = 0 then unitArr q 0 0 else unitArr q 0 2

def cutForm (n τ i j : ℕ) : Array ℤ :=
  let q := (ids n τ).length
  let a := label n τ i
  let b := label n τ j
  let c := label n τ ((i+j) % n)
  ((List.range (q+1)).map (fun k => a.getD k 0 + b.getD k 0 - c.getD k 0)).toArray

def cutsRaw (n τ : ℕ) : List (Array ℤ) :=
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if 1 ≤ i ∧ i ≤ j then
      let h := cutForm n τ i j
      if (List.range (ids n τ).length).any (fun k => h.getD (k+1) 0 ≠ 0) then some h else none
    else none

def lexLt : List ℤ → List ℤ → Bool
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | a::as, b::bs => if a < b then true else if b < a then false else lexLt as bs

def adjDedup {α : Type} [BEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a == b then adjDedup (b :: l) else a :: adjDedup (b :: l)

def sortDedup (l : List (Array ℤ)) : List (Array ℤ) :=
  adjDedup (l.mergeSort (fun a b => lexLt a.toList b.toList || a == b))

def cuts (n τ : ℕ) : List (Array ℤ) := sortDedup (cutsRaw n τ)

def boxCons (q : ℕ) : List (Array ℤ) := (List.range q).flatMap fun k => [boxLo q k, boxHi q k]

def cubeL : ℕ → List (List ℤ)
  | 0 => [[]]
  | k+1 => (cubeL k).flatMap fun v => [v ++ [0], v ++ [1]]

def cube (q : ℕ) : List (Array ℤ) := (cubeL q).map fun v => (1 :: v).toArray

def gcdArr (p : Array ℤ) : ℕ := p.toList.foldl (fun g a => Nat.gcd g a.natAbs) 0

def normalize (p : Array ℤ) : Array ℤ :=
  let g := gcdArr p
  if g = 0 then p else p.map (fun a => a / (g:ℤ))

/-- untrusted: a nonzero null vector of the integer rows (each of length `q`), if any -/
def nullVec (q : ℕ) (rows : List (Array ℤ)) : Option (Array ℤ) := Id.run do
  let mut M : Array (Array ℚ) := (rows.map fun r => ((List.range q).map (fun k => (r.getD k 0 : ℚ))).toArray).toArray
  let mut piv : Array ℕ := #[]
  let mut r := 0
  for col in [0:q] do
    let mut found := none
    for i in [r:M.size] do
      if found.isNone && (M[i]!)[col]! ≠ 0 then found := some i
    match found with
    | none => pure ()
    | some i =>
      let tmp := M[i]!
      M := M.set! i M[r]!
      M := M.set! r tmp
      let pv := (M[r]!)[col]!
      M := M.set! r (M[r]!.map (· / pv))
      for i2 in [0:M.size] do
        if i2 ≠ r then
          let f := (M[i2]!)[col]!
          if f ≠ 0 then
            M := M.set! i2 ((M[i2]!.zip M[r]!).map fun (a,b) => a - f*b)
      piv := piv.push col
      r := r + 1
  let freeCols := (List.range q).filter (fun c => !piv.contains c)
  match freeCols with
  | [] => return none
  | fc :: _ =>
    let mut d : Array ℚ := Array.replicate q 0
    d := d.set! fc 1
    for k in [0:piv.size] do
      d := d.set! piv[k]! (-((M[k]!)[fc]!))
    let L := d.foldl (fun l x => Nat.lcm l x.den) 1
    return some (d.map fun x => x.num * ((L / x.den : ℕ) : ℤ))

/-- the linear parts (shifted to index 0) of the forms tight at `p` -/
def tightForms (q : ℕ) (cons : List (Array ℤ)) (p : Array ℤ) : List (Array ℤ) :=
  cons.filter (fun g => dot q g p = 0)

/-- trusted: `d` certifies that `p` is not a vertex -/
def nullCert (q : ℕ) (cons : List (Array ℤ)) (p d : Array ℤ) : Bool :=
  (List.range q).any (fun k => d.getD k 0 ≠ 0) && (tightForms q cons p).all (fun g => dotLin q g d = 0)

def removable (q : ℕ) (cons : List (Array ℤ)) (p : Array ℤ) : Bool :=
  match nullVec q ((tightForms q cons p).map fun g => ((List.range q).map fun k => g.getD (k+1) 0).toArray) with
  | none => false
  | some d => nullCert q cons p d

def tightMask (q : ℕ) (cons : List (Array ℤ)) (p : Array ℤ) : List Bool :=
  cons.map (fun g => decide (dot q g p = 0))

def countCommon (a b : List Bool) : ℕ := (List.zipWith (· && ·) a b).count true

def crossPt (q : ℕ) (a b : ℤ) (u w : Array ℤ) : Array ℤ :=
  ((List.range (q+1)).map (fun k => a * w.getD k 0 - b * u.getD k 0)).toArray

structure St where
  cons : List (Array ℤ)
  V : List (Array ℤ)

def step (q : ℕ) (s : St) (h : Array ℤ) : St :=
  if s.V.all (fun p => 0 ≤ dot q h p) then ⟨s.cons ++ [h], s.V⟩ else
  let T := s.V.map (fun p => (p, dot q h p, tightMask q s.cons p))
  let kept := (T.filter (fun x => 0 ≤ x.2.1)).map (·.1)
  let pos := T.filter (fun x => 0 < x.2.1)
  let neg := T.filter (fun x => x.2.1 < 0)
  let cross := pos.flatMap fun x => neg.filterMap fun y =>
    if q ≤ countCommon x.2.2 y.2.2 + 1 then some (normalize (crossPt q x.2.1 y.2.1 x.1 y.1)) else none
  let cons' := s.cons ++ [h]
  ⟨cons', (sortDedup (kept ++ cross)).filter (fun p => !removable q cons' p)⟩

def vertices (n τ : ℕ) : St :=
  let q := (ids n τ).length
  (cuts n τ).foldl (step q) ⟨boxCons q, cube q⟩

end Shortcut.W8T.PG.Calc
