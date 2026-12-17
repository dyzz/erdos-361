module
public import Shortcut.W8T.R8General.Enum
public import Shortcut.W8T.PG.Check
public import Std.Data.HashMap

@[expose] public section


/-! # W8T: Layer B of 8.179 for `n = 16, 18` (program only; soundness in `LBSound`)

All configurations, no unit-symmetry reduction.  For each configuration `(Z, z, K, L)` the linear system
`rowOf` gives `6R ≤ F_A(μ)` (Lemma 8.192 symmetrization: `b_i ≥ Yπ_i`, `π` a point of the symmetric
subadditive polytope of `τ = c - 2z`, `μ = Σ_{i≠0} a_i π_i`, `Y = h+x-2+2v_z`) and `6R ≤ F_B` (shift rows).
* `m = 3`: for every vertex row `p` of the polytope (G62 tables) and every corner `(x, v)` at the kink
  `h* = 260/79`, a branch and bound over the orbits `{i, c-z-i}` (G62 `dfs`, `orbs`) finds every `(K, L)`
  with `F_A(μ_p) > 0` there; at each such leaf `leafOK` must pass.
* `m ≥ 4`: every `L = Z ∪ S` (`S ⊆ D \ Z`) with `c ∉ 2Z + (m-2)(L ∪ {0})`, `K = K'`, must pass `leafOK`.
* `leafOK`: a convex combination `(1-θ)F_A(μ_min) + θF_B ≤ 0` at the 12 corners of the parameter region,
  or an LP certificate (`dcheck`, as in Layer A) for the configuration. -/

set_option autoImplicit false

namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General
open Shortcut.W8T.PG.Chk (Row rowVal minRow dfs orbs maxL scoreI rowOK tabsOK pjOK)

/-- the sorted list of the classes `< n` in `l` -/
def canon (n : ℕ) (l : List ℕ) : List ℕ := (List.range n).filter fun i => l.contains i

/-- `a_i = [i ∈ K] + 2[i ∈ L]` -/
def aK (K L : List ℕ) (i : ℕ) : ℕ := (if K.contains i then 1 else 0) + (if L.contains i then 2 else 0)

/-- `Σ_{0 < i < n} a_i π_i` at a vertex row -/
def price (n : ℕ) (K L : List ℕ) (p : Row) : ℚ :=
  ((List.range n).map fun i => if i = 0 then 0 else (aK K L i : ℚ) * rowVal p i).sum

/-- Collect the integer numerator before dividing by the shared denominator. -/
def weightedNum (p : Row) (w : List (ℕ × ℕ)) : ℤ :=
  (w.map fun e => (e.2 : ℤ) * p.2.getD e.1 0).sum

def iprice (n : ℕ) (K L : List ℕ) : Row → ℚ :=
  let w := (List.range n).map fun i => (i, if i = 0 then 0 else aK K L i)
  fun p => (weightedNum p w : ℚ) / (p.1 : ℚ)

theorem iprice_eq (n : ℕ) (K L : List ℕ) : iprice n K L = price n K L := by
  funext p
  unfold iprice weightedNum price
  simp only [List.map_map, Function.comp_def, rowVal]
  generalize List.range n = is
  induction is with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
    split_ifs <;> push_cast <;> ring

/-- a corner `(h, B, x, v)` of the parameter region -/
structure Cor where
  h : ℚ
  B : ℚ
  x : ℚ
  v : ℚ

/-- the `h`-breakpoints with the stair lower bound of `B` there -/
def hB (m : ℕ) : List (ℚ × ℚ) :=
  if m = 3 then [(3, 1/4), (260/79, 14/79), (4, 14/79)]
  else [((m : ℚ), 1 / ((m : ℚ) + 1)), (((m : ℚ) + 1) * ((m : ℚ) + 2) / ((m : ℚ) + 3), 1 / ((m : ℚ) + 3)),
        ((m : ℚ) + 1, 1 / ((m : ℚ) + 2))]

/-- the corners of `0 ≤ x ≤ 1/2, 0 ≤ v ≤ 1 - 3x/2` -/
def xv : List (ℚ × ℚ) := [(0, 0), (0, 1), (1/2, 0), (1/2, 1/4)]

def cors (m : ℕ) : List Cor := (hB m).flatMap fun hb => xv.map fun p => ⟨hb.1, hb.2, p.1, p.2⟩

/-- `i ∈ c - z - (K or Z) - L` (the shift set of `z`) -/
def inE (n c m z : ℕ) (Z K L : List ℕ) (i : ℕ) : Bool :=
  (if m = 3 then K else Z).any fun k => L.any fun j => (z + k + j + i) % n == c

/-- `g = Σ_{i ∈ L ∩ E} a_i` -/
def gE (n c m z : ℕ) (Z K L : List ℕ) : ℕ :=
  (((List.range n).filter fun i => L.contains i && inE n c m z Z K L i).map (aK K L)).sum

/-- `6(k+2l) - 36nB + (8l+|D|)x + 18tv` -/
def base (n : ℕ) (Z D K L : List ℕ) (k : Cor) : ℚ :=
  6 * ((K.length : ℚ) + 2 * L.length) - 36 * n * k.B + (8 * (L.length : ℚ) + D.length) * k.x +
    18 * (Z.length : ℚ) * k.v

/-- `F_A`: birth costs by the symmetrized price `μ` -/
def FA (n : ℕ) (Z D K L : List ℕ) (μ : ℚ) (k : Cor) : ℚ :=
  base n Z D K L k - 6 * (aK K L 0 : ℚ) * k.x - 6 * (k.h + k.x - 2 + 2 * k.v) * μ

/-- `F_B`: birth costs `≥ x`, and `≥ h + x - 3 + v_z` on the shift set -/
def FBpre (n : ℕ) (Z D K L : List ℕ) (g : ℕ) (k : Cor) : ℚ :=
  base n Z D K L k - 6 * ((K.length : ℚ) + 2 * L.length) * k.x -
    6 * (g : ℚ) * (k.h - 3 + k.v)

def FB (n c m z : ℕ) (Z D K L : List ℕ) (k : Cor) : ℚ :=
  FBpre n Z D K L (gE n c m z Z K L) k

/-- `(1-θ)a + θb ≤ 0` for all pairs -/
def thetaOK (vals : List (ℚ × ℚ)) (θ : ℚ) : Bool :=
  decide (0 ≤ θ) && decide (θ ≤ 1) && vals.all fun ab => decide ((1 - θ) * ab.1 + θ * ab.2 ≤ 0)

/-- candidate `θ`s: the ends and the sign changes (untrusted) -/
def thetas (vals : List (ℚ × ℚ)) : List ℚ :=
  0 :: 1 :: vals.filterMap fun ab => if ab.1 = ab.2 then none else some (ab.1 / (ab.1 - ab.2))

def screenOK (vals : List (ℚ × ℚ)) : Bool := (thetas vals).any (thetaOK vals)

/-- certificate key `(Z, z, K, L)` -/
abbrev Key := List ℕ × ℕ × List ℕ × List ℕ

abbrev CMap := Std.HashMap Key (DCert Rw)

/-- the leaf test for a configuration (lists in any order; they are normalized by `canon`) -/
def leafOK (n c m : ℕ) (tab : List Row) (mp : CMap) (Z D : List ℕ) (z : ℕ) (Kl Ll : List ℕ) : Bool :=
  let K := canon n Kl
  let L := canon n Ll
  (match mp.get? (Z, z, K, L) with
   | some d => dcheck (rowOf ⟨n, c, m, Z, D, z, K, L⟩) (goal ⟨n, c, m, Z, D, z, K, L⟩)
        (const ⟨n, c, m, Z, D, z, K, L⟩) (some 8) d
   | none => false) ||
    (let μ := minRow tab (iprice n K L)
     let g := gE n c m z Z K L
     let vals := (cors m).map fun k => (FA n Z D K L μ k, FBpre n Z D K L g k)
     screenOK vals)

/-! ## `m = 3`: kink screening, integers scaled by `316·den` (`h* = 260/79`, `x = X/4`, `v = V/4`) -/

/-- `316·den·c_i` with `c_0 = x`, `c_i = Yπ_i` -/
def cI (den : ℤ) (nums : Array ℤ) (X V : ℤ) (i : ℕ) : ℤ :=
  if i = 0 then 79 * X * den else (408 + 79 * X + 158 * V) * nums.getD i 0

/-- `316·den·(6 - 6c_i)`: the contribution of `i ∈ K` -/
def fI (den : ℤ) (nums : Array ℤ) (X V : ℤ) (i : ℕ) : ℤ := 1896 * den - 6 * cI den nums X V i

/-- `316·den·(12 + 8x - 12c_i)`: the contribution of `i ∈ L` -/
def gI (den : ℤ) (nums : Array ℤ) (X V : ℤ) (i : ℕ) : ℤ := 3792 * den + 632 * X * den - 12 * cI den nums X V i

/-- `316·den·(-36n·14/79 + |D|x + 18tv)` -/
def constK (n : ℕ) (Z D : List ℕ) (den : ℤ) (X V : ℤ) : ℤ :=
  -2016 * n * den + 79 * (D.length : ℤ) * X * den + 1422 * (Z.length : ℤ) * V * den

/-- the kink corners `(X, V)` -/
def kink : List (ℤ × ℤ) := [(0, 0), (0, 4), (2, 0), (2, 1)]

/-- the generic branch and bound (G62 `screen1` with given score arrays and constant) -/
def screenG (n c : ℕ) (Z : List ℕ) (leaf : List ℕ → List ℕ → Bool)
    (ob : List (ℕ × ℕ × List (ℕ × ℕ × List ℕ × List ℕ))) (fa ga : Array ℤ) (r0 : ℤ) : Bool :=
  let os := ob.map fun o => o.2.2.map fun e => (scoreI fa ga o.1 o.2.1 e.1 e.2.1, e.2.2.1, e.2.2.2)
  let tops := os.map fun o => maxL (o.map (·.1))
  let r := r0 + tops.sum
  decide (r ≤ 0) || dfs n c Z leaf ((os.zip tops).map fun ot => ot.1.map fun e => (ot.2 - e.1, e.2)) r [] []

def screenP (n c : ℕ) (Z D : List ℕ) (leaf : List ℕ → List ℕ → Bool)
    (ob : List (ℕ × ℕ × List (ℕ × ℕ × List ℕ × List ℕ))) (p : Row) (k : ℤ × ℤ) : Bool :=
  screenG n c Z leaf ob ((Array.range n).map (fI p.1 p.2 k.1 k.2)) ((Array.range n).map (gI p.1 p.2 k.1 k.2))
    (constK n Z D p.1 k.1 k.2)

/-- the reflection centre `τ = c - 2z` -/
def tau (n c z : ℕ) : ℕ := (c + 2 * n - 2 * z) % n

def checkZ3 (n c : ℕ) (tabs : ℕ → List Row) (mp : CMap) (Z : List ℕ) : Bool :=
  let D := Dof n c Z
  Z.all fun z =>
    let tab := tabs (tau n c z)
    let ob := orbs n c z Z D
    tab.all fun p => kink.all fun k => screenP n c Z D (leafOK n c 3 tab mp Z D z) ob p k

/-- all half-class sets of `(n, c)` -/
def zs (n c : ℕ) : List (List ℕ) := (List.range n).sublists.filter (zOK n c)

/-- part `p` of `P` (the half-class sets with index `≡ p mod P` in `zs`) -/
def check3 (n c : ℕ) (tabs : ℕ → List Row) (certs : List (Key × DCert Rw)) (P p : ℕ) : Bool :=
  let mp : CMap := Std.HashMap.ofList certs
  tabsOK n tabs && pjOK n c && (zs n c).zipIdx.all fun e => decide (e.2 % P ≠ p) || checkZ3 n c tabs mp e.1

/-! ## `m ≥ 4` -/

/-- the extensions `G ++ T` (`T` a sublist of `rest`) with `P`, pruned: `P` is antitone, so a failing `G`
has no passing extension -/
def grow (P : List ℕ → Bool) : List ℕ → List ℕ → List (List ℕ)
  | G, [] => if P G then [G] else []
  | G, e :: es => if P G then grow P G es ++ grow P (G ++ [e]) es else []

def checkZ4 (n c m : ℕ) (tabs : ℕ → List Row) (mp : CMap) (Z : List ℕ) : Bool :=
  let D := Dof n c Z
  (grow (fun G => !hitZZ n c Z (mulSet n (0 :: G) (m - 2))) Z (D.filter fun i => !Z.contains i)).all fun G =>
    let L := canon n G
    let K := kPrime n c Z L (mulSet n (0 :: L) (m - 3))
    Z.all fun z => leafOK n c m (tabs (tau n c z)) mp Z D z K L

def check4 (n c m : ℕ) (tabs : ℕ → List Row) (certs : List (Key × DCert Rw)) (P p : ℕ) : Bool :=
  let mp : CMap := Std.HashMap.ofList certs
  tabsOK n tabs && (zs n c).zipIdx.all fun e => decide (e.2 % P ≠ p) || checkZ4 n c m tabs mp e.1

end Shortcut.W8T.R8General.LB
