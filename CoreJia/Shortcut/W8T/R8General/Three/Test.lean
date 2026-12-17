module
public import Shortcut.W8T.R8General.LBMain

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General

abbrev Tile := ℕ × ℕ × ℕ × ℕ
structure Plan where
  keep : List ℕ
  own : List ℕ
  tiles : List Tile

def Plan.toK (p : Plan) (n i : ℕ) := p.own[i]?.getD n
def Tile.points (e : Tile) : List ℕ := if e.1 = e.2.1 then [e.1] else [e.1,e.2.1]
def Tile.mark (n : ℕ) (e : Tile) : ℕ := if e.2.2.1 < n then (Tile.points e).length else 0
def Tile.tight (n : ℕ) (p : Plan) (e : Tile) : ℕ :=
  if e.1 = e.2.1 ∨ (p.toK n e.1 = n ∧ p.toK n e.2.1 = n) then Tile.mark n e else 0
def Tile.valid (n c : ℕ) (Z : List ℕ) (e : Tile) : Prop :=
  e.1 < n ∧ e.2.1 < n ∧
  (e.2.2.1 < n → e.2.2.1 ∈ Z ∧ e.2.2.2 ∈ Z ∧ (e.1+e.2.1)%n = (cfgSub n c (e.2.2.1+e.2.2.2)))
  where cfgSub (n c t : ℕ) := (c + n*(t+1) - t)%n
instance (n c : ℕ) (Z : List ℕ) (e : Tile) : Decidable (Tile.valid n c Z e) := by
  unfold Tile.valid; infer_instance

def admissible (n c : ℕ) (Z G R B : List ℕ) (p : Plan) : Bool :=
  decide (p.tiles.flatMap Tile.points).Nodup &&
  decide (∀ i ∈ R, i ∈ p.tiles.flatMap Tile.points) &&
  decide ((p.tiles.flatMap Tile.points).length = R.length) &&
  decide (∀ e ∈ p.tiles, Tile.valid n c Z e) &&
  decide (∀ k ∈ G ++ R, k ∈ p.keep ∨ k ∈ B ∨
    (∃ a ∈ Z, ∃ i ∈ k::G, (a+k+i)%n=c) ∨
    (∃ i ∈ R, p.toK n i = k ∧ ∃ a ∈ Z, (a+k+i)%n=c))


inductive Tree where
 | wide (p : Plan) (d : DCert Rw)
 | done (d : DCert Rw)
 | left (i : ℕ) (no yes : Tree)
 | right (i : ℕ) (no yes : Tree)

def can (n c : ℕ) (Z G R B : List ℕ) (i : ℕ) : Bool :=
  !B.contains i && !(Z.any fun y => (if Z.length ≤ 2 then G ++ R else G).any fun b => (y+i+b)%n == c)

/-- For canonical digits there is only one forbidden partner of i at y.
Keep the original test outside that domain. -/
def partners (n c : ℕ) (Z G R B : List ℕ) : ℕ → Bool :=
  let U := if Z.length ≤ 2 then G ++ R else G
  if c < n ∧ ∀ j ∈ U, j < n then
    fun i => !B.contains i && !(Z.any fun y => U.contains ((c+n*(y+i+1)-(y+i))%n))
  else can n c Z G R B

theorem partners_eq (n c : ℕ) (Z G R B : List ℕ) :
    partners n c Z G R B = can n c Z G R B := by
  unfold partners
  dsimp only
  set U := if Z.length ≤ 2 then G ++ R else G
  split
  · rename_i h
    funext i
    have ee (y : ℕ) : U.contains ((c+n*(y+i+1)-(y+i))%n) =
        U.any (fun j => (y+i+j)%n == c) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,List.any_eq_true,beq_iff_eq]
      constructor
      · intro hj
        exact ⟨_,hj,(sub_eq_iff (by omega) (h.2 _ hj) h.1).mp rfl⟩
      · rintro ⟨j,hj,he⟩
        rw [(sub_eq_iff (by omega) (h.2 _ hj) h.1).mpr he]
        exact hj
    simp_rw [ee]
    rfl
  · rfl

def mate (n c z i : ℕ) : ℕ := (tau n c z + n * (i+1) - i) % n
def matched (n c z : ℕ) (R : List ℕ) (i : ℕ) : Bool :=
  decide (i < n) && R.contains (mate n c z i)
/-- The fixed points of the reflection need no missing-partner allowance. -/
def fixedCount (n c z : ℕ) (Z R : List ℕ) : ℕ :=
  if Z.length = 1 then ((R.filter (matched n c z R)).filter fun i => mate n c z i == i).length else 0

def pairCount (n c z : ℕ) (Z R : List ℕ) : ℕ :=
  if Z.length = 1 then (R.filter (matched n c z R)).length else 0



/-- The two lower bounds on B meet at (220/67,12/67).
A single support value eliminates both dual multipliers throughout their cone. -/
theorem pressure {h b : ℤ} {y : ℕ → ℝ} (lo : 4*h ≤ b) (hi : b ≤ 138*h)
    (q : 4 ≤ y 0 + 4*y 2) (p : 28 ≤ y 0 + 138*y 2) :
    (220:ℝ)*h+12*b ≤ 67*((h:ℝ)*y 0+b*y 2) := by
  have a : 0 ≤ (138:ℝ)*h-b := sub_nonneg.mpr (by exact_mod_cast hi)
  have d : 0 ≤ (b:ℝ)-4*h := sub_nonneg.mpr (by exact_mod_cast lo)
  linarith only [mul_le_mul_of_nonneg_left q a, mul_le_mul_of_nonneg_left p d]

def boxCost (f : Form) : ℤ := 8 * (f.map fun p => max 0 p.2).sum

def settle (h b : ℤ) (r : Form) (c : ℤ) : Bool :=
  decide (4*h ≤ b ∧ b ≤ 138*h ∧ 67*(c+boxCost r) ≤ 220*h+12*b)

def paidForm (f : Form) (c : ℤ) : Bool :=
  match f with
  | (0,h)::(2,b)::r => settle (-h) (-b) r c || decide (c+boxCost f ≤ 0)
  | (0,h)::(1,x)::(2,b)::r => settle (-h) (-b) ((1,x)::r) c || decide (c+boxCost f ≤ 0)
  | _ => decide (c+boxCost f ≤ 0)

theorem paidForm_sound (f : Form) (c : ℤ) (y : ℕ → ℝ)
    (hy : ∀ j, 0 ≤ y j) (hu : ∀ j, y j ≤ 8)
    (q : 4 ≤ y 0 + 4*y 2) (p : 28 ≤ y 0 + 138*y 2)
    (ok : paidForm f c = true) : f.ev y + (c : ℝ) ≤ 0 := by
  have box (r : Form) : r.ev y ≤ (boxCost r : ℝ) := by
    simpa only [boxCost,Int.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] using
      ev_le_box r y 8 hy (by simpa using hu)
  have go (h b : ℤ) (r : Form) (s : settle (-h) (-b) r c = true) :
      (h:ℝ)*y 0+(b:ℝ)*y 2+r.ev y+c ≤ 0 := by
    simp only [settle,decide_eq_true_eq] at s
    have a := pressure s.1 s.2.1 q p
    have t : (67:ℝ)*((c:ℝ)+boxCost r) ≤ 220*((-h:ℤ):ℝ)+12*((-b:ℤ):ℝ) := by exact_mod_cast s.2.2
    push_cast at a t
    linarith only [a,t,box r]
  have fallback (a : Form) (h : decide (c+boxCost a ≤ 0) = true) : a.ev y + (c:ℝ) ≤ 0 := by
    have h1 : (c:ℝ)+boxCost a ≤ 0 := by exact_mod_cast of_decide_eq_true h
    linarith only [h1,box a]
  unfold paidForm at ok
  split at ok
  · rename_i h b r
    rw [Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · simpa only [Form.ev_cons,add_assoc] using go h b r ok
    · exact fallback _ ok
  · rename_i h x b r
    rw [Bool.or_eq_true] at ok
    rcases ok with ok|ok
    case inr => exact fallback _ ok
    have t := go h b ((1,x)::r) ok
    simp only [Form.ev_cons] at t ⊢
    linarith only [t]
  · have a : (c:ℝ)+boxCost f ≤ 0 := by exact_mod_cast of_decide_eq_true ok
    linarith only [a,box f]

/-- Represent a finite fibre by its characteristic digits. -/
def bits : List ℕ → ℕ
  | [] => 0
  | i::l => 2^i ||| bits l

theorem in_bits (l : List ℕ) (j : ℕ) : (bits l).testBit j = l.contains j := by
  induction l with
  | nil => simp [bits]
  | cons i l ih =>
    apply Bool.eq_iff_iff.mpr
    rw [bits,Nat.testBit_or,Nat.testBit_two_pow,ih,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.contains_iff_mem,List.mem_cons,eq_comm (a := i)]

def fastPartners (n c : ℕ) (Z G R B : List ℕ) : ℕ → Bool :=
  let U := if Z.length ≤ 2 then G ++ R else G
  if c < n ∧ U.all (fun j => decide (j < n)) then
    let m := bits U
    fun i => !B.contains i && !(Z.any fun y => m.testBit ((c+n*(y+i+1)-(y+i))%n))
  else can n c Z G R B

theorem fastPartners_eq (n c : ℕ) (Z G R B : List ℕ) :
    fastPartners n c Z G R B = can n c Z G R B := by
  suffices fastPartners n c Z G R B = partners n c Z G R B by
    exact this.trans (partners_eq ..)
  simp only [fastPartners,partners,List.all_eq_true,decide_eq_true_eq,in_bits]

def plusAt (i : ℕ) (v : ℤ) : Form → Form
  | [] => [(i,v)]
  | b::bs =>
    if Nat.beq i b.1 then
      if v+b.2 == 0 then bs else (i,v+b.2)::bs
    else if Nat.ble b.1 i then b::plusAt i v bs else (i,v)::b::bs

theorem plusAt_eq (i : ℕ) (v : ℤ) (f : Form) : plusAt i v f = credit (i,v) f := by
  induction f with
  | nil => rfl
  | cons b bs ih =>
    rw [plusAt,credit,ih]
    simp only [Nat.beq_eq,Nat.ble_eq,beq_iff_eq]
    split_ifs <;> first | rfl | omega

def debit (w : ℕ) : Form → Form → Form
  | [], a => a
  | r::rs, a => debit w rs (plusAt r.1 (-((w:ℤ)*r.2)) a)
theorem debit_eq (w : ℕ) (r a : Form) : debit w r a = subScaled a w r := by
  induction r generalizing a with
  | nil => rfl
  | cons b bs ih => rw [debit,plusAt_eq,ih]; rfl

def subtractRows {D : Type} (rows : D → Option Ineq) : Acc → List (D × ℕ) → Option Acc
  | a, [] => some a
  | a, (d,w)::ds => match rows d with
    | none => none
    | some r => subtractRows rows ⟨debit w r.f a.f,a.b+w*r.b⟩ ds

theorem subtractRows_eq {D : Type} (rows : D → Option Ineq) (a : Acc) (ds : List (D × ℕ)) :
    subtractRows rows a ds = run rows a ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨b,w⟩ := d
    rw [subtractRows,run]
    cases rows b <;> simp only [debit_eq,ih]

def project {D : Type} (rows : D → Option Ineq) (g : Form) (c : ℤ) (d : DCert D) : Bool :=
  decide (0 < d.S) &&
  match subtractRows rows ⟨Form.scale d.S g, 0⟩ d.terms with
  | none => false
  | some a => paidForm a.f (d.S * c + a.b)

theorem project_sound {C : Cfg} {g : Form} {c : ℤ} {d : DCert Rw}
    (m : C.m = 3) (ok : project (rowOf C) g c d = true)
    (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j) (hu : ∀ j, y j ≤ 8)
    (hr : Rows C y) : g.ev y + (c : ℝ) ≤ 0 := by
  simp only [project,subtractRows_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hs : (0:ℝ) < d.S := by exact_mod_cast ok.1
  have t := ok.2
  cases e : run (rowOf C) ⟨Form.scale d.S g,0⟩ d.terms with
  | none => rw [e] at t; contradiction
  | some a =>
    rw [e] at t
    have q := (row_b3 hr m).2
    have p : 28 ≤ y 0 + 138*y 2 := by
      have hh := hr .b138 ⟨[(0,-1),(2,-138)],-28⟩ (by simp [rowOf,m])
      simp [Ineq.Holds,Form.ev] at hh
      linarith only [hh]
    have u := paidForm_sound _ _ y hy hu q p t
    have v := run_sound _ y hr _ _ _ e
    simp only [Form.ev_scale] at v
    push_cast at u v
    apply nonpos_of_mul_nonpos_right _ hs
    linarith only [u,v]

def wideCheck (n c : ℕ) (Z : List ℕ) (z : ℕ) (G R H B : List ℕ) (p : Plan) (d : DCert Rw) : Bool :=
  admissible n c Z G R B p &&
  let M := G.filter (fun i => p.keep.contains i)
  let t := (R.filter (fun i => p.keep.contains i)).length
  let C : Cfg := ⟨n,c,3,Z,Dof n c Z,z,M,G⟩
  let a : ℤ := (p.tiles.map (Tile.mark n)).sum
  let f : ℤ := (p.tiles.map (Tile.tight n p)).sum
  project (rowOf { C with K := H })
    (merge (goal C) [(1,-(4*(R.length : ℤ)+6*t+a-7*f)), (2,6*(a-f))])
    (const C + 12*(R.length : ℤ)+6*t-4*a-2*f) d

def terminal (n c : ℕ) (Z : List ℕ) (z : ℕ) (G R H B : List ℕ) (d : DCert Rw) : Bool :=
  let M := G.filter (fastPartners n c Z G R B)
  let t := (R.filter (fastPartners n c Z G R B)).length
  let C : Cfg := ⟨n,c,3,Z,Dof n c Z,z,M,G⟩
  let a : ℤ := pairCount n c z Z R
  let f : ℤ := fixedCount n c z Z R
  project (rowOf { C with K := H })
    (merge (goal C) [(1,-(4*(R.length : ℤ)+6*t+a-7*f)), (2,6*(a-f))])
    (const C + 12*(R.length : ℤ)+6*t-4*a-2*f) d

/-- Insert a residue in an increasing list, keeping at most one copy. -/
def pushDigit (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x < y then x::y::ys else if x = y then y::ys else y::pushDigit x ys

theorem pushDigit_mem (x i : ℕ) (l : List ℕ) :
    i ∈ pushDigit x l ↔ i = x ∨ i ∈ l := by
  induction l with
  | nil => simp [pushDigit]
  | cons y ys ih =>
    rw [pushDigit]
    split
    · simp
    split
    · subst y; simp
    · simp only [List.mem_cons, ih]; tauto

theorem pushDigit_sorted (x : ℕ) {l : List ℕ} (h : l.Pairwise (· < ·)) :
    (pushDigit x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [pushDigit]
  | cons y ys ih =>
    obtain ⟨hy,hs⟩ := List.pairwise_cons.mp h
    rw [pushDigit]
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hxy
      · exact lt_trans hxy (hy i hi)
    split
    · exact h
    · refine List.pairwise_cons.mpr ⟨?_,ih hs⟩
      intro i hi
      rcases (pushDigit_mem _ _ _).mp hi with rfl|hi
      · omega
      · exact hy i hi

def fastDigits (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => if x < n then pushDigit x (fastDigits n xs) else fastDigits n xs

theorem fastDigits_eq (n : ℕ) (l : List ℕ) : fastDigits n l = canon n l := by
  have mem (i : ℕ) : i ∈ fastDigits n l ↔ i < n ∧ i ∈ l := by
    induction l with
    | nil => simp [fastDigits]
    | cons x xs ih =>
      rw [fastDigits]
      split
      · simp only [pushDigit_mem, ih, List.mem_cons]; grind
      · simp only [ih, List.mem_cons]; grind
  have hs : (fastDigits n l).Pairwise (· < ·) := by
    clear mem
    induction l with
    | nil => simp [fastDigits]
    | cons x xs ih =>
      rw [fastDigits]
      split
      · exact pushDigit_sorted x ih
      · exact ih
  refine (canon_eq hs (fun i h => ((mem i).mp h).1)).symm.trans ?_
  unfold canon
  apply List.filter_congr
  intro i hi
  simp [mem,List.mem_range.mp hi]

def test (n c : ℕ) (Z : List ℕ) (z : ℕ) (G R H B : List ℕ) : Tree → Bool
 | .wide p d => wideCheck n c Z z G R H B p d
 | .done d => terminal n c Z z G R H B d
 | .left i a b => test n c Z z G (R.erase i) H B a &&
      test n c Z z (fastDigits n (i::G)) (R.erase i) H B b
 | .right i a b => test n c Z z G R H (i::B) a && test n c Z z G R (i::H) B b


/-- Divide the membership tree without requiring one large kernel reduction. -/
inductive Certified (n c : ℕ) (Z : List ℕ) (z : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → Prop
 | direct {G R H B : List ℕ} {a : Tree} (h : test n c Z z G R H B a = true) : Certified n c Z z G R H B
 | left {G R H B : List ℕ} (i : ℕ)
    (h₀ : Certified n c Z z G (R.erase i) H B)
    (h₁ : Certified n c Z z (canon n (i::G)) (R.erase i) H B) : Certified n c Z z G R H B

def Ticket (n c : ℕ) (p : List ℕ × ℕ) : Prop :=
  Certified n c p.1 p.2 p.1 ((Dof n c p.1).filter fun i => !p.1.contains i) p.1 []

theorem tickets {n c : ℕ} {a b : List (List ℕ × ℕ)}
    (ha : ∀ p ∈ a, Ticket n c p) (hb : ∀ p ∈ b, Ticket n c p) :
    ∀ p ∈ a ++ b, Ticket n c p := fun p h => (List.mem_append.mp h).elim (ha _ ) (hb _)

theorem nextTicket {n c : ℕ} {p : List ℕ × ℕ} {ps : List (List ℕ × ℕ)}
    (h : Ticket n c p) (hs : ∀ x ∈ ps, Ticket n c x) :
    ∀ x ∈ p::ps, Ticket n c x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact h
  · exact hs x hx


end Shortcut.W8T.R8General.LB.Three
