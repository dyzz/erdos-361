module
public import Shortcut.W8LOW.W8.Group

@[expose] public section


/-! Enumerate Z first, quotient by its target stabilizer, then grow A.
The cut c ∈ 2Z+2A is hereditary even when k=5, since 0 ∈ A. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.W8.Cut
open Finset
variable {n c : ℕ}

def grow (P : List ℕ → Bool) : List ℕ → List ℕ → List (List ℕ)
  | G, [] => if P G then [G] else []
  | G, e :: es => if P G then grow P G es ++ grow P (G ++ [e]) es else []

theorem grow_complete (P : List ℕ → Bool) (hP : ∀ A B : List ℕ, (∀ x ∈ A, x ∈ B) → P B = true → P A = true) :
    ∀ (rest G T : List ℕ), List.Sublist T rest → P (G ++ T) = true → G ++ T ∈ grow P G rest := by
  intro rest
  induction rest with
  | nil =>
    intro G T hT hP'
    rw [List.sublist_nil.mp hT] at hP' ⊢
    simp only [List.append_nil] at hP' ⊢
    simp [grow, hP']
  | cons e es ih =>
    intro G T hT hPT
    have hG : P G = true := hP G (G ++ T) (fun x hx => List.mem_append_left _ hx) hPT
    simp only [grow, hG, ite_true, List.mem_append]
    cases hT with
    | cons _ h => exact Or.inl (ih G T h hPT)
    | cons_cons _ h =>
      right
      rename_i T'
      have := ih (G ++ [e]) T' h (by simpa using hPT)
      simpa using this


def safe (n c : ℕ) (Z A : List ℕ) : Bool :=
  Z.all fun z => Z.all fun t => A.all fun a => A.all fun b => (z+a+t+b)%n != c%n

theorem safe_iff {Z A : List ℕ} : safe n c Z A = true ↔
    ∀ z ∈ Z, ∀ t ∈ Z, ∀ a ∈ A, ∀ b ∈ A, (z+a+t+b)%n ≠ c%n := by
  simp [safe]

theorem safe_sub {Z A Z' A' : List ℕ} (hz : ∀ i ∈ Z', i ∈ Z) (ha : ∀ i ∈ A', i ∈ A)
    (h : safe n c Z A = true) : safe n c Z' A' = true :=
  safe_iff.mpr fun z h1 t h2 a h3 b h4 => safe_iff.mp h z (hz _ h1) t (hz _ h2) a (ha _ h3) b (ha _ h4)

def first (n c : ℕ) : List (List ℕ) :=
  (grow (fun Z => safe n c Z (0 :: Z)) [] (List.range n)).filter fun Z => decide (3 ≤ Z.length)

def forced (Z : List ℕ) : List ℕ := if 0 ∈ Z then Z else 0 :: Z

def second (n c : ℕ) (Z : List ℕ) : List (List ℕ) :=
  grow (safe n c Z) (forced Z) ((List.range n).filter fun i => !(forced Z).contains i)

def spec (n c : ℕ) (Z : Finset (ZMod n)) : Prop :=
  ∀    (k : ℕ) (hk : k = 4 ∨ k = 5) (A : Finset (ZMod n)) (h0 : (0 : ZMod n) ∈ A) (hZA : Z ⊆ A)
    (hgen : ∀ g : ℕ, 1 < g → g ∣ n → ∃ a ∈ A, ¬ g ∣ a.val)
    (hcard : 2 * n / (k + 3) ≤ A.card)
    (havoid : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ l : List (ZMod n), l.length + 2 = k → (∀ a ∈ l, a ∈ A) →
      z + z' + l.sum ≠ (c : ZMod n))
    {h x B : ℝ} {w u f : ZMod n → ℝ} (_H : Hyp n (c : ZMod n) k A Z h x B w u f),
    (∑ i ∈ A, f i) ≤ n * B

def Win (n c k : ℕ) (A Z : List ℕ) : Prop :=
  ∀ {h x B : ℝ} {w u f : ZMod n → ℝ}, Hyp n (c : ZMod n) k (toFin n A) (toFin n Z) h x B w u f →
    (∑ i ∈ toFin n A, f i) ≤ n * B

def items (n c : ℕ) (Z : List ℕ) (xs : List (List ℕ)) :=
  xs.flatMap fun A => ([4,5].filter fun k => condOK n c k A Z).map fun k => (k,A)
def paid (n c : ℕ) (Z : List ℕ) (xs : List (List ℕ)) : Prop :=
  ∀ p ∈ items n c Z xs, Win n c p.1 p.2 Z

theorem paid_step {Z G : List ℕ} {i : ℕ} {rest : List ℕ}
    (h₀ : paid n c Z (grow (safe n c Z) G rest))
    (h₁ : paid n c Z (grow (safe n c Z) (G ++ [i]) rest)) :
    paid n c Z (grow (safe n c Z) G (i::rest)) := by
  intro p hp
  rw [grow] at hp
  split at hp
  · unfold items at hp
    rw [List.flatMap_append] at hp
    intro h x B w u f H
    exact (List.mem_append.mp hp).elim (fun h => h₀ p h H) (fun h => h₁ p h H)
  · simp [items] at hp

structure Witness where
  v : ℕ
  D : ℕ
  rows : List (ℕ × Desc)

/-- Explicit insertion equations keep sorting reducible in the kernel
across module boundaries. The public equivalence connects it to Mathlib. -/
def insNat (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::bs => if a ≤ b then a::b::bs else b::insNat a bs

def sortNat : List ℕ → List ℕ
  | [] => []
  | a::as => insNat a (sortNat as)

theorem insNat_eq (a : ℕ) (xs : List ℕ) :
    insNat a xs = List.orderedInsert (· ≤ ·) a xs := by
  induction xs with
  | nil => rw [insNat,List.orderedInsert_nil]
  | cons b bs ih => rw [insNat,List.orderedInsert_cons,ih]

theorem sortNat_eq (xs : List ℕ) :
    sortNat xs = List.insertionSort (· ≤ ·) xs := by
  induction xs with
  | nil => rw [sortNat,List.insertionSort_nil]
  | cons a as ih => rw [sortNat,List.insertionSort_cons,ih,insNat_eq]

def sortedImage (n v : ℕ) (L : List ℕ) :=
  sortNat (L.map fun a => (v*a)%n)

theorem cast_sortedImage [NeZero n] (v : ℕ) (L : List ℕ) :
    toFin n (sortedImage n v L) = (toFin n L).image fun x => (v : ZMod n) * x := by
  rw [← cast_mapSort]
  unfold toFin sortedImage mapSort
  rw [sortNat_eq]
  have hp := (List.perm_insertionSort (· ≤ ·) (L.map fun a => (v*a)%n)).trans
    (List.mergeSort_perm (L.map fun a => (v*a)%n) (fun a b => decide (a ≤ b))).symm
  ext x
  rw [List.mem_toFinset,List.mem_toFinset]
  exact (hp.map (fun (i : ℕ) => (i : ZMod n))).mem_iff

def test (n c : ℕ) (Z : List ℕ) (p : ℕ × List ℕ) (w : Witness) : Bool :=
  (unitsFix n c).contains w.v &&
  checkEntry n c ⟨p.1,sortedImage n w.v p.2,sortedImage n w.v Z,w.D,w.rows⟩

def check (n c : ℕ) (Z : List ℕ) : List (ℕ × List ℕ) → List Witness → Bool
 | [], [] => true
 | p::ps,w::ws => test n c Z p w && check n c Z ps ws
 | _,_ => false

variable [NeZero n]

theorem unit_spec (v : ℕ) (hv : v ∈ unitsFix n c) :
    ∃ e : ZMod n ≃+ ZMod n, e c = (c : ZMod n) ∧ ∀ x, e x = (v : ZMod n) * x := by
    unfold unitsFix at hv
    rw [List.mem_filter] at hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨_, hcop, hvc⟩ := hv
    let U : (ZMod n)ˣ := ZMod.unitOfCoprime v hcop
    let e := mulAut U
    have he : ∀ y, e y = (v : ZMod n) * y := fun y => rfl
    have hec : e (c : ZMod n) = c := by
      rw [he]
      have := congrArg (fun m : ℕ => (m : ZMod n)) hvc
      simp only [ZMod.natCast_mod] at this
      push_cast at this
      exact this

    exact ⟨e,hec,he⟩

theorem check_win {Z : List ℕ} : ∀ ps ws, check n c Z ps ws = true →
    ∀ p ∈ ps, Win n c p.1 p.2 Z
  | [],_,_,_,h => by contradiction
  | _::_,[],h,_,_ => by simp [check] at h
  | p::ps,w::ws,h,q,hq => by
    simp only [check, test, Bool.and_eq_true, List.contains_iff_mem] at h
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨e,hec,he⟩ := unit_spec w.v h.1.1
      rename_i a x B f u g
      intro H
      have H' := hyp_map H e hec
      have eq (L : List ℕ) : (toFin n L).map e.toEquiv.toEmbedding = toFin n (sortedImage n w.v L) := by
        rw [cast_sortedImage,Finset.map_eq_image]
        exact congrArg (fun f => Finset.image f (toFin n L)) (funext he)
      rw [eq,eq] at H'
      have hh := checkEntry_sound h.1.2 H'
      change (∑ i ∈ toFin n (sortedImage n w.v q.2), (g ∘ e.symm) i) ≤ _ at hh
      rw [← eq,Finset.sum_map] at hh
      simpa using hh
    · exact check_win ps ws h.2 q hq

/-- Inserting i can only create a forbidden sum involving i. Exchange
the two support entries so that i occupies the first slot. -/
def fits (n c : ℕ) (Z G : List ℕ) (i : ℕ) :=
  (i::G).all fun b => Z.all fun z => Z.all fun t => (z+i+t+b)%n != c%n

theorem fits_iff {Z G : List ℕ} {i : ℕ} (h : safe n c Z G = true) :
    fits n c Z G i = true ↔ safe n c Z (G ++ [i]) = true := by
  simp only [fits,List.all_eq_true,bne_iff_ne,safe_iff,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
  constructor
  · intro a z hz t ht j hj k hk
    rcases hj with hj|hj
    · rcases hk with hk|hk
      · exact h z hz t ht j hj k hk
      · rw [hk,show z+j+t+i = z+i+t+j by omega]
        exact a j (Or.inr hj) z hz t ht
    · rw [hj]; exact a k hk.symm z hz t ht
  · intro a b hb z hz t ht
    exact a z hz t ht i (Or.inr rfl) b hb.symm

def more (n c : ℕ) (Z : List ℕ) : List ℕ → List ℕ → List (List ℕ)
  | G, [] => [G]
  | G, i::is => more n c Z G is ++
      if fits n c Z G i then more n c Z (G ++ [i]) is else []

/-- For a descendant of G, a position forbidden by G is permanently unavailable. -/
theorem more_filter (Z G A rest : List ℕ) (h : ∀ j ∈ G, j ∈ A) :
    more n c Z A (rest.filter (fits n c Z G)) = more n c Z A rest := by
  induction rest generalizing A with
  | nil => rfl
  | cons i is ih =>
    have ext : ∀ j ∈ G, j ∈ A ++ [i] := fun j hj => List.mem_append_left _ (h j hj)
    rw [List.filter_cons]
    by_cases hi : fits n c Z G i = true
    · rw [if_pos hi, more, more, ih A h, ih _ ext]
    · have hf : ¬fits n c Z A i = true := by
        simp only [fits,List.all_eq_true] at hi ⊢
        intro k
        exact hi fun j hj => k j ((List.mem_cons.mp hj).elim
          (fun e => List.mem_cons.mpr (Or.inl e)) (fun u => List.mem_cons_of_mem _ (h _ u)))
      rw [if_neg hi,ih A h, more,if_neg hf,List.append_nil]

def extensions (n c : ℕ) (Z G rest : List ℕ) :=
  if safe n c Z G then more n c Z G (rest.filter (fits n c Z G)) else []

theorem extensions_eq (Z G rest : List ℕ) :
    extensions n c Z G rest = grow (safe n c Z) G rest := by
  unfold extensions
  rw [more_filter Z G G rest (fun _ h => h)]
  induction rest generalizing G with
  | nil => simp [grow,more]
  | cons i rest ih =>
    rw [grow]
    by_cases hg : safe n c Z G = true
    · rw [if_pos hg,← ih,← ih]
      simp only [hg,ite_true,more,fits_iff hg]
    · simp [hg]

theorem pay {ws : List Witness} {Z G rest : List ℕ}
    (h : check n c Z (items n c Z (extensions n c Z G rest)) ws = true) :
    paid n c Z (grow (safe n c Z) G rest) := by
  rw [extensions_eq] at h
  exact check_win _ _ h

def digits (A : Finset (ZMod n)) : List ℕ := (List.range n).filter fun x => decide ((x : ZMod n) ∈ A)
theorem digits_fin (A : Finset (ZMod n)) : toFin n (digits A) = A := by
  ext x
  simp only [digits,toFin,List.mem_toFinset,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨_,ha⟩,rfl⟩; exact ha
  · intro hx; exact ⟨x.val,⟨x.val_lt,by simpa⟩,by simp⟩

theorem len {L : List ℕ} (hd : L.Nodup) (hl : ∀ i ∈ L, i < n) : L.length = (toFin n L).card := by
  unfold toFin
  rw [List.toFinset_card_of_nodup]
  · simp
  · exact hd.map_on (fun a ha b hb h => cast_inj (hl a ha) (hl b hb) h)

theorem from_check {Zs : List ℕ} (hZlt : ∀ i ∈ Zs, i < n) (hd : Zs.Nodup)
    (hchk : paid n c Zs (second n c Zs)) :
    spec n c (toFin n Zs) := by
  intro k hk A h0 hZA hgen hcard havoid h x B w u f H
  set Z := toFin n Zs
  have hn := Nat.pos_of_neZero n
  have hmemZ : ∀ a : ℕ, a < n → ((a : ZMod n) ∈ Z ↔ a ∈ Zs) := fun _ ha => mem_toFin_iff hZlt ha
  have hviol : ∀ z a z' a' : ℕ, (z : ZMod n) ∈ Z → (a : ZMod n) ∈ A → (z' : ZMod n) ∈ Z →
      (a' : ZMod n) ∈ A → (z + a + z' + a') % n = c % n → False := by
    intro z a z' a' hz ha hz' ha' he
    have he' : ((z + a + z' + a' : ℕ) : ZMod n) = (c : ZMod n) := by
      rw [← ZMod.natCast_mod, he, ZMod.natCast_mod]
    push_cast at he'
    rcases hk with rfl | rfl
    · exact havoid _ hz _ hz' [(a : ZMod n), a'] rfl (by simp [ha, ha']) (by simp; rw [← he']; ring)
    · exact havoid _ hz _ hz' [(a : ZMod n), a', 0] rfl (by simp [ha, ha', h0])
        (by simp; rw [← he']; ring)

  let G := forced Zs
  let T := ((List.range n).filter fun i => !G.contains i).filter fun (i : ℕ) => decide ((i : ZMod n) ∈ A)
  let As := G ++ T
  have gmem (i : ℕ) : i ∈ G ↔ i = 0 ∨ i ∈ Zs := by
    unfold G forced
    split
    · grind
    · exact List.mem_cons
  have gin (i : ℕ) (hi : i ∈ G) : i < n ∧ (i : ZMod n) ∈ A := by
    rcases (gmem i).mp hi with rfl|hi
    · exact ⟨hn,by simpa using h0⟩
    · exact ⟨hZlt i hi, hZA ((hmemZ i (hZlt i hi)).mpr hi)⟩
  have ha (i : ℕ) : i ∈ As ↔ i < n ∧ (i : ZMod n) ∈ A := by
    simp only [As,T,List.mem_append,List.mem_filter,List.mem_range,decide_eq_true_eq,
      Bool.not_eq_true',Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    specialize gin i
    tauto
  have hAlt := fun i hi => ((ha i).mp hi).1
  have hmemA : ∀ a : ℕ, a < n → ((a : ZMod n) ∈ A ↔ a ∈ As) := fun i hi => by simp [ha,hi]
  have hAfin : toFin n As = A := by
    ext a
    simpa using (mem_toFin_iff hAlt a.val_lt).trans (hmemA _ a.val_lt).symm
  have hAcard : As.length = A.card := by
    rw [← hAfin]
    apply len _ hAlt
    apply List.nodup_append.mpr
    refine ⟨?_,(List.nodup_range.filter _).filter _,?_⟩
    · unfold G forced
      split
      · exact hd
      · exact List.nodup_cons.mpr ⟨by assumption,hd⟩
    · intro a h1 b hb he
      subst b
      have h2 := hb
      have hnG : a ∉ G := by
        have eq := (List.mem_filter.mp (List.mem_filter.mp h2).1).2
        simpa using eq
      exact hnG h1
  have ha2 : As ∈ second n c Zs := by
    apply grow_complete (safe n c Zs) (fun _ _ hs => safe_sub (fun _ h => h) hs)
    · exact List.filter_sublist
    · exact safe_iff.mpr fun z hz t ht a ha' b hb =>
        hviol z a t b ((hmemZ _ (hZlt z hz)).mpr hz) ((ha _).mp ha').2
          ((hmemZ _ (hZlt t ht)).mpr ht) ((ha _).mp hb).2
  have hcond : condOK n c k As Zs = true := by
    unfold condOK
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true']
    refine ⟨⟨by rw [hAcard]; exact hcard, ?_⟩, ?_⟩
    · by_contra hg
      obtain ⟨hgn, hgA⟩ := gcdList_dvd n As
      have hg0 : gcdList n As ≠ 0 := fun h0' => by
        rw [h0'] at hgn; exact (Nat.pos_iff_ne_zero.1 hn) (Nat.eq_zero_of_zero_dvd hgn)
      obtain ⟨a, ha, hna⟩ := hgen (gcdList n As) (by omega) hgn
      exact hna (hgA _ ((hmemA _ (ZMod.val_lt a)).1 (by simpa using ha)))
    · rw [Bool.and_eq_false_iff]
      by_cases hk5 : k = 5
      · right
        unfold viol5
        split
        · rfl
        · rename_i z z' a1 a2 a3 _
          simp only [decide_eq_false_iff_not]
          rintro ⟨hz, hz', h1, h2, h3, he⟩
          have he' : ((z + z' + a1 + a2 + a3 : ℕ) : ZMod n) = (c : ZMod n) := by
            rw [← ZMod.natCast_mod, he, ZMod.natCast_mod]
          push_cast at he'
          refine havoid (z : ZMod n) ((hmemZ z (hZlt z hz)).2 hz) (z' : ZMod n)
            ((hmemZ z' (hZlt z' hz')).2 hz') [(a1 : ZMod n), a2, a3] (by simp [hk5]) ?_ (by simp; rw [← he']; ring)
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · exact (hmemA _ (hAlt _ h1)).2 h1
          · exact (hmemA _ (hAlt _ h2)).2 h2
          · exact (hmemA _ (hAlt _ h3)).2 h3
      · left; simpa using hk5

  have hh : (k,As) ∈ items n c Zs (second n c Zs) := List.mem_flatMap.mpr ⟨As,ha2,List.mem_map.mpr
    ⟨k,List.mem_filter.mpr ⟨by rcases hk with rfl | rfl <;> simp,hcond⟩,rfl⟩⟩
  have hw : Win n c k As Zs := hchk _ hh
  unfold Win at hw
  rw [hAfin] at hw
  exact hw H


theorem move {v : ℕ} (hv : v ∈ unitsFix n c) {Z : List ℕ}
    (H' : spec n c (toFin n (sortedImage n v Z))) : spec n c (toFin n Z) := by
  obtain ⟨e,hec,he⟩ := unit_spec v hv
  have hz : toFin n (sortedImage n v Z) = (toFin n Z).map e.toEquiv.toEmbedding := by
    rw [cast_sortedImage,Finset.map_eq_image]
    exact congrArg (fun f => Finset.image f (toFin n Z)) (funext he).symm
  rw [hz] at H'
  intro k hk A h0 hZA hgen hcard havoid h x B w u f H
  have HH := hyp_map H e hec
  have ha : ∀ y, y ∈ A.map e.toEquiv.toEmbedding ↔ e.symm y ∈ A := fun y => by
    rw [Finset.mem_map_equiv]; rfl
  have result := H' k hk _ ((ha 0).mpr (by simpa)) (Finset.map_subset_map.mpr hZA)
    (by
      intro g hg hd
      obtain ⟨a,hA,hg'⟩ := hgen g hg hd
      refine ⟨e a, (ha _).mpr (by simpa), fun hdiv => hg' ?_⟩
      have mul : e.symm (e a) = ((e a).val : ZMod n) * e.symm 1 := by
        calc
          _ = e.symm ((e a).val • (1 : ZMod n)) := by simp
          _ = _ := by rw [map_nsmul, nsmul_eq_mul]
      rw [e.symm_apply_apply] at mul
      have hv' := congrArg ZMod.val mul
      simp only [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt (e a))] at hv'
      rw [hv']
      exact (Nat.dvd_mod_iff hd).2 (dvd_mul_of_dvd_left hdiv _))
    (by simpa using hcard)
    (by
      intro z hz z' hz' l hl hmem heq
      rw [Finset.mem_map_equiv] at hz hz'
      refine havoid _ hz _ hz' (l.map e.symm) (by simpa) ?_ ?_
      · intro b hb
        obtain ⟨b,hlb,rfl⟩ := List.mem_map.mp hb
        exact (ha _).mp (hmem b hlb)
      · have h := congrArg e.symm heq
        rw [map_add,map_add,map_list_sum,← hec,e.symm_apply_apply] at h
        exact h) HH
  rw [Finset.sum_map] at result
  simpa using result

def selected (n c : ℕ) (reps : List (List ℕ)) (Z : List ℕ) : Prop :=
  ∃ v ∈ unitsFix n c, sortedImage n v Z ∈ reps

def coveredBy (n c : ℕ) (reps xs : List (List ℕ)) : Prop :=
  ∀ Z ∈ xs, 3 ≤ Z.length → selected n c reps Z

def fronts (n c : ℕ) := grow (fun Z => safe n c Z (0 :: Z))

def verifySelection (n c : ℕ) (reps : List (List ℕ)) :
    List (List ℕ) → List (ℕ × ℕ) → Bool
  | [],[] => true
  | Z::zs,(v,i)::vs => (unitsFix n c).contains v &&
      reps[i]? == some (sortedImage n v Z) && verifySelection n c reps zs vs
  | _,_ => false

theorem selected_of_verify {reps : List (List ℕ)} : ∀ xs vs, verifySelection n c reps xs vs = true →
    ∀ Z ∈ xs, selected n c reps Z
  | [],_,_,_,h => by contradiction
  | _::_,[],h,_,_ => by simp [verifySelection] at h
  | Z::zs,(v,i)::vs,h,Y,hy => by
    simp only [verifySelection,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨v,h.1.1,List.mem_of_getElem? h.1.2⟩
    · exact selected_of_verify zs vs h.2 _ hy

theorem select_chunk {G rest : List ℕ} {reps : List (List ℕ)} {vs : List (ℕ × ℕ)}
    (hh : verifySelection n c reps ((fronts n c G rest).filter fun Z => decide (3 ≤ Z.length)) vs = true) :
    coveredBy n c reps (fronts n c G rest) :=
  fun Z hm hl => selected_of_verify _ _ hh _ (List.mem_filter.mpr ⟨hm,decide_eq_true hl⟩)

theorem both {G rest : List ℕ} {reps : List (List ℕ)} {i : ℕ}
    (h₀ : coveredBy n c reps (fronts n c G rest))
    (h₁ : coveredBy n c reps (fronts n c (G ++ [i]) rest)) :
    coveredBy n c reps (fronts n c G (i::rest)) := by
  intro Z hz
  unfold fronts at hz
  rw [grow] at hz
  split at hz
  · exact (List.mem_append.mp hz).elim (h₀ Z) (h₁ Z)
  · simp at hz

theorem all_faces {reps : List (List ℕ)} (a : coveredBy n c reps (fronts n c [] (List.range n)))
    (b : ∀ Z ∈ reps, spec n c (toFin n Z)) (Z : Finset (ZMod n))
    (hZ3 : 3 ≤ Z.card) (k : ℕ) (hk : k = 4 ∨ k = 5) (A : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∈ A) (hZA : Z ⊆ A)
    (hgen : ∀ g : ℕ, 1 < g → g ∣ n → ∃ a ∈ A, ¬ g ∣ a.val)
    (hcard : 2 * n / (k + 3) ≤ A.card)
    (havoid : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ l : List (ZMod n), l.length + 2 = k → (∀ a ∈ l, a ∈ A) →
      z + z' + l.sum ≠ (c : ZMod n))
    {h x B : ℝ} {w u f : ZMod n → ℝ} (H : Hyp n (c : ZMod n) k A Z h x B w u f) :
    (∑ i ∈ A, f i) ≤ n * B := by
  have hviol : ∀ z a z' a' : ℕ, (z : ZMod n) ∈ Z → (a : ZMod n) ∈ A → (z' : ZMod n) ∈ Z →
      (a' : ZMod n) ∈ A → (z + a + z' + a') % n = c % n → False := by
    intro z a z' a' hz ha hz' ha' he
    have he' : ((z + a + z' + a' : ℕ) : ZMod n) = (c : ZMod n) := by
      rw [← ZMod.natCast_mod, he, ZMod.natCast_mod]
    push_cast at he'
    rcases hk with rfl | rfl
    · exact havoid _ hz _ hz' [(a : ZMod n), a'] rfl (by simp [ha, ha']) (by simp; rw [← he']; ring)
    · exact havoid _ hz _ hz' [(a : ZMod n), a', 0] rfl (by simp [ha, ha', h0])
        (by simp; rw [← he']; ring)

  have hlt (i) (hi : i ∈ digits Z) : i < n := List.mem_range.mp (List.mem_filter.mp hi).1
  have hm (i) (hi : i ∈ digits Z) : (i : ZMod n) ∈ Z := of_decide_eq_true (List.mem_filter.mp hi).2
  have ha (i) (hi : i ∈ 0 :: digits Z) : (i : ZMod n) ∈ A := by
    rcases List.mem_cons.mp hi with rfl|hi
    · simpa using h0
    · exact hZA (hm i hi)
  have hfirst : digits Z ∈ first n c := by
    apply List.mem_filter.mpr
    constructor
    · refine grow_complete _ ?_ _ [] (digits Z) List.filter_sublist ?_
      · intro X Y hs
        apply safe_sub hs
        intro i hi
        exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right (hs _))
      · exact safe_iff.mpr fun z hz t ht i hi j hj => hviol z i t j (hm _ hz) (ha _ hi) (hm _ ht) (ha _ hj)
    · apply decide_eq_true
      rw [len (L := digits Z) (List.nodup_range.filter _) hlt, digits_fin]
      exact hZ3
  obtain ⟨hm₀,hl⟩ := List.mem_filter.mp hfirst
  obtain ⟨v,hv,hm'⟩ := a _ hm₀ (of_decide_eq_true hl)
  have hc := move hv (b _ hm')
  rw [digits_fin] at hc
  exact hc k hk A h0 hZA hgen hcard havoid H

theorem cons_spec {z : List ℕ} {zs : List (List ℕ)} (h : spec n c (toFin n z))
    (t : ∀ a ∈ zs, spec n c (toFin n a)) : ∀ a ∈ z :: zs, spec n c (toFin n a) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact h
  · exact t _ ha

end Shortcut.W8LOW.W8.Cut


section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Shortcut.W8LOW.W8.Cut
variable {n c i j : ℕ} {Z A : List ℕ}

/-- A fresh four-term obstruction can be rotated to put the new digit first. -/
def slot (n c : ℕ) (Z : List ℕ) (i : ℕ) :=
  (i::Z).all fun t => (0::i::Z).all fun a =>
    (0::i::Z).all fun b => (i+a+t+b)%n != c%n

theorem slot_iff (hs : safe n c Z (0::Z) = true) :
    slot n c Z i = true ↔ safe n c (Z++[i]) (0::(Z++[i])) = true := by
  simp only [slot,List.all_eq_true,bne_iff_ne,safe_iff,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
  constructor
  · intro h z hz t ht a ha b hb
    have hA : a = 0 ∨ a = i ∨ a ∈ Z := by grind only
    have hB : b = 0 ∨ b = i ∨ b ∈ Z := by grind only
    rcases hz with hz|rfl
    · rcases ht with ht|rfl
      · by_cases a' : a = i
        · rw [a', show z+i+t+b=i+z+t+b by omega]
          exact h t (Or.inr ht) z (Or.inr (Or.inr hz)) b hB
        by_cases b' : b = i
        · rw [b', show z+a+t+i=i+a+t+z by omega]
          exact h t (Or.inr ht) a hA z (Or.inr (Or.inr hz))
        exact hs z hz t ht a (by grind only) b (by grind only)
      · rw [show z+a+t+b=t+a+z+b by omega]
        exact h z (Or.inr hz) a hA b hB
    · exact h t ht.symm a hA b hB
  · intro h t ht a ha b hb
    exact h i (Or.inr rfl) t ht.symm a (by grind only) b (by grind only)

/-- For two separately admissible digits, fix both positions before
enumerating the two remaining terms, with repetitions allowed. -/
def together (n c : ℕ) (Z : List ℕ) (i j : ℕ) :=
  (0::i::j::Z).all fun a => (0::i::j::Z).all fun b => (i+a+j+b)%n != c%n

theorem together_iff (hj : slot n c Z j = true) :
    together n c Z i j = true ↔ slot n c (Z++[i]) j = true := by
  simp only [slot,together,List.all_eq_true,bne_iff_ne,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at *
  constructor
  · intro h t ht a ha b hb
    have hA : a = 0 ∨ a = i ∨ a = j ∨ a ∈ Z := by grind only
    have hB : b = 0 ∨ b = i ∨ b = j ∨ b ∈ Z := by grind only
    by_cases ti : t = i
    · rw [ti,show j+a+i+b=i+a+j+b by omega]
      exact h a hA b hB
    by_cases ai : a = i
    · rw [ai,show j+i+t+b=i+t+j+b by omega]
      exact h t (by grind only) b hB
    by_cases bi : b = i
    · rw [bi,show j+a+t+i=i+a+j+t by omega]
      exact h a hA t (by grind only)
    exact hj t (by grind only) a (by grind only) b (by grind only)
  · intro h a ha b hb
    rw [show i+a+j+b=j+a+i+b by omega]
    exact h i (by grind only) a (by grind only) b (by grind only)

theorem slot_anti (sub : Z ⊆ A) (h : slot n c A i = true) : slot n c Z i = true := by
  simp only [slot,List.all_eq_true,List.mem_cons] at *
  intro t ht a ha b hb
  have f : ∀ k ∈ Z, k ∈ A := fun _ hk => sub hk
  exact h t (ht.imp_right (f t)) a (ha.imp_right (Or.imp_right (f a))) b (hb.imp_right (Or.imp_right (f b)))

def orbitTree (n c : ℕ) : ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0,Z,_ => [Z]
  | _+1,Z,[] => [Z]
  | t+1,Z,i::R => orbitTree n c t Z R ++
      orbitTree n c t (Z++[i]) (R.filter (together n c Z i))

theorem orbitTree_eq (t : ℕ) (R : List ℕ) (hl : R.length ≤ t)
    (hs : safe n c Z (0::Z) = true) :
    orbitTree n c t Z (R.filter (slot n c Z)) = fronts n c Z R := by
  unfold fronts
  induction t generalizing Z R with
  | zero =>
    have : R = [] := by simpa using hl
    subst R
    simp [orbitTree,grow,hs]
  | succ t ih =>
    cases R with
    | nil => simp [orbitTree,grow,hs]
    | cons i R =>
      have hl' := Nat.le_of_succ_le_succ hl
      rw [grow,ite_eq_left hs,List.filter_cons]
      by_cases h : slot n c Z i = true
      · have he : (R.filter (slot n c Z)).filter (together n c Z i) = R.filter (slot n c (Z++[i])) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro j _
          rw [Bool.eq_iff_iff,Bool.and_eq_true]
          constructor
          · rintro ⟨hk,hj⟩
            exact (together_iff hj).mp hk
          · intro h'
            have hj := slot_anti (fun {_} hz => List.mem_append_left [i] hz) h'
            exact ⟨(together_iff hj).mpr h',hj⟩
        rw [ite_eq_left h,orbitTree,he,ih R hl' hs,ih R hl' ((slot_iff hs).mp h)]
      · have hf : ¬safe n c (Z++[i]) (0::(Z++[i])) = true := mt (slot_iff hs).mpr h
        rw [ite_eq_right h]
        have hg : grow (fun Z => safe n c Z (0::Z)) (Z++[i]) R = [] := by
          cases R <;> rw [grow,ite_eq_right hf]
        rw [hg,List.append_nil]
        have bigger : ∀ (s : ℕ) (L : List ℕ), L.length ≤ s → ∀ A,
            orbitTree n c (s+1) A L = orbitTree n c s A L := by
          intro s
          induction s with
          | zero =>
            intro L hL A
            have : L = [] := by simpa using hL
            subst L; rfl
          | succ s ih' =>
            intro L hL A
            cases L with
            | nil => rfl
            | cons b bs =>
              have bs' := Nat.le_of_succ_le_succ hL
              conv_rhs => rw [orbitTree]
              rw [orbitTree,ih' bs bs',ih' _ ((List.length_filter_le _ _).trans bs')]
        rw [bigger _ _ ((List.length_filter_le _ _).trans hl')]
        exact ih R hl' hs

def activeFronts (n c : ℕ) (Z R : List ℕ) :=
  if safe n c Z (0::Z) then orbitTree n c R.length Z (R.filter (slot n c Z)) else []

theorem activeFronts_eq (n c : ℕ) (Z R : List ℕ) : activeFronts n c Z R = fronts n c Z R := by
  unfold activeFronts
  split
  next h => exact orbitTree_eq _ _ le_rfl h
  next h => unfold fronts;cases R <;> rw [grow,ite_eq_right h]

theorem orbitChunk [NeZero n] {G rest : List ℕ} {reps : List (List ℕ)} {vs : List (ℕ × ℕ)}
    (hh : verifySelection n c reps ((activeFronts n c G rest).filter fun Z => decide (3 ≤ Z.length)) vs = true) :
    coveredBy n c reps (fronts n c G rest) := by
  rw [activeFronts_eq] at hh
  exact select_chunk hh

end Shortcut.W8LOW.W8.Cut
end
