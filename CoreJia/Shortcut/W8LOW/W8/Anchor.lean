module
public import Shortcut.W8LOW.W8.Cut

@[expose] public section


/-! A support-independent certificate for a core G and at most r extra classes.
No row may infer absence from non-membership in G. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Shortcut.W8LOW.W8.Cut
open Finset
variable {n c : ℕ}

structure Anchor where
  k : ℕ
  G : List ℕ
  r : ℕ
  D : ℕ
  rows : List (ℕ × Desc)

def stable : Desc → Bool
  | .bo _ => false
  | _ => true

theorem liftRow {k : ℕ} {G A Z : List ℕ} (hs : G ⊆ A)
    (d : Desc) (hd : stable d = true) (F : Form)
    (hf : rowForm n c k G Z d = some F) : rowForm n c k A Z d = some F := by
  cases d
  case bo => contradiction
  all_goals try exact hf
  all_goals
    simp only [rowForm] at hf ⊢
    split at hf
    · rename_i hg
      rw [ite_eq_left]
      · exact hf
      · simp only [List.subset_def] at hs
        grind
    · contradiction

theorem liftRows {k : ℕ} {G A Z : List ℕ} (hs : G ⊆ A)
    (R : List (ℕ × Desc)) (hr : ∀ e ∈ R, stable e.2 = true)
    (F : Form) (hf : scaledRows n c ⟨k,G,Z,0,R⟩ = some F) :
    scaledRows n c ⟨k,A,Z,0,R⟩ = some F := by
  unfold scaledRows at *
  induction R generalizing F with
  | nil => exact hf
  | cons d ds ih =>
    simp only [List.foldr_cons] at hf ⊢
    split at hf
    · rename_i f g he hg
      rw [liftRow hs _ (hr d List.mem_cons_self) _ he, ih (fun e h => hr e (List.mem_cons_of_mem _ h)) g hg]
      exact hf
    · contradiction

def target (n : ℕ) (a : Anchor) : Form :=
  Form.smul 4 (goalForm n a.G) ++ [(-(a.r : ℤ),.x),(2*a.r,.one)]

def validate (n c : ℕ) (Z : List ℕ) (a : Anchor) : Bool :=
  decide (0 < a.D ∧ a.G.Nodup ∧ (∀ i ∈ a.G, i < n) ∧ (∀ i ∈ Z, i < n) ∧
    Z ⊆ a.G ∧ 0 ∈ a.G ∧ ∀ e ∈ a.rows, stable e.2 = true) &&
  match scaledRows n c ⟨a.k,a.G,Z,0,a.rows⟩ with
  | none => false
  | some F => (combine (Form.smul 4 F ++ Form.smul (-(a.D : ℤ)) (target n a))).all fun t => decide (0 ≤ t.1)

def accepts (n : ℕ) (p : ℕ × List ℕ) (a : Anchor) :=
  decide (p.1 = a.k ∧ a.G ⊆ p.2 ∧ p.2.length ≤ a.G.length + a.r ∧ ∀ i ∈ p.2, i < n)

theorem finSub {G A : List ℕ} (hs : G ⊆ A) : toFin n G ⊆ toFin n A := by
  intro i hi
  simp only [toFin,List.mem_toFinset,List.mem_map] at hi ⊢
  obtain ⟨j,hj,rfl⟩ := hi
  exact ⟨j,hs hj,rfl⟩

variable [NeZero n]
theorem anchor_win {Z : List ℕ} {a : Anchor} {p : ℕ × List ℕ}
    (hv : validate n c Z a = true) (ha : accepts n p a = true) :
    Win n c p.1 p.2 Z := by
  simp only [accepts,decide_eq_true_eq] at ha
  obtain ⟨hk,hs,hl,hA⟩ := ha
  rw [hk]
  intro h x B w u f H
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hd,hnd,hG,hZ,hzg,hz,hr⟩,hc⟩ := hv
  split at hc
  · contradiction
  rename_i F hF
  have h1 := scaled_sound hA hZ H a.rows F (liftRows hs a.rows hr F hF)
  have h2 := evalF_nonneg (val h x B w u f) (val_nonneg H.h_nn H.x_nn H.B_nn H.w_nn H.u_nn H.f_nn) _
    (fun t ht => by simpa using List.all_eq_true.mp hc t ht)
  rw [evalF_combine,evalF_append,evalF_smul,evalF_smul,target,evalF_append,evalF_smul,evalF_goal hG hnd] at h2
  simp only [evalF_cons,evalF_nil,val] at h2
  push_cast at h2
  have hd' : (0:ℝ) < a.D := by exact_mod_cast hd
  have core : 4 * ((∑ i ∈ toFin n a.G, f i) - n*B) + a.r*(2-x) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hd'
    nlinarith only [h1,h2]
  have sub : toFin n a.G ⊆ toFin n p.2 := finSub hs
  have h0 : (0:ZMod n) ∈ toFin n a.G := by simpa using (mem_toFin_iff hG (hG 0 hz)).2 hz
  have hu := H.f1 0 (sub h0)
  simp [bv] at hu
  have hn : 0 ≤ 2-x := by linarith [H.f_nn 0]
  let T := toFin n p.2 \ toFin n a.G
  have ht : T.card ≤ a.r := by
    unfold T
    rw [Finset.card_sdiff_of_subset sub,← len hnd hG]
    have he : (toFin n p.2).card ≤ p.2.length := by
      unfold toFin
      exact (List.toFinset_card_le _).trans (by simp)
    omega
  have payT : ∑ i ∈ T, 4*f i ≤ ∑ _i ∈ T, (2-x) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hi,hnG⟩ := Finset.mem_sdiff.mp hi
    have hi0 : i ≠ 0 := by rintro rfl; exact hnG h0
    have hiZ : i ∉ toFin n Z := fun h => hnG (finSub hzg h)
    have hb := H.f2 i hi
    simp [bv,hi0,hiZ] at hb
    linarith [H.ba i hi hi0]
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at payT
  have hp := payT.trans (mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ a.r by exact_mod_cast ht) hn)
  have he : ∑ i ∈ T, f i + ∑ i ∈ toFin n a.G, f i = ∑ i ∈ toFin n p.2, f i :=
    Finset.sum_sdiff sub
  linarith only [core,hp,he]

def route (n : ℕ) (ws : List Anchor) : List (ℕ × List ℕ) → List ℕ → Bool
  | [],[] => true
  | p::ps,i::ids => (match ws[i]? with
    | none => false
    | some a => accepts n p a) && route n ws ps ids
  | _,_ => false

theorem route_win {Z : List ℕ} {ws : List Anchor} (hv : ∀ a ∈ ws, validate n c Z a = true) :
    ∀ ps ids, route n ws ps ids = true → ∀ p ∈ ps, Win n c p.1 p.2 Z
  | [],_,_,_,h => by contradiction
  | _::_,[],h,_,_ => by simp [route] at h
  | p::ps,i::ids,h,q,hq => by
    rw [route,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨ha,_⟩ := h
      split at ha
      · contradiction
      · rename_i a e
        exact anchor_win (hv a (List.mem_of_getElem? e)) ha
    · exact route_win hv ps ids h.2 q hq

theorem anchored {ws : List Anchor} {ids Z G rest : List ℕ}
    (hc : ws.all (validate n c Z) && route n ws (items n c Z (extensions n c Z G rest)) ids) :
    paid n c Z (grow (safe n c Z) G rest) := by
  rw [Bool.and_eq_true,List.all_eq_true,extensions_eq] at hc
  exact route_win hc.1 _ _ hc.2
end Shortcut.W8LOW.W8.Cut


set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Shortcut.W8LOW.W8.Cut
variable {n c : ℕ} {Z G rest A : List ℕ}
abbrev Quad := ℕ × ℕ × ℕ × ℕ

/-- A surviving triple of nonzero support classes forbids the entire upper interval
of supports. Its last class is uniquely determined by the first four entries. -/
def blocks (n c : ℕ) (Z A : List ℕ) (q : Quad) : Bool :=
  let (z,t,i,j) := q
  let r := (c+4*n-(z+t+i+j))%n
  Z.contains z && Z.contains t && i != 0 && j != 0 && r != 0 &&
    A.contains i && A.contains j && A.contains r

theorem blocks_sound (hz : ∀ i ∈ Z, i < n) (ha : ∀ i ∈ A, i < n)
    (qs : List Quad) (e : qs.any (blocks n c Z A) = true) : viol5 n c Z A = true := by
  have hn : findViol5 n c Z A ≠ none := by
    intro h
    simp only [findViol5,List.findSome?_eq_none_iff] at h
    obtain ⟨⟨z,t,i,j⟩,_,hw⟩ := List.any_eq_true.mp e
    simp only [blocks,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hi⟩,hj⟩,hr⟩,ai⟩,aj⟩,ar⟩ := hw
    specialize h z hz t ht i (List.mem_filter.mpr ⟨ai,bne_iff_ne.mpr hi⟩)
      j (List.mem_filter.mpr ⟨aj,bne_iff_ne.mpr hj⟩)
    simp [ar,hr] at h
  unfold viol5
  cases h : findViol5 n c Z A with
  | none => contradiction
  | some v =>
    unfold findViol5 at h
    obtain ⟨z,hz',h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨t,ht,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨i,hi,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨j,hj,h⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at h
    split at h
    · rename_i hr
      have ai := List.mem_of_mem_filter hi
      have aj := List.mem_of_mem_filter hj
      have ar := List.mem_of_mem_filter (List.contains_iff_mem.mp hr)
      cases Option.some.inj h
      apply decide_eq_true
      refine ⟨hz',ht,ai,aj,ar,?_⟩
      rw [Nat.add_mod_mod,Nat.add_sub_of_le (by
        have := hz z hz'; have := hz t ht; have := ha i ai; have := ha j aj
        omega),Nat.add_mul_mod_self_right]
    · contradiction

def quickItems (n c : ℕ) (Z : List ℕ) (qs : List Quad) (xs : List (List ℕ)) :=
  xs.flatMap fun A => ([4,5].filter (fun k =>
    decide (2 * n / (k + 3) ≤ A.length) && gcdList n A == 1 &&
      !(k == 5 && A.all (· < n) && qs.any (blocks n c Z A)))).map fun k => (k,A)

theorem quick_lift (hz : ∀ i ∈ Z, i < n) (qs : List Quad) (xs : List (List ℕ)) :
    items n c Z xs ⊆ quickItems n c Z qs xs := by
  intro p hp
  obtain ⟨A,hA,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hm,hc⟩ := List.mem_filter.mp hk
  simp only [condOK,Bool.and_eq_true,Bool.not_eq_true'] at hc
  refine List.mem_flatMap.mpr ⟨A,hA,List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨hm,?_⟩,rfl⟩⟩
  simp only [Bool.and_eq_true,Bool.not_eq_true']
  refine ⟨hc.1,?_⟩
  by_contra e
  simp only [Bool.not_eq_false,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at e
  have hb := blocks_sound hz e.1.2 qs e.2
  have h0 := hc.2
  rw [e.1.1,hb] at h0; contradiction

theorem quickAnchor [NeZero n] {ws : List Anchor} {ids : List ℕ} {qs : List Quad}
    (hc : Z.all (· < n) && ws.all (validate n c Z) &&
      route n ws (quickItems n c Z qs (extensions n c Z G rest)) ids) :
    paid n c Z (grow (safe n c Z) G rest) := by
  rw [Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true,List.all_eq_true,extensions_eq] at hc
  intro p hp
  exact route_win hc.1.2 _ _ hc.2 p (quick_lift (fun i hi => of_decide_eq_true (hc.1.1 i hi)) qs _ hp)
end Shortcut.W8LOW.W8.Cut
