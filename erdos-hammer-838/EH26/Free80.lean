module

public import EH26.Solve80
public import EH26.TrajectoryTypes

@[expose] public section
noncomputable section
namespace EH26.Frame.Free80
open scoped Classical
open Std Lean.Grind Linear EH26.Trajectory
variable {C ι G : Type} [IntModule G]

/-! ### Canonical neighbors of finitely many points -/

section near
variable {c : Index → C}

theorem step {x y z : Index} (h : x < y) (k : y < z) : x < z := Index.trans _ _ _ h k

theorem above (paint : Index.painted c) (x : Index) (xs : List Index) (inc : Increasing (x::xs))
    (a : C) : ∃ y, x < y ∧ c y = a ∧ Increasing (y::xs) := by
  cases xs with
  | nil =>
    obtain ⟨_,y,_,lt,_,e⟩ := paint.2 x a
    exact ⟨y,lt,e,by simp [Increasing]⟩
  | cons z xs =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp inc
    obtain ⟨y,l,r,e⟩ := paint.1 x z (first z List.mem_cons_self) a
    refine ⟨y,l,e,List.pairwise_cons.mpr ⟨fun u hu => ?_,rest⟩⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact r
    exact step r ((List.pairwise_cons.mp rest).1 u hu)

/-- A point with one neighbor on each side. -/
structure Near where
  lo : Index
  mid : Index
  hi : Index

def Near.all (t : Near) : List Index := [t.lo,t.mid,t.hi]

/-- Finitely many points have disjoint neighborhoods with a canonical point
of the same record on each side. -/
theorem nears (paint : Index.painted c) (κ : C → C) (x : Index) (xs : List Index)
    (inc : Increasing (x::xs)) :
    ∃ ts : List Near, ts.map Near.mid = xs ∧ Increasing (x::ts.flatMap Near.all) ∧
      ∀ t ∈ ts, c t.lo = κ (c t.mid) ∧ c t.hi = κ (c t.mid) := by
  induction xs generalizing x with
  | nil => exact ⟨[],rfl,by simp [Increasing],by simp⟩
  | cons y ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp inc
    obtain ⟨l,xl,ly,cl⟩ := paint.1 x y (first y List.mem_cons_self) (κ (c y))
    obtain ⟨h,yh,ch,inch⟩ := above paint y ys rest (κ (c y))
    obtain ⟨ts,mid,up,col⟩ := ih h inch
    refine ⟨⟨l,y,h⟩::ts,by rw [List.map_cons,mid],?_,?_⟩
    · have big := (List.pairwise_cons.mp up).1
      have xh := step xl (step ly yh)
      have lh := step ly yh
      change Increasing (x::l::y::h::ts.flatMap Near.all)
      refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,up⟩⟩⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact xl
        rcases List.mem_cons.mp hu with rfl | hu
        · exact step xl ly
        rcases List.mem_cons.mp hu with rfl | hu
        · exact xh
        exact step xh (big u hu)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ly
        rcases List.mem_cons.mp hu with rfl | hu
        · exact lh
        exact step lh (big u hu)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact yh
        exact step yh (big u hu)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨cl,ch⟩
      exact col t ht

theorem near (paint : Index.painted c) (κ : C → C) (xs : List Index) (inc : Increasing xs) :
    ∃ ts : List Near, ts.map Near.mid = xs ∧ Increasing (ts.flatMap Near.all) ∧
      ∀ t ∈ ts, c t.lo = κ (c t.mid) ∧ c t.hi = κ (c t.mid) := by
  cases xs with
  | nil => exact ⟨[],rfl,by simp [Increasing],by simp⟩
  | cons y ys =>
    obtain ⟨x,_,lt,_,_⟩ := paint.2 y (c y)
    have low : Increasing (x::y::ys) := by
      refine List.pairwise_cons.mpr ⟨fun u hu => ?_,inc⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact lt
      exact step lt ((List.pairwise_cons.mp inc).1 u hu)
    obtain ⟨ts,mid,up,col⟩ := nears paint κ x _ low
    exact ⟨ts,mid,(List.pairwise_cons.mp up).2,col⟩
end near

/-! ### Values which depend on records -/

/-- Two increasing selections with equal records, written as one list of
pairs. -/
structure Moves (c : Index → C) (κ : C → C) (ws : List (Index × Index)) : Prop where
  left : Increasing (ws.map Prod.fst)
  right : Increasing (ws.map Prod.snd)
  same : ∀ w ∈ ws, κ (c w.1) = κ (c w.2)

/-- **Coherence by record.** An integer relation among values on parts of a
selection persists when the selection moves within its records. `dom`
lists the observations made on tuples of each length. -/
def Blind (c : Index → C) (κ : C → C) (dom : Nat → ι → Prop) (val : List Index → ι → G) : Prop :=
  ∀ ws, Moves c κ ws → ∀ ts : List (Int × List (Index × Index) × ι),
    (∀ t ∈ ts, t.2.1.Sublist ws ∧ dom t.2.1.length t.2.2) →
    tot (ts.map fun t => (t.1,val (t.2.1.map Prod.fst) t.2.2)) = 0 →
    tot (ts.map fun t => (t.1,val (t.2.1.map Prod.snd) t.2.2)) = 0

/-- The recipe returns the values on a selection, after clearing its
denominator. The recipe is read at the canonical word. -/
def Hits (c : Index → C) (κ : C → C) (dom : Nat → ι → Prop) (val : List Index → ι → G)
    (row : List C → ι → Threshold) (K : List G) (V : Index → List G) (xs : List Index) : Prop :=
  ∀ t, dom xs.length t →
    (((row (xs.map (κ ∘ c)) t).1+1 : Nat) : Int) • val xs t =
      dot (row (xs.map (κ ∘ c)) t).2 (K ++ xs.flatMap V)

variable (c : Index → C) (κ : C → C) (dom : Nat → ι → Prop) (val : List Index → ι → G)
  (row : List C → ι → Threshold) (K : List G)

/-- The part of a row sum outside the block of n entries after K and P. -/
def outer (n : Nat) (r : Row) (P Q : List G) : G :=
  dot r (K ++ P) + dot (r.drop ((K ++ P).length + n)) Q

theorem dot_block (n : Nat) (r : Row) (P X Q : List G) (len : X.length = n) :
    dot r (K ++ (P ++ (X ++ Q))) = outer K n r P Q + dot (r.drop (K ++ P).length) X := by
  subst n
  rw [← List.append_assoc,dot_append r (K ++ P),dot_append _ X,List.drop_drop,outer]
  grind

section flat
variable {V : Index → List G} {n : Nat} (size : ∀ i, (V i).length = n)
include size

omit [IntModule G] in
theorem flat_length (xs : List Index) : (xs.flatMap V).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,size,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
end flat

/-- One replaced point: the parts of the selection before and after it are
canonical. -/
structure Item (ι : Type) where
  left : List Index
  right : List Index
  term : ι

/-- The parts of the tuple around the free point are canonical. -/
def Around (x : Index) (d : Item ι) : Prop :=
  Increasing (d.left ++ x::d.right) ∧ dom (d.left ++ x::d.right).length d.term ∧
    (∀ i ∈ d.left, κ (c i) = c i) ∧ ∀ i ∈ d.right, κ (c i) = c i

def Item.word (x : Index) (d : Item ι) := (d.left ++ x::d.right).map (κ ∘ c)

/-- The equation for the column at x which such a tuple requires. -/
def eqn (n : Nat) (U : Index → List G) (x : Index) (d : Item ι) : Row × G :=
  let r := row (d.word c κ x) d.term
  (r.2.drop (K ++ d.left.flatMap U).length,
    ((r.1+1 : Nat) : Int) • val (d.left ++ x::d.right) d.term -
      outer K n r.2 (d.left.flatMap U) (d.right.flatMap U))

theorem images {X Y : Type} (q : X → Prop) (f : X → Y) (ts : List (Int × Y))
    (h : ∀ t ∈ ts, ∃ x, q x ∧ t.2 = f x) :
    ∃ ds : List (Int × X), (∀ d ∈ ds, q d.2) ∧ ts = ds.map fun d => (d.1,f d.2) := by
  induction ts with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons t ts ih =>
    obtain ⟨ds,ok,rfl⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨x,qx,e⟩ := h t List.mem_cons_self
    refine ⟨(t.1,x)::ds,?_,by rw [List.map_cons,← e]⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact qx
    exact ok d hd

theorem tot_neg {X : Type} (ds : List X) (m : X → Int) (f : X → G) :
    tot (ds.map fun d => (m d,-f d)) = -tot (ds.map fun d => (m d,f d)) := by
  induction ds with
  | nil => simp only [List.map_nil,tot]; grind
  | cons d ds ih => simp only [List.map_cons,tot,ih,IntModule.zsmul_neg]; grind

theorem tot_pairs {X Y : Type} (ds : List X) (m n : X → Int) (a b : X → Y) (g : Y → G) :
    tot ((ds.flatMap fun d => [(m d * n d,a d),(-(m d * n d),b d)]).map fun u => (u.1,g u.2)) =
      tot (ds.map fun d => (m d,n d • g (a d))) - tot (ds.map fun d => (m d,n d • g (b d))) := by
  induction ds with
  | nil => simp only [List.flatMap_nil,List.map_nil,tot]; grind
  | cons d ds ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,tot_append,tot,ih,
      IntModule.neg_zsmul,IntModule.mul_zsmul]
    grind

variable {c κ dom val row K}
variable (paint : Index.painted c) (idem : ∀ b, κ (κ b) = κ b)
  {U : Index → List G} {n : Nat} (size : ∀ i, (U i).length = n)
  (exact : ∀ xs, Increasing xs → (∀ i ∈ xs, κ (c i) = c i) → Hits c κ dom val row K U xs)
  (blind : Blind c κ dom val)

omit [IntModule G] in
theorem split_flat (W : Index → List G) (ps : List Index) (x : Index) (qs : List Index) :
    (ps ++ x::qs).flatMap W = ps.flatMap W ++ (W x ++ qs.flatMap W) := by
  rw [List.flatMap_append,List.flatMap_cons]

include size exact in
/-- At a canonical point the packet column solves the equation. -/
theorem canonical_eqn (x : Index) (can : κ (c x) = c x) (d : Item ι) (ok : Around c κ dom x d) :
    dot (eqn c κ val row K n U x d).1 (U x) = (eqn c κ val row K n U x d).2 := by
  have hit := exact _ ok.1 (by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact ok.2.2.1 i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact can
    exact ok.2.2.2 i hi) d.term ok.2.1
  rw [split_flat,dot_block K n _ _ _ _ (size x)] at hit
  simp only [eqn,Item.word]
  rw [hit]
  grind

include paint idem size exact blind in
/-- The equations at one point have no contradiction. -/
theorem consistent (x : Index) (ts : List (Int × Row × G))
    (all : ∀ t ∈ ts, ∃ d, Around c κ dom x d ∧ t.2 = eqn c κ val row K n U x d)
    (zero : ∀ j < n, mix ts j = 0) : summed ts = 0 := by
  obtain ⟨ds,ok,rfl⟩ := images (Around c κ dom x) (eqn c κ val row K n U x) ts all
  -- one increasing list contains every point used by the equations
  obtain ⟨ys,iy,mem⟩ := sorted (ds.flatMap fun d => d.2.left ++ d.2.right)
  let L := ys.filter fun y => decide (y < x)
  let H := ys.filter fun y => decide (x < y)
  have inc : Increasing (L ++ x::H) := by
    refine List.pairwise_append.mpr ⟨iy.filter _,List.pairwise_cons.mpr ⟨fun y hy =>
      _root_.of_decide_eq_true (List.mem_filter.mp hy).2,iy.filter _⟩,?_⟩
    intro y hy z hz
    have yx : y < x := _root_.of_decide_eq_true (List.mem_filter.mp hy).2
    rcases List.mem_cons.mp hz with rfl | hz
    · exact yx
    exact step yx (_root_.of_decide_eq_true (List.mem_filter.mp hz).2)
  obtain ⟨as,mid,up,col⟩ := near paint κ _ inc
  obtain ⟨ls,rs,rfl,el,er⟩ := List.map_eq_append_iff.mp mid
  obtain ⟨t,hs,rfl,rfl,eh⟩ := List.map_eq_cons_iff.mp er
  obtain ⟨cl,ch⟩ := col t (by simp)
  let same := fun i : Index => (i,i)
  let ws := L.map same ++ (t.lo,t.mid)::(t.hi,t.hi)::H.map same
  have mids (ts : List Near) : (ts.map Near.mid).Sublist (ts.flatMap Near.all) := by
    induction ts with
    | nil => exact List.Sublist.refl _
    | cons t ts ih =>
      rw [List.map_cons,List.flatMap_cons]
      exact (show [t.mid].Sublist t.all from (List.Sublist.cons_cons _ (List.nil_sublist _)).cons _).append ih
  have moves : Moves c κ ws := by
    refine ⟨?_,?_,?_⟩
    · refine List.Pairwise.sublist ?_ up
      simp only [ws,same,List.map_append,List.map_cons,List.map_map,Function.comp_def,
        List.flatMap_append,List.flatMap_cons,← el,← eh]
      exact (mids ls).append ((show [t.lo,t.hi].Sublist t.all from
        ((List.Sublist.refl _).cons _).cons_cons _).append (mids hs))
    · refine List.Pairwise.sublist ?_ up
      simp only [ws,same,List.map_append,List.map_cons,List.map_map,Function.comp_def,
        List.flatMap_append,List.flatMap_cons,← el,← eh]
      exact (mids ls).append ((show [t.mid,t.hi].Sublist t.all from
        (List.Sublist.refl _).cons _).append (mids hs))
    · intro w hw
      simp only [ws,same,List.mem_append,List.mem_cons,List.mem_map] at hw
      rcases hw with ⟨_,_,rfl⟩ | rfl | rfl | ⟨_,_,rfl⟩
      · rfl
      · exact (congrArg κ cl).trans (idem _)
      · rfl
      · rfl
  have inside (d) (hd : d ∈ ds) : d.2.left.Sublist L ∧ d.2.right.Sublist H := by
    obtain ⟨inc,_⟩ := ok d hd
    obtain ⟨a,b,m⟩ := List.pairwise_append.mp inc
    obtain ⟨b₁,b₂⟩ := List.pairwise_cons.mp b
    constructor
    · refine embed a (iy.filter _) fun y hy => List.mem_filter.mpr
        ⟨mem (List.mem_flatMap.mpr ⟨d,hd,List.mem_append_left _ hy⟩),
          _root_.decide_eq_true (m y hy _ List.mem_cons_self)⟩
    · refine embed b₂ (iy.filter _) fun y hy => List.mem_filter.mpr
        ⟨mem (List.mem_flatMap.mpr ⟨d,hd,List.mem_append_right _ hy⟩),_root_.decide_eq_true (b₁ y hy)⟩
  -- the same tuples through any point of the same record
  have shift (y : Index) (cy : c y = κ (c t.mid)) (d : Item ι) :
      d.word c κ y = d.word c κ t.mid := by
    simp only [Item.word,List.map_append,List.map_cons,Function.comp_apply,cy,idem]
  let den := fun d : Int × Item ι => (((row (d.2.word c κ t.mid) d.2.term).1+1 : Nat) : Int)
  let out := fun d : Int × Item ι => outer K n (row (d.2.word c κ t.mid) d.2.term).2
    (d.2.left.flatMap U) (d.2.right.flatMap U)
  let seg := fun d : Int × Item ι =>
    (row (d.2.word c κ t.mid) d.2.term).2.drop (K ++ d.2.left.flatMap U).length
  have incs (y : Index) (sub : (L ++ y::H).Sublist ((ls ++ t::hs).flatMap Near.all)) (d) (hd : d ∈ ds) :
      Increasing (d.2.left ++ y::d.2.right) :=
    List.Pairwise.sublist ((inside d hd).1.append ((inside d hd).2.cons_cons _))
      (List.Pairwise.sublist sub up)
  have subl : (L ++ t.lo::H).Sublist ((ls ++ t::hs).flatMap Near.all) := by
    simp only [List.flatMap_append,List.flatMap_cons,← el,← eh]
    exact (mids ls).append ((show [t.lo].Sublist t.all from (List.nil_sublist _).cons_cons _).append (mids hs))
  have subh : (L ++ t.hi::H).Sublist ((ls ++ t::hs).flatMap Near.all) := by
    simp only [List.flatMap_append,List.flatMap_cons,← el,← eh]
    exact (mids ls).append ((show [t.hi].Sublist t.all from
      ((List.Sublist.refl _).cons _).cons _).append (mids hs))
  have canon (y : Index) (cy : c y = κ (c t.mid))
      (sub : (L ++ y::H).Sublist ((ls ++ t::hs).flatMap Near.all)) (d) (hd : d ∈ ds) :
      den d • val (d.2.left ++ y::d.2.right) d.2.term = out d + dot (seg d) (U y) := by
    obtain ⟨_,dm,a,b⟩ := ok d hd
    have k := canonical_eqn size exact y (by rw [cy,idem]) d.2
      ⟨incs y sub d hd,by simpa using dm,a,b⟩
    simp only [eqn,shift y cy] at k
    simp only [den,out,seg,k]
    grind
  -- the total over a canonical point does not depend on the point
  have cancel (y : Index) : tot (ds.map fun d => (d.1,dot (seg d) (U y))) = 0 := by
    have := relation (ds.map fun d => (d.1,seg d)) (U y) (by
      intro j hj
      have := zero j (by rwa [size] at hj)
      simpa only [mix,eqn,List.map_map,Function.comp_def] using this)
    simpa only [List.map_map,Function.comp_def] using this
  have total (y : Index) (cy : c y = κ (c t.mid))
      (sub : (L ++ y::H).Sublist ((ls ++ t::hs).flatMap Near.all)) :
      tot (ds.map fun d => (d.1,den d • val (d.2.left ++ y::d.2.right) d.2.term)) =
        tot (ds.map fun d => (d.1,out d)) := by
    have e : (ds.map fun d => (d.1,den d • val (d.2.left ++ y::d.2.right) d.2.term)) =
        ds.map fun d => (d.1,out d + dot (seg d) (U y)) :=
      List.map_congr_left fun d hd => by rw [canon y cy sub d hd]
    rw [e,tot_add ds (·.1),cancel,AddCommMonoid.add_zero]
  -- move the point of the first total to x
  let tests := ds.flatMap fun d : Int × Item ι =>
    [(d.1 * den d,d.2.left.map same ++ (t.lo,t.mid)::d.2.right.map same,d.2.term),
      (-(d.1 * den d),d.2.left.map same ++ (t.hi,t.hi)::d.2.right.map same,d.2.term)]
  have pick (f : Index × Index → Index) (one : ∀ i, f (i,i) = i) :
      tot (tests.map fun u => (u.1,val (u.2.1.map f) u.2.2)) =
        tot (ds.map fun d => (d.1,den d • val (d.2.left ++ f (t.lo,t.mid)::d.2.right) d.2.term)) -
        tot (ds.map fun d => (d.1,den d • val (d.2.left ++ t.hi::d.2.right) d.2.term)) := by
    have h := tot_pairs ds (·.1) den
      (fun d => (d.2.left.map same ++ (t.lo,t.mid)::d.2.right.map same,d.2.term))
      (fun d => (d.2.left.map same ++ (t.hi,t.hi)::d.2.right.map same,d.2.term))
      (fun u => val (u.1.map f) u.2)
    refine h.trans ?_
    simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def,same,one,List.map_id']
  have moved := blind ws moves tests (by
    intro u hu
    obtain ⟨d,hd,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨sl,sr⟩ := inside d hd
    have dm := (ok d hd).2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨(sl.map same).append ((((sr.map same).cons _)).cons_cons _),by simpa using dm⟩
    · exact ⟨(sl.map same).append (((sr.map same).cons_cons _).cons _),by simpa using dm⟩) (by
    rw [pick Prod.fst fun _ => rfl,total _ cl subl,total _ ch subh]
    grind)
  rw [pick Prod.snd fun _ => rfl,total _ ch subh] at moved
  have e : summed (ds.map fun d => (d.1,eqn c κ val row K n U t.mid d.2)) =
      tot (ds.map fun d => (d.1,den d • val (d.2.left ++ t.mid::d.2.right) d.2.term)) -
        tot (ds.map fun d => (d.1,out d)) := by
    have neg := tot_add ds (·.1) (fun d => den d • val (d.2.left ++ t.mid::d.2.right) d.2.term)
      (fun d => -out d)
    have flip := tot_neg ds (·.1) out
    rw [flip,← AddCommGroup.sub_eq_add_neg] at neg
    rw [← neg]
    simp only [summed,List.map_map,Function.comp_def,eqn,den,out,AddCommGroup.sub_eq_add_neg]
  rw [e]
  exact moved

section square
variable {κ : C → C} {c : Index → C}

def Near.move (t : Near) : Index × Index := (t.lo,t.mid)
def Near.keep (t : Near) : Index × Index := (t.hi,t.hi)
def Near.both (t : Near) : List (Index × Index) := [t.move,t.keep]

theorem each {X Y : Type} (f : X → Y) (g : X → List Y) (ts : List X)
    (h : ∀ t, [f t].Sublist (g t)) : (ts.map f).Sublist (ts.flatMap g) := by
  induction ts with
  | nil => exact List.Sublist.refl _
  | cons t ts ih => rw [List.map_cons,List.flatMap_cons]; exact (h t).append ih

theorem thin {X Y : Type} (f g : X → List Y) (ts : List X) (h : ∀ t, (f t).Sublist (g t)) :
    (ts.flatMap f).Sublist (ts.flatMap g) := by
  induction ts with
  | nil => exact List.Sublist.refl _
  | cons t ts ih => rw [List.flatMap_cons,List.flatMap_cons]; exact (h t).append ih

theorem Near.moves (idem : ∀ b, κ (κ b) = κ b) (ts : List Near)
    (up : Increasing (ts.flatMap Near.all))
    (col : ∀ t ∈ ts, c t.lo = κ (c t.mid) ∧ c t.hi = κ (c t.mid)) :
    Moves c κ (ts.flatMap Near.both) := by
  refine ⟨?_,?_,?_⟩
  · refine List.Pairwise.sublist ?_ up
    rw [List.map_flatMap]
    exact thin _ _ ts fun t => ((List.Sublist.refl _).cons _).cons_cons _
  · refine List.Pairwise.sublist ?_ up
    rw [List.map_flatMap]
    exact thin _ _ ts fun t => (List.Sublist.refl _).cons _
  · intro w hw
    obtain ⟨t,ht,hw⟩ := List.mem_flatMap.mp hw
    simp only [Near.both,Near.move,Near.keep,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact (congrArg κ (col t ht).1).trans (idem _)
    · rfl
end square

include paint idem size exact blind in
/-- **Free columns exist.** One list of columns, unchanged at canonical
colors, makes the canonical recipe return every value on every selection. -/
theorem columns (div : Divisible G) (free : Free G) :
    ∃ V : Index → List G, (∀ i, (V i).length = n) ∧ (∀ i, κ (c i) = c i → V i = U i) ∧
      ∀ xs, Increasing xs → Hits c κ dom val row K V xs := by
  have point (x : Index) : ∃ W : List G, W.length = n ∧ (κ (c x) = c x → W = U x) ∧
      ∀ d, Around c κ dom x d →
        dot (eqn c κ val row K n U x d).1 W = (eqn c κ val row K n U x d).2 := by
    by_cases can : κ (c x) = c x
    · exact ⟨U x,size x,fun _ => rfl,fun d ok => canonical_eqn size exact x can d ok⟩
    obtain ⟨W,len,all⟩ := solve div free n
      (fun r h => ∃ d, Around c κ dom x d ∧ (r,h) = eqn c κ val row K n U x d)
      (consistent paint idem size exact blind x)
    exact ⟨W,len,fun k => absurd k can,fun d ok => all _ _ ⟨d,ok,rfl⟩⟩
  obtain ⟨V,hV⟩ := Classical.axiomOfChoice point
  have len (i) : (V i).length = n := (hV i).1
  have old (i) (can : κ (c i) = c i) : V i = U i := (hV i).2.1 can
  have flat (xs : List Index) (can : ∀ i ∈ xs, κ (c i) = c i) : xs.flatMap V = xs.flatMap U := by
    unfold List.flatMap
    exact congrArg List.flatten (List.map_congr_left fun i hi => old i (can i hi))
  refine ⟨V,len,old,?_⟩
  -- replace the last free point by a canonical neighbor
  have main : ∀ m (ps qs : List Index), ps.length = m → (∀ i ∈ qs, κ (c i) = c i) →
      Increasing (ps ++ qs) → Hits c κ dom val row K V (ps ++ qs) := by
    intro m
    induction m with
    | zero =>
      intro ps qs hm can inc
      obtain rfl := List.length_eq_zero_iff.mp hm
      intro t ht
      rw [List.nil_append] at ht ⊢
      rw [flat qs can]
      exact exact qs inc can t ht
    | succ m ih =>
      intro ps' qs hm can inc
      rcases split_last ps' with rfl | ⟨ps,x,rfl⟩
      · simp at hm
      have hm : ps.length = m := by simpa using hm
      rw [List.append_assoc,List.singleton_append] at inc ⊢
      obtain ⟨ts,mid,up,col⟩ := near paint κ _ inc
      obtain ⟨ls,rs,rfl,rfl,er⟩ := List.map_eq_append_iff.mp mid
      obtain ⟨t,hs,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp er
      have moves := Near.moves idem _ up col
      have sub (f g : Near → Index × Index) (hf : ∀ t, [f t].Sublist t.both)
          (hg : ∀ t, [g t].Sublist t.both) :
          (ls.map f ++ g t::hs.map f).Sublist ((ls ++ t::hs).flatMap Near.both) := by
        rw [List.flatMap_append,List.flatMap_cons]
        exact (each f _ ls hf).append ((hg t).append (each f _ hs hf))
      have mv (t : Near) : [t.move].Sublist t.both := (List.nil_sublist _).cons_cons _
      have kp (t : Near) : [t.keep].Sublist t.both := (List.Sublist.refl _).cons _
      intro o ho
      have size' (f g : Near → Index × Index) :
          (ls.map f ++ g t::hs.map f).length = (ls.map Near.mid ++ t.mid::hs.map Near.mid).length := by simp
      have dm (f g : Near → Index × Index) : dom (ls.map f ++ g t::hs.map f).length o := by
        rw [size' f g]; exact ho
      -- all four tuples have the same canonical word, hence the same row
      let w := (ls.map Near.mid ++ t.mid::hs.map Near.mid).map (κ ∘ c)
      have colL (s : Near) (hs' : s ∈ ls) := col s (List.mem_append_left _ hs')
      have colR (s : Near) (hs' : s ∈ hs) := col s (List.mem_append_right _ (List.mem_cons_of_mem _ hs'))
      have colT := col t (List.mem_append_right _ List.mem_cons_self)
      let q := row w o
      let den : Int := ((q.1+1 : Nat) : Int)
      let cut := (K ++ (ls.map Near.mid).flatMap U).length
      have cuts (us : List Index) (W : Index → List G) (sz : ∀ i, (W i).length = n)
          (hu : us.length = ls.length) : (K ++ us.flatMap W).length = cut := by
        simp only [cut,List.length_append,flat_length sz,flat_length size,List.length_map,hu]
      let seg := q.2.drop cut
      -- a canonical exterior around any point with the record of t
      have solved (f : Near → Index) (y : Index)
          (cf : ∀ s, (c s.lo = κ (c s.mid) ∧ c s.hi = κ (c s.mid)) → c (f s) = κ (c s.mid))
          (cy : κ (c y) = κ (c t.mid)) (hi : Increasing (ls.map f ++ y::hs.map f)) :
          den • val (ls.map f ++ y::hs.map f) o =
            outer K n q.2 ((ls.map f).flatMap U) ((hs.map f).flatMap U) + dot seg (V y) := by
        have word : (ls.map f ++ y::hs.map f).map (κ ∘ c) = w := by
          simp only [w,List.map_append,List.map_cons,List.map_map,Function.comp_def,cy]
          congr 1
          · exact List.map_congr_left fun s hs' => by rw [cf s (colL s hs'),idem]
          · exact congrArg _ (List.map_congr_left fun s hs' => by rw [cf s (colR s hs'),idem])
        have k := (hV y).2.2 ⟨ls.map f,hs.map f,o⟩ ⟨hi,by simpa using ho,by
          intro i hi
          obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hi
          rw [cf s (colL s hs'),idem],by
          intro i hi
          obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hi
          rw [cf s (colR s hs'),idem]⟩
        simp only [eqn,Item.word,word] at k
        rw [cuts _ U size (by simp)] at k
        change dot seg (V y) = den • _ - _ at k
        rw [k]
        grind
      have incs (f g : Near → Index × Index) (hf : ∀ t, [f t].Sublist t.both)
          (hg : ∀ t, [g t].Sublist t.both) :
          Increasing ((ls.map f ++ g t::hs.map f).map Prod.fst) ∧
          Increasing ((ls.map f ++ g t::hs.map f).map Prod.snd) :=
        ⟨moves.left.sublist ((sub f g hf hg).map _),moves.right.sublist ((sub f g hf hg).map _)⟩
      -- alternate the free point and its exterior
      let tests : List (Int × List (Index × Index) × ι) :=
        [(den,ls.map Near.move ++ t.move::hs.map Near.move,o),
          (-den,ls.map Near.move ++ t.keep::hs.map Near.move,o),
          (-den,ls.map Near.keep ++ t.move::hs.map Near.keep,o),
          (den,ls.map Near.keep ++ t.keep::hs.map Near.keep,o)]
      have zero := blind _ moves tests (by
        intro u hu
        simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨sub _ _ mv mv,dm _ _⟩
        · exact ⟨sub _ _ mv kp,dm _ _⟩
        · exact ⟨sub _ _ kp mv,dm _ _⟩
        · exact ⟨sub _ _ kp kp,dm _ _⟩) (by
        have a := solved Near.lo t.lo (fun _ h => h.1) (by rw [colT.1,idem])
          (by simpa [Function.comp_def,Near.move] using (incs Near.move Near.move mv mv).1)
        have b := solved Near.lo t.hi (fun _ h => h.1) (by rw [colT.2,idem])
          (by simpa [Function.comp_def,Near.move,Near.keep] using (incs Near.move Near.keep mv kp).1)
        have d := solved Near.hi t.lo (fun _ h => h.2) (by rw [colT.1,idem])
          (by simpa [Function.comp_def,Near.move,Near.keep] using (incs Near.keep Near.move kp mv).1)
        have e := solved Near.hi t.hi (fun _ h => h.2) (by rw [colT.2,idem])
          (by simpa [Function.comp_def,Near.move,Near.keep] using (incs Near.keep Near.keep kp kp).1)
        simp only [tests,List.map_cons,List.map_nil,List.map_append,List.map_map,Function.comp_def,
          Near.move,Near.keep,tot,IntModule.neg_zsmul,a,b,d,e]
        grind)
      have d := solved Near.hi t.mid (fun _ h => h.2) rfl
        (by simpa [Function.comp_def,Near.move,Near.keep] using (incs Near.keep Near.move kp mv).2)
      have e := solved Near.hi t.hi (fun _ h => h.2) (by rw [colT.2,idem])
        (by simpa [Function.comp_def,Near.move,Near.keep] using (incs Near.keep Near.keep kp kp).1)
      have b := ih (ls.map Near.mid) (t.hi::hs.map Near.mid) (by simpa using hm) (by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · rw [colT.2,idem]
          exact can i hi)
        (by simpa [Function.comp_def,Near.move,Near.keep] using (incs Near.move Near.keep mv kp).2)
        o (by simpa using ho)
      have word : (ls.map Near.mid ++ t.hi::hs.map Near.mid).map (κ ∘ c) = w := by
        simp only [w,List.map_append,List.map_cons,Function.comp_apply,colT.2,idem]
      rw [word,split_flat,dot_block K n _ _ _ _ (len _),cuts _ V len (by simp)] at b
      rw [split_flat,dot_block K n _ _ _ _ (len _),cuts _ V len (by simp)]
      simp only [tests,List.map_cons,List.map_nil,List.map_append,List.map_map,Function.comp_def,
        Near.move,Near.keep,tot,IntModule.neg_zsmul,d,e] at zero
      change den • val (ls.map Near.mid ++ t.hi::hs.map Near.mid) o = _ + dot seg _ at b
      change den • val (ls.map Near.mid ++ t.mid::hs.map Near.mid) o = _ + dot seg _
      rw [b] at zero
      grind
  intro xs inc
  have := main xs.length xs [] rfl (by simp) (by simpa using inc)
  simpa using this

end EH26.Frame.Free80
