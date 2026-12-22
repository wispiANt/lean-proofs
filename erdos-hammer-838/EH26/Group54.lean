module

public import EH26.FrameOrder
public import EH26.FrameProject
public import EH26.Group54Sizes

/-! Recover the hypotheses of the anchored symbol order theorem
from linear types of increasing tuples of at most four blocks. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Group54
open Std Lean.Grind Linear
variable {G I A B : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
    [IsLinearOrder G] [OrderedAdd G]
    [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]

/-- Both entries are given by the same row of the respective columns. -/
def Match (X Y : List G) (a b : G) : Prop := ∃ p, dot p X = a ∧ dot p Y = b

variable {X Y U V : List G} {a b c d : G}

section
omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

theorem row (h : Project X Y U V) (p : Row) : Match X Y (dot p U) (dot p V) :=
  h.2 p

theorem Match.add (h : Match X Y a c) (k : Match X Y b d) : Match X Y (a+b) (c+d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨sum p q,dot_sum _ _ _,dot_sum _ _ _⟩

theorem Match.neg (h : Match X Y a c) : Match X Y (-a) (-c) := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨times (-1) p,dot_neg _ _,dot_neg _ _⟩

theorem Match.scale (h : Match X Y a c) (n : Nat) : Match X Y (n • a) (n • c) := by
  obtain ⟨p,rfl,rfl⟩ := h
  refine ⟨times n p,?_,?_⟩ <;> rw [dot_times,IntModule.zsmul_natCast_eq_nsmul]

theorem zero : Match X Y 0 0 := ⟨[],rfl,rfl⟩
end

theorem Match.lt (h : Match X Y a c) (k : Match X Y b d) (e : cone X = cone Y) :
    a < b ↔ c < d := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact comparison e p q

theorem Match.alike (h : Match X Y a c) (k : Match X Y b d) (e : cone X = cone Y) :
    Anchors.Alike a b c d := by
  intro n
  have := (h.scale n).lt k e
  have := (k.scale n).lt h e
  grind

theorem Match.mag (h : Match X Y a c) (e : cone X = cone Y) :
    Match X Y (magnitude a) (magnitude c) := by
  unfold magnitude
  rw [h.lt zero e]
  split
  · exact h.neg
  · exact h

def diff (p : Row) (x y : List G) := dot p y + -(dot p x)
def inc (w : I → List G) (p : Row) (i j : I) := magnitude (diff p (w i) (w j))

variable {C : List G} {w : I → List G} {i j k l r x y z : I}

omit [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem delta (h : Project X Y (w i) (w x)) (k : Project X Y (w j) (w y)) (p : Row)
    (e : cone X = cone Y) : Match X Y (inc w p i j) (inc w p x y) :=
  ((row k p).add (row h p).neg).mag e

structure Homogeneous (C : List G) (w : I → List G) : Prop where
  width : ∀ i j, (w i).length = (w j).length
  same : ∀ u v : List I, u.Pairwise (· < ·) → v.Pairwise (· < ·) →
    u.length = v.length → u.length ≤ 4 → cone (C ++ u.flatMap w) = cone (C ++ v.flatMap w)

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Homogeneous.two (h : Homogeneous C w) (ij : i < j) (xy : x < y) :
    ∃ X Y, cone X = cone Y ∧ Project X Y (w i) (w x) ∧ Project X Y (w j) (w y) := by
  have e := h.same [i,j] [x,y] (by simp [ij]) (by simp [xy]) rfl (by simp)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at e
  have t : Project (C ++ (w i ++ w j)) (C ++ (w x ++ w y)) (w i ++ w j) (w x ++ w y) :=
    Project.tail rfl (by simp [h.width i x,h.width j y])
  exact ⟨_,_,e,t.trans (Project.head (h.width i x)),t.trans (Project.tail (h.width i x) (h.width j y))⟩

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Homogeneous.three (h : Homogeneous C w) (ij : i < j) (jk : j < k)
    (xy : x < y) (yz : y < z) :
    ∃ X Y, cone X = cone Y ∧ Project X Y C C ∧ Project X Y (w i) (w x) ∧
      Project X Y (w j) (w y) ∧ Project X Y (w k) (w z) := by
  have e := h.same [i,j,k] [x,y,z] (by simp [ij,jk,Preorder.lt_trans ij jk])
    (by simp [xy,yz,Preorder.lt_trans xy yz]) rfl (by simp)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at e
  refine ⟨_,_,e,Project.head rfl,?_⟩
  have s : (w j ++ w k).length = (w y ++ w z).length := by simp [h.width j y,h.width k z]
  have t : Project (C ++ (w i ++ (w j ++ w k))) (C ++ (w x ++ (w y ++ w z)))
      (w i ++ (w j ++ w k)) (w x ++ (w y ++ w z)) :=
    Project.tail rfl (by simp only [List.length_append,h.width i x,h.width j y,h.width k z])
  have u := t.trans (Project.tail (h.width i x) s)
  exact ⟨t.trans (Project.head (h.width i x)),u.trans (Project.head (h.width j y)),
    u.trans (Project.tail (h.width j y) (h.width k z))⟩

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem Homogeneous.four (h : Homogeneous C w) (li : l < i) (ij : i < j) (jr : j < r)
    (lx : l < x) (xy : x < y) (yr : y < r) :
    ∃ X Y, cone X = cone Y ∧ Project X Y (w l) (w l) ∧ Project X Y (w i) (w x) ∧
      Project X Y (w j) (w y) ∧ Project X Y (w r) (w r) := by
  have e := h.same [l,i,j,r] [l,x,y,r]
    (by simp [li,ij,jr,Preorder.lt_trans li ij,Preorder.lt_trans ij jr,
      Preorder.lt_trans li (Preorder.lt_trans ij jr)])
    (by simp [lx,xy,yr,Preorder.lt_trans lx xy,Preorder.lt_trans xy yr,Preorder.lt_trans lx (Preorder.lt_trans xy yr)]) rfl (by simp)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at e
  refine ⟨_,_,e,?_⟩
  have s : (w j ++ w r).length = (w y ++ w r).length := by simp [h.width j y]
  have q : (w i ++ (w j ++ w r)).length = (w x ++ (w y ++ w r)).length :=
    by simp only [List.length_append,h.width i x,h.width j y]
  have t : Project (C ++ (w l ++ (w i ++ (w j ++ w r))))
      (C ++ (w l ++ (w x ++ (w y ++ w r))))
      (w l ++ (w i ++ (w j ++ w r))) (w l ++ (w x ++ (w y ++ w r))) :=
    Project.tail rfl (by simp only [List.length_append,h.width i x,h.width j y])
  have u := t.trans (Project.tail rfl q)
  have v := u.trans (Project.tail (h.width i x) s)
  exact ⟨t.trans (Project.head rfl),u.trans (Project.head (h.width i x)),
    v.trans (Project.head (h.width j y)),v.trans (Project.tail (h.width j y) rfl)⟩

theorem Homogeneous.distance (h : Homogeneous C w) (dense : Dense I)
    (lr : l < r) (p : Row) (nz : 0 < inc w p l r) : Distance (inc w p) := by
  have triple : ∀ i j k, i < j → j < k → ∀ x y z, x < y → y < z →
      Anchors.Alike (inc w p i j) (inc w p j k) (inc w p x y) (inc w p y z) := by
    intro i j k ij jk x y z xy yz
    obtain ⟨_,_,e,_,a,b,c⟩ := h.three ij jk xy yz
    exact (delta a b p e).alike (delta b c p e) e
  constructor
  · exact dense
  · intro i j ij
    obtain ⟨_,_,e,a,b⟩ := h.two lr ij
    exact (zero.lt (delta a b p e) e).mp nz
  · intro i j k ij jk
    obtain ⟨_,_,e,a,b⟩ := h.two ij jk
    have s : diff p (w i) (w j) < 0 ↔ diff p (w j) (w k) < 0 :=
      ((row b p).add (row a p).neg).lt zero e
    unfold inc magnitude
    unfold diff at *
    split <;> split <;> split <;> grind
  · intro i j k ij jk n bound x y z xy yz
    exact ((triple i j k ij jk x y z xy yz n).1).mp bound
  · intro i j k ij jk n bound x y z xy yz
    exact ((triple i j k ij jk x y z xy yz n).2).mp bound

def common (C : List G) (w : I → List G) (l r : I) (q : A → Row) (a : A) :=
  magnitude (dot (q a) (C ++ (w l ++ w r)))

variable {p : B → Row}

def anchors (h : Homogeneous C w) (dense : Dense I) (lr : l < r) (p : B → Row)
    (nz : ∀ b, 0 < inc w (p b) l r)
    (gap : ∀ b c, b ≠ c → ¬Comparable (inc w (p b) l r) (inc w (p c) l r)) :
    Anchors (fun b => inc w (p b)) where
  l := l
  r := r
  room := lr
  dense := dense
  dist b := h.distance dense lr (p b) (nz b)
  gaps b c ne i j ij := by
    obtain ⟨_,_,e,a,d⟩ := h.two ij lr
    exact fun t => gap b c ne (((delta a d (p b) e).alike (delta a d (p c) e) e).same t)

variable (H : Anchors (fun b => inc w (p b)))

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem rep_match (e : cone X = cone Y) (L : Project X Y (w H.l) (w H.l))
    (R : Project X Y (w H.r) (w H.r)) (mid : Project X Y (w i) (w j)) (b : B) :
    Match X Y (H.rep b i) (H.rep b j) := by
  by_cases rise : Distance.Rising (inc w (p b))
  · rw [H.left rise,H.left rise]
    exact delta L mid _ e
  · rw [H.right rise,H.right rise]
    exact delta mid R _ e

theorem rep_uniform (h : Homogeneous C w) : H.Uniform := by
  intro b c i j x y hi hj hx hy ord
  rcases LinearOrder.trichotomy i j with ij | ij | ji
  · obtain ⟨_,_,e,L,u,v,R⟩ := h.four hi.1 ij hj.2 hx.1 (ord.1.mp ij) hy.2
    exact (rep_match H e L R u b).alike (rep_match H e L R v c) e
  · subst j
    have eq : x = y := by
      rcases LinearOrder.trichotomy x y with xy | xy | yx
      · exact False.elim (Preorder.lt_irrefl _ (ord.1.mpr xy))
      · exact xy
      · exact False.elim (Preorder.lt_irrefl _ (ord.2.mpr yx))
    subst y
    obtain ⟨_,_,e,_,L,u,R⟩ := h.three hi.1 hi.2 hx.1 hx.2
    exact (rep_match H e L R u b).alike (rep_match H e L R u c) e
  · obtain ⟨_,_,e,L,v,u,R⟩ := h.four hj.1 ji hi.2 hy.1 (ord.2.mp ji) hx.2
    exact (rep_match H e L R u b).alike (rep_match H e L R v c) e

/-- Endpoint checks on the chosen rows suffice for the entire symbol order.
Common rows read the shared column and the two exterior blocks. -/
theorem symbols (h : Homogeneous C w) (dense : Dense I) (lr : l < r)
    (p : B → Row) (q : A → Row) (nz : ∀ b, 0 < inc w (p b) l r)
    (gap : ∀ b c, b ≠ c → ¬Comparable (inc w (p b) l r) (inc w (p c) l r))
    (constants : ∀ a b, a ≠ b → ¬Comparable (common C w l r q a) (common C w l r q b)) :
    Symbols (anchors h dense lr p nz gap) (common C w l r q) := by
  refine ⟨constants,?_,rep_uniform _ h⟩
  intro a b i j hi hj
  obtain ⟨_,_,e,c,L,u,R⟩ := h.three hi.1 hi.2 hj.1 hj.2
  exact (rep_match (anchors h dense lr p nz gap) e L R u b).alike
    ((row (c.append (L.append R)) (q a)).mag e) e

open Erdos838.Group

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem diff_dot (p : Row) (len : X.length = Y.length) :
    dot p (List.zipWith (fun x y => y + -x) X Y) = diff p X Y := by
  unfold diff
  induction p generalizing X Y with
  | nil => simp [dot,AddCommGroup.neg_zero,AddCommMonoid.zero_add]
  | cons m p ih =>
    cases X <;> cases Y <;> simp at len
    · simp [dot,AddCommGroup.neg_zero,AddCommMonoid.zero_add]
    · rw [List.zipWith_cons_cons,dot,dot,dot,IntModule.zsmul_add,IntModule.zsmul_neg,ih len]
      grind

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem transfer_sizes (h : Homogeneous C w) (lr : l < r) (ij : i < j)
    {ps : List Row} (P : Sizes (fun p => inc w p l r) ps) :
    Sizes (fun p => inc w p i j) ps := by
  obtain ⟨_,_,e,a,b⟩ := h.two lr ij
  obtain ⟨_,_,e',a',b'⟩ := h.two ij lr
  constructor
  · exact fun p hp => (zero.lt (delta a b p e) e).mp (P.pos p hp)
  · exact P.different.imp fun {p q} ne t =>
      ne (((delta a' b' p e').alike (delta a' b' q e') e').same t)
  · intro p hp
    obtain ⟨q,hq,t⟩ := P.covers p ((zero.lt (delta a b p e) e).mpr hp)
    exact ⟨q,hq,((delta a b p e).alike (delta a b q e) e).same t⟩

/-- Finite labels for all increment sizes and for all sizes from the
common column together with both anchors. No rows need to be supplied. -/
theorem finite_symbols (h : Homogeneous C w) (dense : Dense I) (lr : l < r) :
    ∃ ps qs : List Row, ps.length ≤ (w l).length ∧
      qs.length ≤ (C ++ (w l ++ w r)).length ∧
      (∀ i j, i < j → Sizes (fun p => inc w p i j) ps) ∧
      Sizes (fun q => magnitude (dot q (C ++ (w l ++ w r)))) qs ∧
      ∃ H : Anchors (fun b => inc w (ps.get b)),
        H.l = l ∧ H.r = r ∧ Symbols H (common C w l r qs.get) := by
  obtain ⟨ps,pn,P⟩ := representatives (List.zipWith (fun x y => y + -x) (w l) (w r))
    (fun p => inc w p l r) (by
      intro p
      refine ⟨p,?_⟩
      rw [diff_dot p (h.width l r)]
      exact ⟨bounded_of_le (le_refl _),bounded_of_le (le_refl _)⟩)
  let v := C ++ (w l ++ w r)
  obtain ⟨qs,qn,Q⟩ := representatives v (fun q => magnitude (dot q v))
    (fun q => ⟨q,bounded_of_le (le_refl _),bounded_of_le (le_refl _)⟩)
  have nz : ∀ b, 0 < inc w (ps.get b) l r := fun b => P.pos _ (List.get_mem _ _)
  refine ⟨ps,qs,?_,qn,fun _ _ ij => transfer_sizes h lr ij P,Q,
    anchors h dense lr ps.get nz P.gap,rfl,rfl,
    symbols h dense lr ps.get qs.get nz P.gap Q.gap⟩
  rw [List.length_zipWith] at pn
  omega

end EH26.Frame.Group54
