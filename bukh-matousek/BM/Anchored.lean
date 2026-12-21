module

public import BM.Linked

@[expose] public section

/-! The order of magnitude of any two anchored increments is invariant
under changing the interior positions while preserving their order. -/
namespace BM.Scale.Homogeneous
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Trajectory
open scoped Classical
variable {G : Type} [IntModule G] [LT G] [LE G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G] {s : Sample G} {d k : Nat} {ts : List Test}
  (h : Homogeneous s d k ts) {l r : Index}
include h

theorem triple {a b c i j z : Index} (ab : a < b) (bc : b < c) (ij : i < j) (jz : j < z)
    (p : Row) : Anchors.Alike (delta s p a b) (delta s p b c) (delta s p i j) (delta s p j z) := by
  have x : Increasing [a,b,c] := by simp [Increasing,ab,bc,Preorder.lt_trans ab bc]
  have y : Increasing [i,j,z] := by simp [Increasing,ij,jz,Preorder.lt_trans ij jz]
  exact (h.gap x y rfl (i:=a) (i':=i) (j:=b) (j':=j) (by simp) (by simp) p).alike
    (h.gap x y rfl (by simp) (by simp) p) (h.uniform _ _ x y rfl)

theorem distance (lr : l < r) (p : Row) (nz : dot p (s.x l) ≠ dot p (s.x r)) :
    Distance (delta s p) := by
  refine ⟨dense_index,?_,?_,?_,?_⟩
  · intro i j ij
    have := h.pair lr ij p
    unfold delta magnitude
    split <;> grind
  · intro i j z ij jz
    have := h.pair ij jz p
    unfold delta magnitude
    split <;> split <;> split <;> grind
  · exact fun _ _ _ ab bc n le _ _ _ ij jz => ((h.triple ab bc ij jz p n).1).mp le
  · exact fun _ _ _ ab bc n le _ _ _ ij jz => ((h.triple ab bc ij jz p n).2).mp le

theorem parallel {i j : Index} (lr : l < r) (ij : i < j) (p q : Row) :
    Anchors.Alike (delta s p l r) (delta s q l r) (delta s p i j) (delta s q i j) := by
  have x : Increasing [l,r] := by simp [Increasing,lr]
  have y : Increasing [i,j] := by simp [Increasing,ij]
  have a (b : Row) := h.gap x y rfl (i:=l) (i':=i) (j:=r) (j':=j) (by simp) (by simp) b
  exact (a p).alike (a q) (h.uniform _ _ x y rfl)

noncomputable def chart {B : Type} (ps : B → Row) (lr : l < r)
    (nz : ∀ b, dot (ps b) (s.x l) ≠ dot (ps b) (s.x r))
    (sep : ∀ b c, b ≠ c → ¬Comparable (delta s (ps b) l r) (delta s (ps c) l r)) :
    Anchors (fun b => delta s (ps b)) :=
  ⟨l,r,lr,dense_index,fun b => h.distance lr _ (nz b),fun b c ne _ _ ij tie =>
    sep b c ne ((h.parallel ij lr _ _).same tie)⟩

variable {B : Type} {ps : B → Row} (H : Anchors (fun b => delta s (ps b)))

theorem link_rep {is js : List Index} (x : Increasing is) (y : Increasing js)
    (len : is.length = js.length) (left : (H.l,H.l) ∈ is.zip js)
    (right : (H.r,H.r) ∈ is.zip js) (b : B) {i j : Index} (pos : (i,j) ∈ is.zip js) :
    Linked (context s is) (context s js) (H.rep b i) (H.rep b j) := by
  by_cases e : Distance.Rising (delta s (ps b))
  · rw [H.left e,H.left e]
    exact h.gap x y len left pos _
  rw [H.right e,H.right e]
  exact h.gap x y len pos right _

theorem two {i j i' j' : Index} (b c : B)
    (hi : H.Inside i) (hj : H.Inside j) (hi' : H.Inside i') (hj' : H.Inside j')
    (ij : i < j) (ij' : i' < j') :
    Anchors.Alike (H.rep b i) (H.rep c j) (H.rep b i') (H.rep c j') := by
  have x : Increasing [H.l,i,j,H.r] := by
    simp [Increasing,H.room,hi.1,hi.2,hj.1,hj.2,ij]
  have y : Increasing [H.l,i',j',H.r] := by
    simp [Increasing,H.room,hi'.1,hi'.2,hj'.1,hj'.2,ij']
  have k := h.link_rep H x y rfl (by simp) (by simp)
  exact (k b (i:=i) (j:=i') (by simp)).alike (k c (by simp)) (h.uniform _ _ x y rfl)

theorem anchored : H.Uniform := by
  intro b c i j i' j' hi hj hi' hj' same
  rcases LinearOrder.trichotomy i j with lt|eq|gt
  · exact h.two H b c hi hj hi' hj' lt (same.1.mp lt)
  · subst j
    have e : i' = j' := ((LinearOrder.trichotomy i' j').resolve_left (mt same.1.mpr (Preorder.lt_irrefl i))).resolve_right (mt same.2.mpr (Preorder.lt_irrefl i))
    subst j'
    have x : Increasing [H.l,i,H.r] := by simp [Increasing,H.room,hi.1,hi.2]
    have y : Increasing [H.l,i',H.r] := by simp [Increasing,H.room,hi'.1,hi'.2]
    have k (a : B) := h.link_rep H x y rfl (by simp) (by simp) a (i:=i) (j:=i') (by simp)
    exact (k b).alike (k c) (h.uniform _ _ x y rfl)
  · exact fun n => (h.two H c b hj hi hj' hi' gt (same.2.mp gt) n).symm

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem link_fixed {is js : List Index} (len : is.length = js.length)
    (left : (l,l) ∈ is.zip js) (right : (r,r) ∈ is.zip js) (t : Test) :
    Linked (context s is) (context s js) (fixed s l r t) (fixed s l r t) := by
  apply Linked.add
  · exact (Project.head (a:=s.y) (b:=s.y) (c:=(is.map s.x).flatten)
      (d:=(js.map s.x).flatten) rfl).2 t.common
  induction t.each with
  | nil => exact Linked.zero _ _
  | cons p rs ih =>
    rw [List.map_cons,List.sum_cons]
    apply Linked.add _ ih
    unfold base
    split
    · exact (h.at_pair len _ _ left).2 p
    exact (h.at_pair len _ _ right).2 p

theorem mixed (t : Test) (b : B) {i j : Index} (hi : H.Inside i) (hj : H.Inside j) :
    Anchors.Alike (H.rep b i) (magnitude (fixed s H.l H.r t))
      (H.rep b j) (magnitude (fixed s H.l H.r t)) := by
  have x : Increasing [H.l,i,H.r] := by simp [Increasing,H.room,hi.1,hi.2]
  have y : Increasing [H.l,j,H.r] := by simp [Increasing,H.room,hj.1,hj.2]
  have e := h.uniform _ _ x y rfl
  exact (h.link_rep H x y rfl (by simp) (by simp) b (i:=i) (j:=j) (by simp)).alike
    ((h.link_fixed (is:=[H.l,i,H.r]) (js:=[H.l,j,H.r]) (l:=H.l) (r:=H.r)
      rfl (by simp) (by simp) t).mag e) e

theorem symbols {A : Type} (cs : A → Test)
    (sep : ∀ a b, a ≠ b → ¬Comparable (magnitude (fixed s H.l H.r (cs a)))
      (magnitude (fixed s H.l H.r (cs b)))) :
    Symbols H (fun a => magnitude (fixed s H.l H.r (cs a))) :=
  ⟨sep,fun a b _ _ i j => h.mixed H (cs a) b i j,h.anchored H⟩
end BM.Scale.Homogeneous
