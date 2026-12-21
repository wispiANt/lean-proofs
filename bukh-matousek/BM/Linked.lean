module

public import BM.Anchor

@[expose] public section

/-! Evaluate integer expressions on two tuples using the same row. -/
namespace BM.Scale
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Trajectory
variable {G : Type} [IntModule G]

def Linked (xs ys : List G) (a b : G) := ∃ p, dot p xs = a ∧ dot p ys = b

namespace Linked
variable {xs ys : List G} {a b c d : G}

theorem zero (xs ys : List G) : Linked xs ys 0 0 := ⟨[],rfl,rfl⟩

theorem add (h : Linked xs ys a b) (k : Linked xs ys c d) : Linked xs ys (a+c) (b+d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨Linear.sum p q,dot_sum ..,dot_sum ..⟩

theorem neg (h : Linked xs ys a b) : Linked xs ys (-a) (-b) := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨times (-1) p,dot_neg ..,dot_neg ..⟩

theorem sub (h : Linked xs ys a b) (k : Linked xs ys c d) : Linked xs ys (a-c) (b-d) := by
  simpa only [AddCommGroup.sub_eq_add_neg] using h.add k.neg

theorem scale (h : Linked xs ys a b) (n : Nat) : Linked xs ys (n • a) (n • b) := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨times n p,by rw [dot_times,IntModule.zsmul_natCast_eq_nsmul],
    by rw [dot_times,IntModule.zsmul_natCast_eq_nsmul]⟩

variable [LT G] [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

theorem lt (h : Linked xs ys a b) (k : Linked xs ys c d)
    (e : cone xs = cone ys) : a < c ↔ b < d := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact comparison e p q

theorem mag (h : Linked xs ys a b) (e : cone xs = cone ys) :
    Linked xs ys (magnitude a) (magnitude b) := by
  have eq := h.lt (zero xs ys) e
  unfold magnitude
  by_cases l : a < 0
  · rw [ite_eq_left l,ite_eq_left (eq.mp l)]; exact h.neg
  rw [ite_eq_right l,ite_eq_right (mt eq.mpr l)]; exact h

theorem alike (h : Linked xs ys a b) (k : Linked xs ys c d)
    (e : cone xs = cone ys) : Anchors.Alike a c b d := by
  intro n
  have := (k.scale n).lt h e
  have := (h.scale n).lt k e
  grind
end Linked

def context (s : Sample G) (is : List Index) := s.y ++ (is.map s.x).flatten

namespace Homogeneous
variable [LT G] {s : Sample G} {d k : Nat} {ts : List Test} (h : Homogeneous s d k ts)
include h

theorem lengths (is : List Index) : (is.map s.x).flatten.length = is.length*k := by
  induction is <;> simp_all [h.repeated,Nat.succ_mul,Nat.add_comm]

theorem at_pair {is js : List Index} (len : is.length = js.length) (i j : Index)
    (m : (i,j) ∈ is.zip js) :
    Project (context s is) (context s js) (s.x i) (s.x j) := by
  apply (Project.tail rfl (by rw [h.lengths,h.lengths,len])).trans
  induction is generalizing js with
  | nil => simp at m
  | cons a is ih =>
    cases js with
    | nil => simp at m
    | cons b js =>
      simp only [List.map_cons,List.flatten_cons]
      have e : (s.x a).length = (s.x b).length := by rw [h.repeated,h.repeated]
      simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at m
      rcases m with ⟨rfl,rfl⟩|m
      · exact Project.head e
      have eq := Nat.succ.inj len
      exact (Project.tail e (by rw [h.lengths,h.lengths,eq])).trans (ih eq m)

variable [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem diff {is js : List Index} (l : is.length = js.length)
    {i j i' j' : Index} (a : (i,i') ∈ is.zip js) (b : (j,j') ∈ is.zip js) (p : Row) :
    Linked (context s is) (context s js) (dot p (s.x j) - dot p (s.x i))
      (dot p (s.x j') - dot p (s.x i')) :=
  Linked.sub ((h.at_pair l _ _ b).2 p) ((h.at_pair l _ _ a).2 p)

theorem gap {is js : List Index} (x : Increasing is) (y : Increasing js)
    (l : is.length = js.length) {i j i' j' : Index}
    (a : (i,i') ∈ is.zip js) (b : (j,j') ∈ is.zip js) (p : Row) :
    Linked (context s is) (context s js) (delta s p i j) (delta s p i' j') :=
  (h.diff l a b p).mag (h.uniform _ _ x y l)

theorem pair {i j i' j' : Index} (a : i < j) (b : i' < j') (p : Row) :
    (dot p (s.x i) < dot p (s.x j) ↔ dot p (s.x i') < dot p (s.x j')) ∧
    (dot p (s.x j) < dot p (s.x i) ↔ dot p (s.x j') < dot p (s.x i')) := by
  have e := h.uniform [i,j] [i',j'] (by simp [Increasing,a]) (by simp [Increasing,b]) rfl
  have u : Linked (context s [i,j]) (context s [i',j']) (dot p (s.x i)) (dot p (s.x i')) :=
    (h.at_pair (is:=[i,j]) (js:=[i',j']) rfl i i' (by simp)).2 p
  have v : Linked (context s [i,j]) (context s [i',j']) (dot p (s.x j)) (dot p (s.x j')) :=
    (h.at_pair (is:=[i,j]) (js:=[i',j']) rfl j j' (by simp)).2 p
  exact ⟨u.lt v e,v.lt u e⟩
end Homogeneous
end BM.Scale
