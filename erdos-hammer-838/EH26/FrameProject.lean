module

public import EH26.FrameLift

/-! Simultaneously project or reorder arbitrary sublists of a lifted
pair. The witness is one and the same integer row for both evaluations. -/

@[expose] public section
namespace EH26.Frame.Linear
open Lean.Grind Std
variable {G M : Type} [IntModule G] [IntModule M]

def Project (xs : List G) (ys : List M) (a : List G) (b : List M) : Prop :=
  a.length = b.length ∧ ∀ p, ∃ q, dot q xs = dot p a ∧ dot q ys = dot p b

theorem append_dot (p : Row) (a b : List G) :
    dot p (a ++ b) = dot (p.take a.length) a + dot (p.drop a.length) b := by
  induction a generalizing p with
  | nil => simp [empty,AddCommMonoid.zero_add]
  | cons x a ih =>
    cases p with
    | nil => simp [dot,AddCommMonoid.zero_add]
    | cons i p =>
      simp only [List.cons_append,List.length_cons,List.take_succ_cons,List.drop_succ_cons,dot,ih,
        AddCommMonoid.add_assoc]

theorem head_dot (p : Row) (a b : List G) :
    dot (p.take a.length) (a ++ b) = dot p a := by
  induction a generalizing p with
  | nil => simp [dot,empty]
  | cons x a ih =>
    cases p with
    | nil => rfl
    | cons i p => simp only [List.length_cons,List.take_succ_cons,List.cons_append,dot,ih]

theorem tail_dot (p : Row) (a b : List G) :
    dot (List.replicate a.length 0 ++ p) (a ++ b) = dot p b := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,List.cons_append,dot,
      IntModule.zero_zsmul,AddCommMonoid.zero_add,ih]

namespace Project
variable {xs a c : List G} {ys b d : List M}

theorem head (e : a.length = b.length) : Project (a ++ c) (b ++ d) a b :=
  ⟨e,fun p => ⟨p.take a.length,head_dot _ _ _,by rw [e,head_dot]⟩⟩

theorem tail (e : a.length = b.length) (f : c.length = d.length) :
    Project (a ++ c) (b ++ d) c d :=
  ⟨f,fun p => ⟨List.replicate a.length 0 ++ p,tail_dot _ _ _,by rw [e,tail_dot]⟩⟩

theorem trans (h : Project xs ys a b) (k : Project a b c d) : Project xs ys c d := by
  refine ⟨k.1,fun p => ?_⟩
  obtain ⟨q,qa,qb⟩ := k.2 p
  obtain ⟨r,rx,ry⟩ := h.2 q
  exact ⟨r,rx.trans qa,ry.trans qb⟩

theorem append (h : Project xs ys a b) (k : Project xs ys c d) :
    Project xs ys (a ++ c) (b ++ d) := by
  refine ⟨by simp [h.1,k.1],fun p => ?_⟩
  obtain ⟨q,qa,qb⟩ := h.2 (p.take a.length)
  obtain ⟨r,rc,rd⟩ := k.2 (p.drop a.length)
  exact ⟨sum q r,by rw [dot_sum,qa,rc,append_dot],by rw [dot_sum,qb,rd,h.1,append_dot]⟩

theorem same [LT G] [LT M] (h : Project xs ys a b) (e : cone xs = cone ys) :
    cone a = cone b := by
  funext p
  obtain ⟨q,qa,qb⟩ := h.2 p
  unfold cone
  rw [← qa,← qb]
  exact congrFun e q

end Project
end EH26.Frame.Linear
