module

public import EH26.Field47Base
public import EH26.WordGap

/-! Expose any one coordinate of a bounded frame program to the
one-coordinate theorem. Free entries are listed last coordinate first. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Min47
open Std Trajectory Gap45 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F]

structure World (C F : Type) where
  color : Index → C
  colors : List C
  X : Index → Nat → F
  Z : Index → Nat → F
  base : Nat → Nat → F
  goals : List C → List Sentence

def env (r : World C F) (vs : List F) (is : List Index) : Env F
  | 0,_,j => vs[j]?.getD 0
  | 1,i,j => Data.rows r.X is i j
  | 2,i,j => Data.rows r.Z is i j
  | 3,i,j => r.base i j
  | _,_,_ => 0

structure Good (r : World C F) (vs : List F) : Prop where
  paint : Index.painted r.color
  full : ∀ c, c ∈ r.colors
  finite : ∃ k, ∀ cs, k < List.length cs → r.goals cs = []
  box : ∀ a ∈ vs, -1 < a ∧ a < 1
  goals : ∀ is, Increasing is → ∀ p ∈ r.goals (is.map r.color), p.holds (ops F) (env r vs is)
  same : ∀ is js, Increasing is → Increasing js → is.map r.color = js.map r.color →
    ∀ p : Sentence, p.holds (ops F) (env r vs is) ↔ p.holds (ops F) (env r vs js)

def readAll (m : Nat) : Env Term
  | 0,_,j => if j < m then .var 0 0 j else if j = m then .var 1 0 0 else .var 4 0 (j-(m+1))
  | 1,i,j => .var 2 i j
  | 2,i,j => .var 3 i j
  | 3,i,j => .var 4 (i+1) j
  | _,_,_ => .int 0

def splitAt (m : Nat) : Env Term
  | 0,i,j => if i = 0 ∧ j < m then .var 0 0 j else .int 0
  | 1,i,j => if i = 0 ∧ j = 0 then .var 0 0 m else .int 0
  | 2,i,j => .var 1 i j
  | 3,i,j => .var 2 i j
  | 4,0,j => .var 0 0 (m+1+j)
  | 4,i+1,j => .var 3 i j
  | _,_,_ => .int 0

def bound (j : Nat) : Sentence :=
  .both (.less (.int (-1)) (.var 0 0 j)) (.less (.var 0 0 j) (.int 1))

def goalsAt (r : World C F) (m : Nat) (cs : List C) :=
  (if cs.isEmpty then Subst.apply (readAll m) (bound m) :: (List.range m).map bound else []) ++
    (r.goals cs).map (Subst.apply (readAll m))

def focus (r : World C F) (v : List F) (y : F) (xs : List F) (p q : Index → Prop) :
    Data C F :=
  ⟨r.color,r.colors,r.X,r.Z,Field47.packFixed r.base xs,y,v.length,
    Word46.vector v rfl,goalsAt r v.length,p,q,fun _ => False,fun _ => False⟩

variable (r : World C F) (v : List F) (y : F) (xs : List F) (p q : Index → Prop)

theorem read_ok (is : List Index) :
    Subst.Realizes (readAll v.length)
      ((focus r v y xs p q).point ⟨[],[]⟩ is y (Word46.vector v rfl))
      (env r (v ++ y::xs) is) := by
  intro l i j
  match l with
  | 0 =>
    by_cases h : j < v.length
    · simp [readAll,h,focus,env,Term.eval,Data.point,extend,Word46.vector,
        List.getElem?_append_left]
    rw [env,List.getElem?_append_right (by omega),readAll,if_neg h]
    by_cases e : j = v.length
    · subst j
      rw [if_pos rfl,Nat.sub_self]
      rfl
    rw [if_neg e,show j-v.length = j-(v.length+1)+1 by omega]
    rfl
  | 1 | 2 | 3 => rfl
  | _+4 => exact Subst.zero (F:=F)

theorem split_ok (is : List Index) :
    Subst.Realizes (splitAt v.length) (env r (v ++ y::xs) is)
      ((focus r v y xs p q).point ⟨[],[]⟩ is y (Word46.vector v rfl)) := by
  intro l i j
  match l with
  | 0 =>
    simp only [splitAt,Data.point,extend,Nat.lt_one_iff]
    by_cases h : i = 0 <;> by_cases t : j < v.length <;>
      simp [h,t,focus,Term.eval,env,List.getElem?_append_left,Word46.vector]
  | 1 =>
    simp only [splitAt,Data.point,extend,Data.withOne,Nat.lt_one_iff]
    by_cases h : i = 0 <;> by_cases t : j = 0 <;>
      simp [h,t,Term.eval,env]
  | 2 | 3 => rfl
  | 4 =>
    cases i with
    | zero =>
      rw [splitAt,Term.eval,env,List.getElem?_append_right (by omega),
        show v.length+1+j-v.length = j+1 by omega]
      rfl
    | succ => rfl
  | 5 | 6 | 7 | _+8 => exact Subst.zero (F:=F)

theorem bounded (g : Good r (v ++ y::xs)) : ∃ k, Word46.Bounded (focus r v y xs p q) k := by
  obtain ⟨k,h⟩ := g.finite
  refine ⟨k,fun cs t => ?_⟩
  change goalsAt r v.length cs = []
  rw [goalsAt,h cs t]
  cases cs <;> simp_all only [List.length_nil,Nat.not_lt_zero,List.isEmpty_cons,
    Bool.false_eq_true,if_false,List.map_nil,List.append_nil]

theorem same (g : Good r (v ++ y::xs)) : (focus r v y xs p q).Indiscernible := by
  intro is js h k e a
  exact (Subst.holds (split_ok r v y xs p q is) a).symm.trans
    ((g.same is js h k e _).trans (Subst.holds (split_ok r v y xs p q js) a))

theorem box_iff (e : Env F) (j : Nat) :
    (bound j).holds (ops F) e ↔ -1 < e 0 0 j ∧ e 0 0 j < 1 := by
  simp only [bound,Sentence.holds,Term.eval,ops,Lean.Grind.Ring.intCast_neg,
    Lean.Grind.Ring.intCast_one]

theorem targets (g : Good r (v ++ y::xs)) (is : List Index) (h : Increasing is) :
    (focus r v y xs p q).Target is y (Word46.vector v rfl) := by
  intro a m
  rcases List.mem_append.mp m with t|t
  · split at t
    · rcases List.mem_cons.mp t with rfl|t
      · apply (Subst.holds (read_ok r v y xs p q is) _).mpr
        rw [box_iff]
        simpa [env] using g.box y (by simp)
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp t
      have lt := List.mem_range.mp hj
      apply (box_iff _ _).mpr
      simpa [Data.point,extend,focus,lt,Word46.vector] using
        g.box v[j] (List.mem_append_left _ (List.getElem_mem lt))
    · contradiction
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp t
  exact (Subst.holds (read_ok r v y xs p q is) u).mpr (g.goals is h u hu)

end EH26.Frame.Min47
