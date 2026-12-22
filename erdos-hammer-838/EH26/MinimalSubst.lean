module

public import EH26.MinimalWindow

/-! Replace one free entry by its unique graph over the earlier
entries and the enlarged raw exterior. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Min47
open Std Trajectory Gap45 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cells.Fiber (uniqueTest unique_ok)
variable {C F : Type} [Lean.Grind.Field F] [LT F]

def exterior (r : World C F) (s : Support) (i j : Nat) : F :=
  match i%4 with
  | 0 => r.base (i/4) j
  | 1 => Data.rows r.X s.xs (i/4) j
  | 2 => Data.rows r.X s.zs (i/4) j
  | _ => Data.rows r.Z s.zs (i/4) j

def forward (m : Nat) : Env Term
  | 0,_,j => if j < m then .var 0 0 j else .var 4 0 (j-m)
  | 1,i,j => .var 2 i j
  | 2,i,j => .var 3 i j
  | 3,i,j => match i%4 with
    | 0 => .var 4 (i/4+1) j
    | 1 => .var 5 (i/4) j
    | 2 => .var 6 (i/4) j
    | _ => .var 7 (i/4) j
  | _,_,_ => .int 0

def graphEnv (m : Nat) : Env Term
  | 2,0,j => .var 0 0 (m+j)
  | 2,i+1,j => .var 3 (4*i) j
  | 3,i,j => .var 3 (4*i+1) j
  | 4,i,j => .var 3 (4*i+2) j
  | 5,i,j => .var 3 (4*i+3) j
  | _,_,_ => .int 0

def back (m : Nat) : Env Term
  | 0,i,j => if i = 0 ∧ j < m then .var 1 0 j else .int 0
  | 1,i,j => .var 0 i j
  | 2,i,j => .var 2 i j
  | 3,i,j => .var 3 i j
  | 4,0,j => .var 1 0 (m+j)
  | 4,i+1,j => .var 4 (4*i) j
  | _,_,_ => .int 0

def insert (m : Nat) (g a : Sentence) :=
  Sentence.ex 1 1 (.both (Subst.apply (Subst.lift (graphEnv m)) (uniqueTest g))
    (Subst.apply (back m) a))

def reduce (r : World C F) (s : Support) (t : List Bool) (m : Nat) (g : Sentence) :
    World C F :=
  ⟨r.color ∘ copy t,r.colors,r.X ∘ copy t,r.Z ∘ copy t,exterior r s,
    fun cs => (goalsAt r m cs).map (insert m g)⟩

variable (r : World C F) (v : List F) (y : F) (xs : List F) (p q : Index → Prop)
  (s : Support) (t : List Bool) (g : Sentence) (w : Matrix F 1 v.length)
  (is : List Index) (x : F)

omit [LT F] in
theorem copy_rows (X : Index → Nat → F) (i j : Nat) :
    Data.rows X (is.map (copy t)) i j = Data.rows (X ∘ copy t) is i j := by
  simp only [Data.rows,List.getElem?_map]
  cases is[i]? <;> rfl

theorem forward_ok : Subst.Realizes (forward v.length)
    ((focus r v y xs p q).point s (is.map (copy t)) x w)
    (env (reduce r s t v.length g) (List.ofFn (w 0) ++ xs) is) := by
  intro l i j
  match l with
  | 0 =>
    by_cases h : j < v.length
    · simp [forward,h,Data.point,extend,focus,env,Term.eval,List.getElem?_append_left]
    rw [forward,if_neg h,env,List.getElem?_append_right (by simp; omega),List.length_ofFn]
    rfl
  | 1 => exact copy_rows t is r.X i j
  | 2 => exact copy_rows t is r.Z i j
  | 3 =>
    simp only [forward,env,reduce,exterior]
    split <;> rfl
  | _+4 => exact Subst.zero (F:=F)

theorem graph_ok : Subst.Realizes (graphEnv v.length)
    (env (reduce r s t v.length g) (List.ofFn (w 0) ++ xs) is)
    ((focus r v y xs p q).ctx s []) := by
  intro l i j
  match l with
  | 0 | 1 | _+6 => exact Subst.zero (F:=F)
  | 2 =>
    cases i with
    | zero =>
      rw [graphEnv,Term.eval,env,List.getElem?_append_right (by simp),List.length_ofFn,
        Nat.add_sub_cancel_left]
      rfl
    | succ i =>
      simp only [graphEnv,Term.eval,env,reduce,exterior,show 4*i%4=0 by omega,show 4*i/4=i by omega]
      rfl
  | 3 | 4 | 5 =>
    simp only [graphEnv,Term.eval,env,reduce,exterior, Nat.mul_add_mod_self_left,
      Nat.mul_add_div (by decide : 0 < 4)]
    all_goals simp [focus,Data.ctx]

theorem back_ok : Subst.Realizes (back v.length)
    (Data.withOne x (env (reduce r s t v.length g) (List.ofFn (w 0) ++ xs) is))
    ((focus r v y xs p q).point ⟨[],[]⟩ (is.map (copy t)) x w) := by
  intro l i j
  match l with
  | 0 =>
    by_cases h : i = 0 <;> by_cases k : j < v.length <;>
      simp [back,h,k,Data.point,extend,focus,Data.withOne,Term.eval,env,List.getElem?_append_left]
  | 1 => rfl
  | 2 => exact (copy_rows t is r.X i j).symm
  | 3 => exact (copy_rows t is r.Z i j).symm
  | 4 =>
    cases i with
    | zero =>
      change (List.ofFn (w 0) ++ xs)[v.length+j]?.getD 0 = _
      rw [List.getElem?_append_right (by simp),List.length_ofFn,Nat.add_sub_cancel_left]
      rfl
    | succ i =>
      change exterior r s (4*i) j = _
      rw [exterior,show 4*i%4=0 by omega,show 4*i/4=i by omega]
      rfl
  | 5 | 6 | 7 | _+8 => exact Subst.zero (F:=F)

theorem insert_iff (a : Sentence) :
    (insert v.length g a).holds (ops F)
      (env (reduce r s t v.length g) (List.ofFn (w 0) ++ xs) is) ↔
    ∃ z, Cells.Fiber.Unique g ((focus r v y xs p q).ctx s []) z ∧
      (focus r v y xs p q).Test ⟨[],[]⟩ z (is.map (copy t)) w a := by
  rw [insert,Cells.Fiber.one]
  apply exists_congr
  intro z
  exact and_congr ((Subst.holds (Subst.extend_ok
    (graph_ok r v y xs p q s t g w is) (k:=1) (d:=1) (fun _ _ => z))
    (uniqueTest g)).trans (unique_ok _ _ _))
    (Subst.holds (back_ok r v y xs p q s t g w is z) a)

end EH26.Frame.Min47
