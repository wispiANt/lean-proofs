module

public import BM.Statement
public import BM.Lift

@[expose] public section

namespace BM.Lift
open EH26.Frame EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni Lean.Grind
variable {d k : Nat} {F : Type} [Lean.Grind.Field F]
attribute [local instance] Lean.Grind.Ring.intCast

theorem entry_slot (ws : List (Word d)) (w : Word d) (m : w ∈ ws) :
    entry ws (slot w ws) = w := by
  induction ws with
  | nil => contradiction
  | cons u us ih =>
    rw [slot]
    split
    · next h => subst u; rfl
    · next h => exact ih ((List.mem_cons.mp m).resolve_left h)

def column (ws : List (Word d)) (x : Vec F d) : Col F (ws.length+1) :=
  fun j => prod (entry ws j) x

theorem constant (ws : List (Word d)) (x : Vec F d) :
    column ws x (Fin.last ws.length) = 1 := by
  simp [column,entry,prod]

abbrev Values (F : Type) (k : Nat) (ws : List (Word d)) :=
  Columns F (fun _ : Fin k => ws.length+1)

def summand (ws : List (Word d)) (a : Piece k d) (y : Values F k ws) :=
  (a.1 : F) * prod (List.finRange k) (fun r => y r (slot (a.2 r) ws))

def rest (ws : List (Word d)) (a : Piece k d) (y : Values F k ws) (r : Fin k) :=
  summand ws a (put y r (fun _ => 1))

def observe (ws : List (Word d)) (p : Poly k d) (y : Values F k ws) :=
  total (expand p) (fun a => summand ws a y)

theorem factor (ws : List (Word d)) (a : Piece k d) (y : Values F k ws)
    (r : Fin k) (z : Col F (ws.length+1)) :
    summand ws a (put y r z) = z (slot (a.2 r) ws) *
      rest ws a y r := by
  let f := fun i => if i = r then z (slot (a.2 r) ws) else 1
  let g := fun i => put y r (fun _ => 1) i (slot (a.2 i) ws)
  have eq : (fun i => put y r z i (slot (a.2 i) ws)) = fun i => f i * g i := by
    funext i
    by_cases h : r = i
    · subst i; simp [f,g,Semiring.mul_one]
    simp [f,g,put_miss _ _ _ h,Ne.symm h,Semiring.one_mul]
  have e : prod (List.finRange k) f = z (slot (a.2 r) ws) := by
    unfold f
    rw [hit _ _ _ rows_distinct,ite_eq_left (by simp [List.finRange])]
  unfold rest summand
  rw [eq,prod_mul,e]
  unfold g
  grind

theorem linear (ws : List (Word d)) (p : Poly k d) :
    Multilinear (observe (F:=F) ws p) := by
  intro y r
  constructor
  · intro a b
    unfold observe
    simp only [factor ws _ y r,Semiring.right_distrib,total_add]
  · intro t a
    unfold observe
    simp only [factor ws _ y r,Semiring.mul_assoc,total_factor]

theorem observe_eval [LT F] (ws : List (Word d)) (p : Poly k d)
    (cover : needed p ⊆ ws) (e : Env F) :
    observe ws p (fun i => column ws (fun j => e 0 i.val j.val)) =
      (p.code (List.finRange k)).eval (ops F) e := by
  rw [← expand_eval,observe]
  suffices ∀ (as : List (Piece k d)), as ⊆ expand p →
      total as (fun a => summand ws a (fun i => column ws (fun j => e 0 i.val j.val))) =
        total as (eval (fun i j => e 0 i.val j.val)) from this _ (List.Subset.refl _)
  intro as
  induction as with
  | nil => intro; rfl
  | cons a as ih =>
    intro sub
    rw [total_cons,total_cons,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
    have mem (i : Fin k) : a.2 i ∈ ws :=
      cover (List.mem_flatMap.mpr ⟨a,sub (.head _),List.mem_map.mpr ⟨i,by simp [List.finRange],rfl⟩⟩)
    simp only [summand,column,entry_slot ws _ (mem _),eval]
end BM.Lift
