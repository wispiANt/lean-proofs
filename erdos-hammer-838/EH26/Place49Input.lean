module

public import EH26.Place49Order
public import EH26.Seed48

/-! From a coherent trajectory with a final pass, assemble the raw X,Z
profile in traversal order. The earlier rows are flattened in schedule
order, newest first. Padded entries contribute zero. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Place49
open Std Trajectory Gap45 EH25.SweepOnline EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {A B F : Type} [Lean.Grind.Field F] [LT F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}

def direction (back : Bool) : Index → Index := if back then rev else id

theorem ordered {xs : List Index} (inc : Increasing xs) (back : Bool) :
    Increasing (orient back (xs.map (direction back))) := by
  cases back with
  | false => simpa [orient,direction] using inc
  | true =>
    simp only [orient,if_true,direction,Increasing,List.pairwise_reverse,List.pairwise_map]
    exact inc.imp (fun h => rev_lt _ _ h)

theorem paint (h : Index.painted c) (back : Bool) : Index.painted (c ∘ direction back) := by
  cases back with
  | false => exact h
  | true =>
    constructor
    · intro x y lt b
      obtain ⟨z,u,w,m⟩ := h.1 _ _ (rev_lt x y lt) b
      exact ⟨rev z,by simpa only [rev_twice] using rev_lt _ _ w,
        by simpa only [rev_twice] using rev_lt _ _ u,by simp [direction,rev_twice,m]⟩
    intro x b
    obtain ⟨z,y,u,w,m,n⟩ := h.2 (rev x) b
    exact ⟨rev y,rev z,by simpa only [rev_twice] using rev_lt _ _ w,
      by simpa only [rev_twice] using rev_lt _ _ u,by simp [direction,rev_twice,n],
      by simp [direction,rev_twice,m]⟩

def cells : {A : Type} → Schedule A → List (Nat × Nat)
  | _, .start => []
  | _, .play t r => (List.range r.width).map (fun j => (0,j)) ++
      (cells t).map (fun x => (x.1+1,x.2))

omit [LT F] in
theorem unused (s : Schedule A) (a : Tape F) (h : Typed s a)
    (d j : Nat) (no : (d,j) ∉ cells s) : a d j = 0 := by
  induction s generalizing a d with
  | start => exact h d j
  | play s l ih =>
    cases d with
    | zero =>
      apply h.2
      exact Nat.le_of_not_gt fun k =>
        no (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr k,rfl⟩))
    | succ d =>
      exact ih (tail a) h.1 d fun k =>
        no (List.mem_append_right _ (List.mem_map.mpr ⟨(d,j),k,rfl⟩))

def flat (s : Schedule A) (a : Tape F) (k : Nat) :=
  match (cells s)[k]? with
  | some (d,j) => a (d+1) j
  | none => 0

def input (s : Schedule A) (l : Round A B) (c : Index → B) (v : Index → Tape F) :
    Data B F :=
  ⟨c ∘ direction l.back,l.new,fun i => flat s (v (direction l.back i)),
    fun i => v (direction l.back i) 0,fun _ _ => 0,0,0,fun _ _ => 0,
    fun _ => [],fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩

def flatten (s : Schedule A) : Env Term
  | 0,i,k => match (cells s)[k]? with
    | some (d,j) => .var (d+1) i j
    | none => .int 0
  | 1,i,k => .var 0 i k
  | _,_,_ => .int 0

theorem reads (s : Schedule A) (l : Round A B) (c : Index → B)
    (v : Index → Tape F) (xs : List Index) :
    Subst.Realizes (flatten s) (read ((xs.map (direction l.back)).map v))
      (Seed48.raw (input s l c v) xs) := by
  intro d i k
  match d with
  | 0 =>
    cases t : (cells s)[k]? with
    | some x =>
      obtain ⟨a,b⟩ := x
      cases u : xs[i]? <;>
        simp [Seed48.raw,input,Data.ctx,Data.rows,Trajectory.read,flatten,flat,u,t,Term.eval]
    | none =>
      cases u : xs[i]? <;>
        simp [Seed48.raw,input,Data.ctx,Data.rows,flatten,flat,u,t,Term.eval,Subst.zero]
  | 1 =>
    cases u : xs[i]? <;>
      simp [Seed48.raw,input,Data.ctx,Data.rows,Trajectory.read,flatten,u,Term.eval]
  | 2 | 3 | 4 | 5 | _+6 => exact Subst.zero

theorem coherent (h : Profile (.play s l) T c v) : Seed48.Coherent (input s l c v) := by
  intro xs ys x y e
  have eq : (xs.map (direction l.back)).map c = (ys.map (direction l.back)).map c := by
    rw [List.map_map,List.map_map]
    exact e
  exact (terminal_cut h.coherent (ordered x _) (ordered y _) eq).substitute (flatten s)
    (reads s l c v xs) (reads s l c v ys)

end EH26.Frame.Place49
