module

public import EH26.Profile50Words

/-! Turn simultaneous agreement into a coherent deterministic round.
A backward round uses physical order for the underlying profile and
traversal order for its projections. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Profile50
open Std Trajectory Gap45 Min47 Cells Place49 Sweep49 Cell48
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open EH25.SweepOnline (orient orient_map)
open Lean.Grind.Preorder (lt_trans)
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] {s : Schedule A}
  {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}


def det (l : Round A B) (width : Nat) : Round A A :=
  ⟨l.old,l.old,l.allA,l.allA,id,id,fun _ => rfl,l.prior l.dummy,l.back,width⟩

def mask (n : Nat) : Env Term := fun d i k =>
  if d = 0 ∧ n < i then .int 0 else .var d i k

theorem mask_ok (ps : List (Tape F)) (a : Tape F) (fs : List (Tape F)) :
    Subst.Realizes (mask ps.length) (read (ps ++ a :: fs)) (read (ps ++ a :: fs.map hide)) := by
  intro d i k
  by_cases h : i < ps.length
  · simp [mask,Trajectory.read,Term.eval,List.getElem?_append_left h,show ¬ps.length < i by omega]
  by_cases e : i = ps.length
  · subst i
    simp [mask,Trajectory.read,Term.eval]
  have u := Nat.le_of_not_lt h
  have m : ps.length < i := by omega
  obtain ⟨q,r⟩ : ∃ q, i - ps.length = q + 1 := ⟨i - ps.length - 1,by omega⟩
  cases d <;> simp only [mask,Trajectory.read,Term.eval,List.getElem?_append_right u,r,
    List.getElem?_cons_succ,List.getElem?_map,m,and_true,↓reduceIte,Nat.succ_ne_zero] <;>
    cases fs[q]? <;> first | rfl | exact Subst.zero

theorem snap {c : Index → A} {v : Index → Tape F}
    (ps : List Index) (a : Index) (fs qs : List Index) (b : Index) (gs : List Index)
    (len : ps.length = qs.length)
    (h : Same (read ((ps ++ a::fs).map v)) (read ((qs ++ b::gs).map v))) :
    Same (snapshot (ps.map (logged c v)) (logged c v a) (fs.map (logged c v)))
      (snapshot (qs.map (logged c v)) (logged c v b) (gs.map (logged c v))) := by
  rw [List.map_append,List.map_append,List.map_cons,List.map_cons] at h
  have eq : (ps.map v).length = (qs.map v).length := by simp [len]
  have m := h.substitute _ (mask_ok _ _ _) (by rw [eq]; exact mask_ok _ _ _)
  simpa [snapshot,List.map_map,Function.comp_def,logged] using m

theorem physical_order {xs : List Index} (inc : Increasing xs) (back : Bool) :
    Increasing ((orient back xs).map (direction back)) := by
  rw [orient_map]
  exact ordered inc back

variable [DecidableEq B] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg} (D : Ready P)

def tape (cs : List Code) := word D cs ∘ direction l.back

theorem coherent (h : Profile (.play s l) T c v)
    {L R : List Index} (k : Legal D L R) (cs : List Code) (valid : ∀ a ∈ cs, Supported D L R a) :
    Profile (.play s (det l cs.length)) (fun _ _ => False) (l.prior ∘ colors D) (tape D cs) := by
  have old := previous D h
  refine ⟨fun i => ⟨old.typed i,?_⟩,fun _ _ _ m => False.elim m,?_⟩
  · intro j hj
    simp [tape,word,push,List.getElem?_eq_none hj]
  intro xs inc G
  constructor
  · rw [List.map_map]
    exact old.coherent xs inc G
  intro ps a fs qs b gs x y _ _ m p _
  rw [← orient_map] at x y
  obtain ⟨us,i,vs,x2,rfl,rfl,rfl⟩ := map_split x
  obtain ⟨ws,j,zs,y2,rfl,rfl,rfl⟩ := map_split y
  have u : us.map (l.prior ∘ colors D) = ws.map (l.prior ∘ colors D) := by
    have r := m.1
    rw [List.map_map,List.map_map] at r
    exact r
  have w : vs.map (l.prior ∘ colors D) = zs.map (l.prior ∘ colors D) := by
    have r := m.2.2
    rw [List.map_map,List.map_map] at r
    exact r
  have n : (l.prior ∘ colors D) i = (l.prior ∘ colors D) j := m.2.1
  apply snap _ _ _ _ _ _ (by simpa using congrArg List.length u) _ p
  have ix := physical_order inc l.back
  have q := simultaneous D h k cs valid
    (ix.sublist (x2.map (direction l.back))) (ix.sublist (y2.map (direction l.back))) (by
      rw [List.map_map,List.map_map]
      change (us ++ i::vs).map (l.prior ∘ colors D) = (ws ++ j::zs).map (l.prior ∘ colors D)
      rw [List.map_append,List.map_append,List.map_cons,List.map_cons,u,w,n])
  rw [List.map_map,List.map_map] at q
  exact q

end EH26.Frame.Profile50
