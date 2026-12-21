module

public import BM.Scale
public import BM.Compact

@[expose] public section

/-! Finite simultaneous thinning for the group problem. A request tests
two increasing selections of the same length on one signed integer row.
Both selections are also checked against the given system. -/
namespace BM.Scale
open Std Lean.Grind EH26 EH26.Frame.Linear EH26.Trajectory
open scoped Classical
variable {G : Type} [IntModule G] [LT G] {d k : Nat} {ts : List Test}

structure Request where
  a : List Index
  b : List Index
  row : Row

structure Sample (G : Type) where
  y : List G
  x : Index → List G

def Sample.Good (s : Sample G) (ts : List Test) (is : List Index) :=
  Increasing is → ∀ t ∈ ts, is.length = t.each.length → t.ok s.y (is.map s.x)

def Sample.answer (s : Sample G) (is : List Index) (r : Row) :=
  dot r (s.y ++ (is.map s.x).flatten) < 0

def Sample.Meets (s : Sample G) (ts : List Test) (q : Request) :=
  s.Good ts q.a ∧ (Increasing q.a → Increasing q.b → q.a.length = q.b.length →
    (s.answer q.a q.row ↔ s.answer q.b q.row))

omit [IntModule G] [LT G] in
theorem assign {is : List Index} (inc : Increasing is) (xs : List (List G))
    (len : xs.length = is.length) (sizes : ∀ x ∈ xs, x.length = k) (defaultRow : List G)
    (size : defaultRow.length = k) :
    ∃ f : Index → List G, xs = is.map f ∧ ∀ i, (f i).length = k := by
  induction is generalizing xs with
  | nil => exact ⟨fun _ => defaultRow,by simpa using len,fun _ => size⟩
  | cons i is ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp inc
      obtain ⟨f,rfl,s⟩ := ih b xs (by simpa using len)
        (fun y m => sizes y (List.mem_cons_of_mem _ m))
      refine ⟨fun j => if j = i then x else f j,?_,?_⟩
      · rw [List.map_cons,ite_eq_left rfl]
        exact congrArg (x :: ·) (List.map_congr_left fun j m =>
          (ite_eq_right (Preorder.ne_of_gt (a j m))).symm)
      · intro j; dsimp only; split
        · exact sizes _ (.head _)
        exact s j

theorem simultaneous_rows (h : ∀ n, Feasible G d k ts n) (qs : List Request) :
    ∃ s : Sample G, s.y.length = d ∧ (∀ i, (s.x i).length = k) ∧
      ∀ q ∈ qs, s.Meets ts q := by
  obtain ⟨is,inc,cover⟩ := sorted (qs.flatMap fun q => q.a ++ q.b)
  let ar := fun q : Request => q.a.length
  obtain ⟨y,xs,ly,lx,sizes,valid⟩ := h (EH25.SweepOnline.multiNeed 2 ar is.length qs)
  let f := fun (q : Request) (zs : List (List G)) => decide (dot q.row (y ++ zs.flatten) < 0)
  obtain ⟨us,sub,long,mono⟩ := EH25.SweepOnline.all_arities [true,false]
    (by intro b; cases b <;> simp) ar is.length qs f xs (by rw [lx]; exact Nat.le_refl _)
  have l : (us.take is.length).length = is.length := by simp [Nat.min_eq_left long]
  have small := (List.take_sublist is.length us).trans sub
  obtain ⟨z,ez,sz⟩ := assign inc _ l (fun x m => sizes x (small.subset m))
    (List.replicate k 0) (by simp)
  refine ⟨⟨y,z⟩,ly,sz,?_⟩
  intro q mq
  have incl (js : List Index) (u : js ⊆ q.a ++ q.b) (ij : Increasing js) :
      (js.map z).Sublist us := by
    have e := embed ij inc (fun _ m => cover (List.mem_flatMap.mpr ⟨q,mq,u m⟩))
    exact (e.map z).trans (ez ▸ List.take_sublist is.length us)
  have la := incl q.a (List.subset_append_left _ _)
  refine ⟨fun ha t mt len => valid t mt _ ((la ha).trans sub) (by simpa using len),?_⟩
  intro ha hb len
  obtain ⟨c,hc⟩ := mono q mq
  have eq := (hc _ (la ha) (by simp [ar])).trans
    (hc _ (incl q.b (List.subset_append_right _ _) hb) (by simp [ar,len])).symm
  simpa only [f,decide_eq_decide,Sample.answer] using eq
end BM.Scale
