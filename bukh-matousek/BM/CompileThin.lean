module

public import BM.Statement
public import BM.CompileMenu
public import EH25.SweepArity

@[expose] public section

/-! One accepting unary path suffices along unbounded lengths. Thin
positions by the truth values of the finitely many possible paths. -/
namespace BM.Compile
open Lean.Grind Std EH26.Frame.Linear BM.Scale EH25.SweepOnline
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field
open EH26.Valued (Menu)
open BM.Joint

theorem thin {X A : Type} (as : List A) (p : A → X → Prop)
    (xs : List X) (k : Nat) (len : multiNeed 2 (fun _ => 1) (k+1) as ≤ xs.length)
    (h : ∀ x ∈ xs, ∃ a ∈ as, p a x) :
    ∃ ys : List X, ys.Sublist xs ∧ k ≤ ys.length ∧ ∃ a ∈ as, ∀ x ∈ ys, p a x := by
  classical
  let f := fun a (zs : List X) => decide (∀ z ∈ zs, p a z)
  obtain ⟨ys,u,l,mono⟩ := all_arities [true,false] (by intro b; cases b <;> simp)
    (fun _ => 1) (k+1) as f xs len
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (l:=ys) (by intro eq; simp [eq] at l)
  obtain ⟨a,ha,q⟩ := h x (u.subset hx)
  obtain ⟨b,m⟩ := mono a ha
  refine ⟨ys,u,by omega,a,ha,?_⟩
  intro z hz
  have e := (m [z] (List.singleton_sublist.mpr hz) rfl).trans
    (m [x] (List.singleton_sublist.mpr hx) rfl).symm
  simpa [f,q] using e

variable {G : Type} [IntModule G] [LT G]

def tests (k : Nat) (extraTests : Options) : Joint.Tests G :=
  fun m signs y w => (∀ i, (w i).length = k) ∧
    ∃ ps ∈ extraTests signs, ∀ t ∈ ps, t.holds y ((List.finRange m).map w)

variable (n k : Nat) (p : EH26.Valued.Formula) (extra : List Term) (opts : Options)
    (s : Term → Sign)

theorem common_iff (y : List G) (ts : List Term) :
    accepts n s ts y ↔ ∃ gs ∈ paths constSign (common n s ts).menu,
      ∀ a ∈ gs, sgn (dot a.1 (List.replicate (common n s ts).observations.length 0 ++ y)) = a.2 :=
  paths_iff _ _ _

theorem projected_of_branch {m : Nat} {qs : List Test} (hq : qs ∈ branches n p extra opts s)
    (h : Feasible G (p.observations ++ extra).length k qs m) :
    Projected n p extra (tests (G:=G) k opts) s m := by
  obtain ⟨ps,hp,t⟩ := List.mem_flatMap.mp hq
  obtain ⟨gs,hg,t⟩ := List.mem_flatMap.mp t
  obtain ⟨us,hu,rfl⟩ := List.mem_map.mp t
  obtain ⟨y,xs,ly,rfl,width,a⟩ := h
  have e : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem <;> simp
  simp only [combined,List.forall_mem_append,List.forall_mem_map,globalAtom_iff] at a
  refine ⟨y,xs.get,ly,⟨fun i => width _ (List.get_mem ..),ps,hp,?_⟩,?_,?_⟩
  · rw [e]; exact a.1.1
  · exact (common_iff n s y _).mpr ⟨gs,hg,a.1.2⟩
  intro i
  apply (paths_iff _ _ _).mpr
  refine ⟨us,hu,fun z hz => ?_⟩
  have le : p.observations.length ≤ y.length := by simp [ly]
  exact (unaryAtom_iff _ _ _ _ le).mp (a.2 z hz) _ (List.get_mem ..)

theorem branch_of_projected
    (h : Often (Projected n p extra (tests (G:=G) k opts) s)) :
    ∃ qs ∈ branches n p extra opts s,
      Often (Feasible G (p.observations ++ extra).length k qs) := by
  apply (finite_choice _ (fun qs => Feasible G (p.observations ++ extra).length k qs)).mp
  intro m
  let um := paths s p.menu
  obtain ⟨l,large,y,w,ly,⟨width,ps,hp,held⟩,acc,a⟩ :=
    h (multiNeed 2 (fun _ => 1) (m+1) um)
  let xs := (List.finRange l).map w
  let P := fun (us : List Literal) (x : List G) =>
    ∀ z ∈ us, sgn (dot z.1 (y.take p.observations.length ++ x)) = z.2
  have unary : ∀ x ∈ xs, ∃ us ∈ um, P us x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (paths_iff _ _ _).mp (a i)
  obtain ⟨ys,sub,len,us,hu,b⟩ := thin um P xs m (by simpa [xs] using large) unary
  obtain ⟨gs,hg,g⟩ := (common_iff n s y _).mp acc
  refine ⟨ys.length,len,combined n p extra s ps gs us,
    List.mem_flatMap.mpr ⟨ps,hp,List.mem_flatMap.mpr ⟨gs,hg,List.mem_map.mpr ⟨us,hu,rfl⟩⟩⟩,
    y,ys,ly,rfl,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (sub.subset hx)
    exact width i
  simp only [combined,List.forall_mem_append,List.forall_mem_map,globalAtom_iff]
  refine ⟨⟨fun t ht zs z lz => held t ht zs (z.trans sub) lz,g⟩,?_⟩
  intro lit hlit
  have le : p.observations.length ≤ y.length := by simp [ly]
  exact (unaryAtom_iff _ _ _ _ le).mpr fun x hx => b x hx lit hlit

theorem feasible_often (d k : Nat) (ps : List Test) :
    Often (Feasible G d k ps) ↔ ∀ m, Feasible G d k ps m := by
  constructor
  · intro h m
    obtain ⟨l,le,y,xs,ly,rfl,width,a⟩ := h m
    have sub := List.take_sublist m xs
    exact ⟨y,xs.take m,ly,by simp [Nat.min_eq_left le],fun x hx => width x (sub.subset hx),
      fun t ht zs z lz => a t ht zs (z.trans sub) lz⟩
  · exact fun h m => ⟨m,Nat.le_refl m,h m⟩

theorem projected_iff :
    Often (Projected n p extra (tests (G:=G) k opts) s) ↔
      ∃ qs ∈ branches n p extra opts s, ∀ m, Feasible G (p.observations ++ extra).length k qs m := by
  simp only [← feasible_often]
  refine ⟨branch_of_projected n k p extra opts s,?_⟩
  rintro ⟨qs,hq,a⟩ m
  obtain ⟨l,le,h⟩ := a m
  exact ⟨l,le,projected_of_branch n k p extra opts s hq h⟩

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  {v : EH26.Frame.Valuation F G}

theorem generated_iff (h : EH26.Valued.Laws v) :
    Often (WithFields n p extra (tests k opts) v) ↔
      ∃ qs ∈ generated n p extra opts, ∀ m, Feasible G (p.observations ++ extra).length k qs m := by
  rw [unbounded n p extra _ h]
  simp only [projected_iff,generated,List.mem_flatMap]
  constructor
  · rintro ⟨s,hs,qs,hq,m⟩
    exact ⟨qs,⟨s,hs,hq⟩,m⟩
  · rintro ⟨qs,⟨s,hs,hq⟩,m⟩
    exact ⟨s,hs,qs,hq,m⟩
end BM.Compile
