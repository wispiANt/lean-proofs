module

public import EH26.Field47Base
public import EH26.TrajectoryGraph

/-! At a fixed environment, uniquely definable elements form a
closed set. To name an arbitrary root, repeatedly remove the least
remaining real root of the nonzero polynomial. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Field47
open Std Trajectory Cells.Fiber EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F X : Type} [Lean.Grind.Field F] [LT F]

def Defined (e : Env F) (x : F) := ∃ p, Unique p e x

theorem term_def (e : Env F) (t : Term) : Defined e (t.eval (ops F) e) := by
  obtain ⟨p,h⟩ := Graph.term (fun _ : Unit => e) t
  exact ⟨p,h ()⟩

/-- Addition uses the same two scalar substitutions as Graph.mul. -/
theorem graph_add {e : X → Env F} {f g : X → F} (h : Graph e f) (k : Graph e g) :
    Graph e (fun x => f x + g x) := by
  let z : X × F → F := Prod.snd
  let u : X × F → F := fun p => f p.1
  have a := (h.pull (Prod.fst (β:=F))).weaken z
  have b := ((k.pull (Prod.fst (β:=F))).weaken z).weaken u
  obtain ⟨r,w⟩ := b.query (.equal (Graph.var 2) (.add (Graph.var 1) (Graph.var 0)))
  obtain ⟨t,m⟩ := a.query r
  refine ⟨t,fun x y => ?_⟩
  exact (m (x,y)).trans (w (x,y))

theorem Defined.graph {e : Env F} {x : F} (h : Defined e x) (X : Type) :
    Graph (fun _ : X => e) (fun _ => x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun _ => hp⟩

theorem add_def {e : Env F} {a b : F} (ha : Defined e a) (hb : Defined e b) :
    Defined e (a+b) := by
  obtain ⟨p,h⟩ := graph_add (ha.graph Unit) (hb.graph Unit)
  exact ⟨p,h ()⟩

theorem mul_def {e : Env F} {a b : F} (ha : Defined e a) (hb : Defined e b) :
    Defined e (a*b) := by
  obtain ⟨p,h⟩ := (ha.graph Unit).mul (hb.graph Unit)
  exact ⟨p,h ()⟩

theorem horner_graph (e : Env F) (l : List F) (h : ∀ a ∈ l, Defined e a) :
    Graph (adj e) (fun x => ev l x) := by
  induction l with
  | nil => exact Graph.term _ (.int 0)
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    have coeff := (ha.graph F).weaken id
    have input : Graph (adj e) id := Graph.term _ (.var 0 0 0)
    exact graph_add coeff (input.mul (ih hl))

def first (p : Sentence) :=
  Sentence.both p (.neg (.ex 1 1 (.both (Subst.apply skip p) (.less (.var 0 0 0) (.var 1 0 0)))))

theorem first_iff (p : Sentence) (e : Env F) (x : F) :
    Eval (first p) e x ↔ Eval p e x ∧ ¬∃ y, Eval p e y ∧ y < x := by
  change (Eval p e x ∧ ¬(Sentence.ex 1 1 _).holds (ops F) (push x e)) ↔ _
  rw [one]
  change (Eval p e x ∧ ¬ ∃ y, Eval (Subst.apply skip p) (push x e) y ∧ y < x) ↔ _
  simp only [skipped]

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F]

omit [Lean.Grind.Field F] [LT F] [LawfulOrderLT F] in
private theorem least {l : List F} {a : F} (m : a ∈ l) :
    ∃ z ∈ l, ∀ y ∈ l, z ≤ y := by
  induction l generalizing a with
  | nil => simp at m
  | cons x xs ih =>
    by_cases h : ∀ y ∈ xs, x ≤ y
    · exact ⟨x,.head _,List.forall_mem_cons.mpr ⟨le_refl _,h⟩⟩
    obtain ⟨y,r⟩ := Classical.not_forall.mp h
    have t : y ∈ xs := Classical.byContradiction fun w => r fun b => False.elim (w b)
    obtain ⟨z,mz,hz⟩ := ih t
    have yx : y ≤ x := (show x ≤ y ∨ y ≤ x from le_total).resolve_left (fun u => r fun _ => u)
    exact ⟨z,.tail _ mz,List.forall_mem_cons.mpr ⟨le_trans (hz y t) yx,hz⟩⟩

theorem finite_def (e : Env F) (p : Sentence) (l : List F)
    (nd : l.Nodup) (eq : ∀ x, Eval p e x ↔ x ∈ l) (a : F) (m : a ∈ l) : Defined e a := by
  induction l using WellFounded.induction (measure (fun l : List F => l.length)).wf
      generalizing p with
  | h l ih =>
    obtain ⟨z,mz,le⟩ := least m
    have unique : Unique (first p) e z := by
      intro x
      rw [first_iff]
      constructor
      · rintro ⟨hx,k⟩
        exact le_antisymm (not_lt.mp fun t => k ⟨z,(eq z).mpr mz,t⟩) (le x ((eq x).mp hx))
      rintro rfl
      exact ⟨(eq _).mpr mz,fun ⟨y,hy,t⟩ => not_lt.mpr (le y ((eq y).mp hy)) t⟩
    by_cases az : a = z
    · exact ⟨first p,az.symm ▸ unique⟩
    have less : (l.erase z).length < l.length := by
      have k : 0 < l.length := List.length_pos_of_mem mz
      rw [List.length_erase_of_mem mz]
      omega
    refine ih (l.erase z) less (.both p (.neg (first p))) (nd.erase _) ?_ ((List.mem_erase_of_ne az).mpr m)
    intro x
    change (Eval p e x ∧ ¬Eval (first p) e x) ↔ _
    rw [eq,unique,nd.mem_erase_iff]
    exact and_comm

variable [Lean.Grind.OrderedRing F]

theorem defined_closed (e : Env F) : Closed (Defined e) := by
  refine ⟨fun z => term_def e (.int z),fun _ _ => add_def,fun _ _ => mul_def,?_⟩
  intro l h nz x eq
  obtain ⟨p,hp⟩ := (horner_graph e l h).query (.equal (.var 0 0 0) (.int 0))
  have roots (z : F) : Eval p e z ↔ z ∈ (P.H l).roots := by
    rw [P.mem]
    apply (hp z).trans
    change ev l z = (ops F).int 0 ↔ _
    rw [Subst.zero,P.val_H]
    exact ⟨fun t => ⟨nz,t⟩,And.right⟩
  exact finite_def e p _ (P.H l).nodup roots x ((P.mem _ _).mpr ⟨nz,eq⟩)

end EH26.Frame.Field47
