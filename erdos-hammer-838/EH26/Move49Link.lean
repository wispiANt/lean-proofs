module

public import EH26.Basis49Defs
public import EH26.Cell48

/-! The same finite graph on two lists related by an automorphism.
The parameters Y stay fixed throughout. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move49
open Std Trajectory Gap45 Min47 Cell48 Cells.Fiber Field47
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F]
  {r : World C F} {vs : List F} {σ : Auto r.color}

def Link (r : World C F) (vs : List F) (σ : Auto r.color) (x y : F) :=
  ∃ (l : List Index) (p : Sentence), Unique p (env r vs l) x ∧
    Unique p (env r vs (l.map σ.toFun)) y

def back {c : Index → C} (σ : Auto c) : Auto c where
  toFun := σ.inv
  inv := σ.toFun
  left := σ.right
  right := σ.left
  order i j := by simpa only [σ.right] using (σ.order (σ.inv i) (σ.inv j)).symm
  paint i := by simpa only [σ.right] using (σ.paint (σ.inv i)).symm

namespace Link
variable {x y z w : F}
theorem flip (h : Link r vs σ x y) : Link r vs (back σ) y x := by
  obtain ⟨l,p,a,b⟩ := h
  refine ⟨_,p,b,?_⟩
  rw [List.map_map,show (back σ).toFun ∘ σ.toFun = id from funext σ.left,List.map_id]
  exact a

private theorem row (l t : List Index) (h : l ⊆ t) (v : Index → Nat → F)
    (i j d : Nat) (read : ∀ s k, env r vs s d k j = Data.rows v s k j) :
    ∃ a : Term, ∀ f : Index → Index,
      a.eval (ops F) (env r vs (t.map f)) = Data.rows v (l.map f) i j := by
  cases e : l[i]? with
  | none => exact ⟨.int 0,by simp [Term.eval,Subst.zero,Data.rows,e]⟩
  | some x =>
    obtain ⟨k,m⟩ := List.getElem?_of_mem (h (List.mem_of_getElem? e))
    exact ⟨.var d k j,by simp [Term.eval,read,Data.rows,m,e]⟩

theorem enlarge {l t : List Index} (h : l ⊆ t) (p : Sentence) :
    ∃ q, ∀ (f : Index → Index) (x : F),
      Unique p (env r vs (l.map f)) x → Unique q (env r vs (t.map f)) x := by
  have pick (d i j : Nat) : ∃ a : Term, ∀ f : Index → Index,
      a.eval (ops F) (env r vs (t.map f)) = env r vs (l.map f) d i j := by
    match d with
    | 0 => exact ⟨.var 0 i j,fun _ => rfl⟩
    | 3 => exact ⟨.var 3 i j,fun _ => rfl⟩
    | _+4 => exact ⟨.int 0,fun _ => Subst.zero⟩
    | 1 => exact row l t h r.X i j 1 (fun _ _ => rfl)
    | 2 => exact row l t h r.Z i j 2 (fun _ _ => rfl)
  let a : Env Term := fun d i j => (pick d i j).choose
  have ok (f : Index → Index) : Subst.Realizes a (env r vs (t.map f)) (env r vs (l.map f)) :=
    fun d i j => (pick d i j).choose_spec f
  exact ⟨Subst.apply (Subst.lift a) p,fun f _ u z =>
    (Subst.holds (Subst.extend_ok (ok f) (fun (_ _ : Fin 1) => z)) p).trans (u z)⟩

def pair (a b : F) : Bool → F := fun i => if i then b else a
def worlds (r : World C F) (vs : List F) (σ : Auto r.color) (l : List Index) : Bool → Env F :=
  fun i => env r vs (if i then l.map σ.toFun else l)

theorem both (h : Link r vs σ x y) (k : Link r vs σ z w) :
    ∃ l, Increasing l ∧ Graph (worlds r vs σ l) (pair x y) ∧ Graph (worlds r vs σ l) (pair z w) := by
  obtain ⟨l,p,a,b⟩ := h
  obtain ⟨t,q,c,d⟩ := k
  obtain ⟨u,inc,sub⟩ := sorted (l++t)
  have lift {l : List Index} {x y : F} {p : Sentence} (h : l ⊆ u)
      (a : Unique p (env r vs l) x) (b : Unique p (env r vs (l.map σ.toFun)) y) :
      Graph (worlds r vs σ u) (pair x y) := by
    obtain ⟨g,hg⟩ := enlarge (r:=r) (vs:=vs) h p
    refine ⟨g,?_⟩
    intro i
    cases i
    · have m := hg id; simp only [List.map_id] at m; exact m x a
    · exact hg _ y b
  exact ⟨u,inc,lift (fun _ m => sub (List.mem_append_left _ m)) a b,
    lift (fun _ m => sub (List.mem_append_right _ m)) c d⟩

theorem add (h : Link r vs σ x y) (k : Link r vs σ z w) : Link r vs σ (x+z) (y+w) := by
  obtain ⟨l,_,a,b⟩ := h.both k
  obtain ⟨p,u⟩ := graph_add a b
  exact ⟨l,p,u false,u true⟩

theorem mul (h : Link r vs σ x y) (k : Link r vs σ z w) : Link r vs σ (x*z) (y*w) := by
  obtain ⟨l,_,a,b⟩ := h.both k
  obtain ⟨p,u⟩ := a.mul b
  exact ⟨l,p,u false,u true⟩

theorem compare (good : Good r vs) (h : Link r vs σ x y) (k : Link r vs σ z w) :
    (x = z ↔ y = w) ∧ (x < z ↔ y < w) := by
  obtain ⟨l,inc,a,b⟩ := h.both k
  have u : Uniform (worlds r vs σ l) := by
    have e := Cell48.same r vs good σ l inc
    rw [List.map_id] at e
    intro i j p
    cases i <;> cases j
    · exact Iff.rfl
    · exact e _
    · exact (e _).symm
    · exact Iff.rfl
  have e := (b.weaken _).preserve (a.preserve u) false true
  have hh := e (.equal (Graph.var 1) (Graph.var 0))
  have lt := e (.less (Graph.var 1) (Graph.var 0))
  simp only [Sentence.holds,Graph.var,Term.eval,adj,extend,pair,ops] at hh lt
  exact ⟨hh,lt⟩

theorem term (l : List Index) (t : Term) :
    Link r vs σ (t.eval (ops F) (env r vs l)) (t.eval (ops F) (env r vs (l.map σ.toFun))) := by
  obtain ⟨p,h⟩ := Graph.term (worlds r vs σ l) t
  exact ⟨l,p,h false,h true⟩

theorem int (a : Int) : Link r vs σ ((ops F).int a) ((ops F).int a) := term [] (.int a)
theorem zero : Link r vs σ 0 0 := by simpa only [Subst.zero] using (int (r:=r) (vs:=vs) (σ:=σ) 0)
theorem nz (good : Good r vs) (h : Link r vs σ x y) (hx : x ≠ 0) : y ≠ 0 :=
  fun e => hx ((compare good h zero).1.mpr e)
end Link
end EH26.Frame.Move49
