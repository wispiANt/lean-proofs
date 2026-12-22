module

public import EH26.TrajectoryTypes

/-! Indiscernibility for functions with a fixed definable graph. Each
auxiliary coordinate is named by one scalar binder. Graph hypotheses
need hold only on the family of environments being compared. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

variable {X Y F : Type} [Lean.Grind.Field F] [LT F]
  {e : X → Env F} {f g : X → F}

def adj (e : Env F) (v : F) := extend (ops F) (k:=1) (d:=1) (fun _ _ => v) e

def Graph (e : X → Env F) (f : X → F) :=
  ∃ p : Sentence, ∀ x y, p.holds (ops F) (adj (e x) y) ↔ y = f x

def Uniform (e : X → Env F) := ∀ x y, Same (e x) (e y)

theorem adj_eval (e : Env F) (v : F) : adj e v 0 0 0 = v := by
  simp [adj,extend]

theorem ex_scalar (e : Env F) (p : Sentence) :
    (Sentence.ex 1 1 p).holds (ops F) e ↔ ∃ v, p.holds (ops F) (adj e v) := by
  rw [Sentence.one_row]
  constructor
  · rintro ⟨x,h⟩
    have eq : x = fun _ => x 0 := by
      funext i
      rw [show i = 0 by omega]
    exact ⟨x 0,by rw [eq] at h; exact h⟩
  · exact fun ⟨v,h⟩ => ⟨fun _ => v,h⟩

namespace Graph

theorem term (e : X → Env F) (t : Term) :
    Graph e (fun x => t.eval (ops F) (e x)) := by
  refine ⟨.equal (.var 0 0 0) t.up,fun x y => ?_⟩
  rw [Sentence.holds,Term.eval,adj_eval,adj,Term.up_eval]

theorem pull (h : Graph e f) (q : Y → X) :
    Graph (fun y => e (q y)) (fun y => f (q y)) := by
  obtain ⟨p,k⟩ := h
  exact ⟨p,fun y => k (q y)⟩

theorem weaken (h : Graph e f) (g : X → F) : Graph (fun x => adj (e x) (g x)) f := by
  obtain ⟨p,k⟩ := h
  let skip : Env Term := fun l i j => .var (l+1) i j
  have ok (x : X) : Subst.Realizes skip (adj (e x) (g x)) (e x) := fun _ _ _ => rfl
  exact ⟨Subst.apply (Subst.lift skip) p,fun x y =>
    (Subst.holds (Subst.extend_ok (ok x) (k:=1) (d:=1) (fun _ _ => y)) p).trans (k x y)⟩

theorem query (h : Graph e f) (p : Sentence) :
    ∃ q : Sentence, ∀ x, q.holds (ops F) (e x) ↔ p.holds (ops F) (adj (e x) (f x)) := by
  obtain ⟨r,k⟩ := h
  refine ⟨.ex 1 1 (.both r p),fun x => ?_⟩
  rw [ex_scalar]
  simp only [Sentence.holds,k]
  exact ⟨fun ⟨_,eq,t⟩ => eq ▸ t,fun y => ⟨_,rfl,y⟩⟩

def var (l : Nat) := Term.var l 0 0

theorem mul (h : Graph e f) (k : Graph e g) : Graph e (fun x => f x * g x) := by
  let z : X × F → F := Prod.snd
  let u : X × F → F := fun p => f p.1
  have a := (h.pull (Prod.fst (β:=F))).weaken z
  have b := ((k.pull (Prod.fst (β:=F))).weaken z).weaken u
  obtain ⟨r,w⟩ := b.query (.equal (var 2) (.mul (var 1) (var 0)))
  obtain ⟨t,m⟩ := a.query r
  refine ⟨t,fun x y => ?_⟩
  have eq := (m (x,y)).trans (w (x,y))
  simp only [Sentence.holds,var,Term.eval,z,u,adj,extend,ops] at eq
  exact eq

theorem preserve (h : Graph e f) (k : Uniform e) :
    Uniform (fun x => adj (e x) (f x)) := by
  intro x y p
  obtain ⟨q,w⟩ := h.query p
  exact (w x).symm.trans ((k x y q).trans (w y))

end Graph
end EH26.Trajectory
