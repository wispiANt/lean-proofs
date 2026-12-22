module

public import EH26.SweepRender
public import EH26.TrajectoryPolicy

/-! A single pre-answer tuple codes the moves at every node of a
visit. Legal paths have an enriched record. Illegal paths, if any,
can be redirected to a specified legal one. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.VisitTree
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep EH26.Sweep.Scalar
open scoped Classical

variable {B F Z X : Type}

def node (B : Type) : Nat → Type
  | 0 => Empty
  | n+1 => Unit ⊕ (B × node B n)

def nodes (e : Enum B) : (n : Nat) → Enum (node B n)
  | 0 => ⟨[],fun x => nomatch x⟩
  | n+1 =>
    let t := e.prod (nodes e n)
    ⟨.inl () :: t.list.map Sum.inr,fun x => by
      cases x with
      | inl a => exact List.mem_cons_self
      | inr b => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,t.all b,rfl⟩)⟩

def paths (e : Enum B) : (n : Nat) → Enum (Reply B n)
  | 0 => ⟨[()],by intro x; cases x; exact List.mem_cons_self⟩
  | n+1 => e.prod (paths e n)

theorem fin (d : Nat) : ∀ x : Fin d, x ∈ List.finRange d := by
  intro x
  exact List.mem_iff_get.mpr ⟨⟨x.val,by simp⟩,by simp⟩

def cells (e : Enum B) (n d : Nat) : Enum (node B n × Fin d) :=
  (nodes e n).prod ⟨List.finRange d,fin d⟩

def render (w : Names F Z) : (n : Nat) → (node B n → Vec F w.dim) → Tree Z B n
  | 0, _ => ()
  | n+1, f => (w.unpack (f (.inl ())),fun b => render w n (fun x => f (.inr (b,x))))

theorem render_onto (w : Names F Z) (n : Nat) (t : Tree Z B n) :
    ∃ f, render w n f = t := by
  induction n with
  | zero => exact ⟨(fun x => nomatch x),by cases t; rfl⟩
  | succ n ih =>
    obtain ⟨z,g⟩ := t
    obtain ⟨x,rfl⟩ := w.onto z
    obtain ⟨f,h⟩ := Classical.axiomOfChoice fun b => ih (g b)
    exact ⟨Sum.elim (fun _ => x) (fun p => f p.1 p.2),Prod.ext rfl (funext h)⟩

def decode (e : Enum X) (v : Nat → F) (x : X) : F := v (e.list.idxOf x)

private theorem get_at {xs : List X} {x : X} (m : x ∈ xs) :
    xs.get ⟨_,List.idxOf_lt_length_of_mem m⟩ = x := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    by_cases h : y = x
    · subst y; simp
    have t := (List.mem_cons.mp m).resolve_left (Ne.symm h)
    simpa [List.idxOf_cons,show (y == x) = false by simpa using h] using ih t

theorem decode_onto [Lean.Grind.Field F] (e : Enum X) (f : X → F) :
    ∃ v : Vec F e.list.length, decode e (pad v) = f := by
  refine ⟨fun i => f (e.list.get i),?_⟩
  funext x
  simp only [decode,pad,dif_pos (List.idxOf_lt_length_of_mem (e.all x))]
  exact congrArg f (get_at (e.all x))

variable {A U C S : Type} (g : Local A U Z B C S) (u : U)

theorem live (xs : List A) (c : C) : ∃ b, (g.game u).allowed xs c b := by
  induction xs generalizing c with
  | nil => exact ⟨(),trivial⟩
  | cons a xs ih =>
    obtain ⟨b,hb⟩ := g.live u a c
    obtain ⟨bs,k⟩ := ih ((g.game u).update a c b)
    exact ⟨(b,bs),hb,k⟩

def legal (xs : List A) (c : C) (b : Reply B xs.length) :=
  if (g.game u).allowed xs c b then b else (live g u xs c).choose

theorem allowed (xs : List A) (c : C) (b : Reply B xs.length) :
    (g.game u).allowed xs c (legal g u xs c b) := by
  unfold legal
  split
  · assumption
  exact (live g u xs c).choose_spec

theorem legal_eq (xs : List A) (c : C) (b : Reply B xs.length)
    (h : (g.game u).allowed xs c b) : legal g u xs c b = b := if_pos h

end EH26.Trajectory.VisitTree
