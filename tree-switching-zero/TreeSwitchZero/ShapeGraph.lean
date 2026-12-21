module

public import TreeSwitchZero.Enumeration
public import TreeSwitchZero.Transport

@[expose] public section


/-! A shape determines one matrix up to simultaneous permutation.
Each joining edge has exactly the two child roots as its endpoints. -/
namespace TreeSwitchZero.Enumeration
open Finset SimpleGraph Matrix TreePilot CensusCheck
open scoped Classical

structure Model where
  Node : Type
  finite : Fintype Node
  root : Node
  edge : Node → Node → Prop

attribute [instance] Model.finite

def join (a b : Model) : Model where
  Node := a.Node ⊕ b.Node
  finite := inferInstanceAs (Fintype (a.Node ⊕ b.Node))
  root := .inr b.root
  edge
    | .inl i, .inl j => a.edge i j
    | .inr i, .inr j => b.edge i j
    | .inl i, .inr j => i = a.root ∧ j = b.root
    | .inr i, .inl j => j = a.root ∧ i = b.root

def model : Shape → Model
  | .tip => ⟨Unit, inferInstance, (), fun _ _ => False⟩
  | .fork a b => join (model a) (model b)

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

structure Placement (G : SimpleGraph V) (m : Model) (r : V) (s : Finset V) where
  f : m.Node → V
  inj : Function.Injective f
  root : f m.root = r
  cover : ∀ v, v ∈ s ↔ ∃ i, f i = v
  edges : ∀ i j, G.Adj (f i) (f j) ↔ m.edge i j

variable {a b : Model} {u r : V} {A B : Finset V}
omit [DecidableEq V] in
lemma Placement.mem (p : Placement G a u A) (i : a.Node) : p.f i ∈ A :=
  (p.cover _).mpr ⟨i,rfl⟩

def glue (p : Placement G a u A) (q : Placement G b r B)
    (d : Disjoint A B)
    (cut : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j ↔ i = u ∧ j = r) :
    Placement G (join a b) r (A ∪ B) where
  f := Sum.elim p.f q.f
  inj := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (p.inj h)
      | inr j => exact False.elim (disjoint_left.mp d (p.mem i)
          ((show p.f i = q.f j from h).symm ▸ q.mem j))
    | inr i =>
      cases j with
      | inl j => exact False.elim (disjoint_left.mp d (p.mem j)
          ((show q.f i = p.f j from h) ▸ q.mem i))
      | inr j => exact congrArg Sum.inr (q.inj h)
  root := q.root
  cover := by
    intro v
    rw [mem_union, p.cover, q.cover]
    constructor
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr j,rfl⟩
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i,rfl⟩
      | inr j => exact Or.inr ⟨j,rfl⟩
  edges := by
    have cross (i : a.Node) (j : b.Node) :
        G.Adj (p.f i) (q.f j) ↔ i = a.root ∧ j = b.root := by
      rw [cut _ (p.mem i) _ (q.mem j)]
      exact and_congr ⟨fun e => p.inj (e.trans p.root.symm), fun e => e.symm ▸ p.root⟩
        ⟨fun e => q.inj (e.trans q.root.symm), fun e => e.symm ▸ q.root⟩
    intro i j
    cases i <;> cases j
    · exact p.edges _ _
    · exact cross _ _
    · exact ⟨fun e => (cross _ _).mp e.symm, fun e => ((cross _ _).mpr e).symm⟩
    · exact q.edges _ _

theorem place {t : Shape} (h : Realizes G t r A) : Nonempty (Placement G (model t) r A) := by
  induction h with
  | tip r =>
    refine ⟨fun _ => r, fun i j _ => @Subsingleton.elim Unit _ i j, rfl, ?_, ?_⟩
    · intro v
      simp [model, eq_comm]
    · intro i j
      exact iff_false_intro (G.loopless.irrefl r)
  | fork _ _ d c ih ik =>
    obtain ⟨p⟩ := ih
    obtain ⟨q⟩ := ik
    exact ⟨glue p q d c⟩

end TreeSwitchZero.Enumeration
