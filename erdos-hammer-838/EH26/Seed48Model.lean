module

public import EH26.Seed48Tests

/-! Build the bounded program on a common interior interval. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Gap45 Min47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] {m n : Nat}
variable (d : Data C F) (L : Layout C n m) (a : Fin m → F) (J : Window)

structure Works : Prop where
  inverse : ∀ b, compose (L.readD b a) (L.readB b a) = delta F
  column : ∀ i, J.In i →
    let b := d.color i
    applyMat (L.readB b a) (applyMat (L.readD b a) (L.vector d i)) = L.vector d i ∧
    ∀ j, 0 < applyMat (L.readD b a) (L.vector d i) j
  pair : ∀ i j, J.In i → J.In j → i < j → d.color i = d.color j →
    Layout.Growth (L.readD (d.color i) a) (L.vector d i) (L.vector d j)

variable [DecidableEq C]

theorem valid (w : Works d L a J) (ys : List Index) (h : J.On ys) :
    ∀ p ∈ L.tests d.colors (ys.map d.color),
      p.holds (ops F) (env (world d (L.tests d.colors)) (List.ofFn a) ys) := by
  intro p hp
  match ys with
  | [] =>
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    exact (L.inv_ok b d a _).mpr (w.inverse b)
  | [i] =>
    have e : p = L.column (d.color i) := List.mem_singleton.mp hp
    rw [e]
    exact (L.col_ok _ d a _ i).mpr (w.column i (h.2 _ (by simp)))
  | [i,j] =>
    have lt : i < j := (List.pairwise_cons.mp h.1).1 j (by simp)
    simp only [Layout.tests,List.map_cons,List.map_nil,Word46.frameTargets] at hp
    split at hp
    · rename_i e
      rw [List.mem_singleton.mp hp]
      exact (L.grow_ok _ d a _ i j).mpr (w.pair i j (h.2 i (by simp)) (h.2 j (by simp)) lt e)
    · contradiction
  | _::_::_::_ => simp [Layout.tests,Word46.frameTargets] at hp

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem build (l r : List Index) (h : Profile d l r J)
    (defs : ∀ j, Field47.Defined (raw d (l++r)) (a j)) (w : Works d L a J) :
    ∃ t, Good (program d t m (L.tests d.colors)) (boxed a) ∧
      ∀ ys, Increasing ys → J.On (ys.map (copy t)) := by
  refine initial d l r h a defs _ ?_ (valid d L a J w)
  intro cs u
  match cs with
  | [] | [_] | [_,_] => simp at u
  | _::_::_::_ => rfl

def model (iv : P.IVT F) (t : List Bool)
    (g : Good (program d t m (L.tests d.colors)) (boxed a)) : Model C where
  F := F
  iv := iv
  r := program d t m (L.tests d.colors)
  vs := boxed a
  good := g

attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered

theorem minimize (iv : P.IVT F) (l r : List Index) (h : Profile d l r J)
    (defs : ∀ j, Field47.Defined (raw d (l++r)) (a j)) (w : Works d L a J) :
    ∃ t, (∀ ys, Increasing ys → J.On (ys.map (copy t))) ∧
      ∃ g N, Reach (model d L a iv t g) N ∧ Minimal N ∧ N.vs.length ≤ m ∧
        ∀ cuts : Nat → Index → Prop, (∀ u i, cuts u i → cuts (u+1) i) →
          (∀ i, i < N.vs.length → Room (cuts i) (cuts (i+1))) → Stack N cuts := by
  obtain ⟨t,g,inside⟩ := build d L a J l r h defs w
  obtain ⟨N,re,min,b,stack⟩ := result (model d L a iv t g)
  exact ⟨t,inside,g,N,re,min,by simpa [model,boxed] using b,stack⟩

end EH26.Frame.Seed48
