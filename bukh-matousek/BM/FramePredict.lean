module

public import BM.FrameTuples

@[expose] public section

/-! Every lifted polynomial has one prediction applying to all ordered
tuples in the same interior, with the same exterior matrix. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind
variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}
    {l r : List Index} {n k : Nat} {ws : List (Lift.Word a.dim)}
    {u : Index → Fin n → U.Power R} {C : Fin n → Fin (ws.length+1) → U.Power R}

abbrev blocks {F : Type} (l r : List Index) (k : Nat) (u : Index → Fin n → F)
    (x : Tuple l r k) : Lift.Rows F k n := fun i => u (x.atIdx i)

theorem Tuple.len (x : Tuple l r k) : x.list.length = k := by simp [list]

theorem Tuple.entry (x : Tuple l r k) (i : Fin k) : x.list[i.val]? = some (x.atIdx i) := by
  rw [List.getElem?_eq_some_iff]
  exact ⟨by simp [x.len],by simp [list]⟩

theorem Good.vary (g : Good v ws l r u C) (inc : Increasing (l ++ r)) :
    Frame.Natural.Varies (blocks l r k u) := by
  intro i
  obtain ⟨x,y,e,t⟩ := variation inc i
  exact ⟨x,y,fun j ne => congrArg u (e j ne),
    g.grow _ _ (x.inside i) (y.inside i) t⟩

theorem Good.matches (g : Good v ws l r u C) :
    Lift.Matches ws (fun x => Trajectory.read (x.list.map v)) C (blocks l r k u) := by
  intro x
  funext i j
  simp only [Frame.assemble,blocks,Trajectory.read,List.getElem?_map,Tuple.entry,
    Option.map_some]
  exact g.expand _ _

theorem Good.predict (g : Good v ws l r u C) (h : Model a U v)
    (inc : Increasing (l ++ r)) (p : Poly k a.dim) (seed : Lift.KeyAt k n) :
    ∃ s, Lift.Predict ws p C (blocks l r k u) seed s := by
  obtain ⟨x⟩ := tuples inc k
  have len : ∀ x : Tuple l r k, x.list.length = k := Tuple.len
  exact Lift.predict_exists h l r Tuple.list (fun x => placed inc x.ord x.all)
    len ws p C (blocks l r k u) seed (fun x i => g.pos _ (x.inside i))
    (g.vary inc) (fun i => g.graph len (fun x => x.atIdx i) i.val (fun x => x.entry i))
    (Graph.coefficient ws p C (g.constants len)) x

theorem Good.readout (g : Good v ws l r u C) (p : Poly k a.dim)
    (cover : Lift.needed p ⊆ ws) (seed : Lift.KeyAt k n) (s : Field.Sign)
    (w : Lift.Predict ws p C (blocks l r k u) seed s) (x : Tuple l r k) :
    sign ((p.code (List.finRange k)).eval (ops (U.Power R))
      (Trajectory.read (x.list.map v))) = s :=
  Lift.predict_sound ws p cover C _ seed _ g.matches (fun y i => g.pos _ (y.inside i)) s w x
end BM.Pivot
