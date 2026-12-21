module

public import BM.FrameInverse
public import BM.Gap

@[expose] public section

/-! A simultaneous definable positive frame for all lifted observations. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind
variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}
    {l r : List Index} {n d k : Nat} {ws : List (Lift.Word d)}
    {u : Index → Fin n → U.Power R} {C : Fin n → Fin (ws.length+1) → U.Power R}
    {X : Type} {xs : X → List Index}

theorem frame (h : Model a U v) (ws : List (Lift.Word a.dim)) :
    ∃ (n : Nat) (l r : List Index) (u : Index → Fin n → U.Power R)
      (C : Fin n → Fin (ws.length+1) → U.Power R),
      0 < n ∧ n ≤ ws.length + 1 ∧ Increasing (l ++ r) ∧ l.length = n ∧
      r.length + 1 = n ∧ Good v ws l r u C := by
  obtain ⟨n,p,b,rk⟩ := uniform_rank h ws
  obtain ⟨l,r,inc,ll,lr⟩ := exteriors n p
  obtain ⟨u,C,g⟩ := frame_at h rk inc ll lr
  exact ⟨n,l,r,u,C,p,b,inc,ll,lr,g⟩

theorem Good.graph (g : Good v ws l r u C) (len : ∀ x, (xs x).length = k)
    (q : X → Index) (i : Nat) (h : ∀ x, (xs x)[i]? = some (q x)) (j : Fin n) :
    Graph (fun x => Trajectory.read (l.map v ++ (xs x).map v ++ r.map v))
      (fun x => u (q x) j) := by
  simp only [← List.map_append]
  exact
    Named.graph (a:=⟨d,[]⟩) (ws:=ws) len (g.named j) q i h

theorem Good.constants (g : Good v ws l r u C) (len : ∀ x, (xs x).length = k)
    (i : Fin n) (j : Fin (ws.length+1)) :
    Graph (fun x => Trajectory.read (l.map v ++ (xs x).map v ++ r.map v))
      (fun _ => C i j) := by
  simp only [← List.map_append]
  exact
    g.known i j X (tab v l r xs) (exterior (a:=⟨d,[]⟩) (ws:=ws) len)

end BM.Pivot
