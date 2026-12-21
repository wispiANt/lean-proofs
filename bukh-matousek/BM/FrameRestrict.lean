module

public import BM.FramePredict

@[expose] public section

/-! The winning key is preserved by restriction to a finite sample. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind
variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}
    {l r : List Index} {n k m : Nat} {ws : List (Lift.Word a.dim)}
    {u : Index → Fin n → U.Power R} {C : Fin n → Fin (ws.length+1) → U.Power R}

abbrev Selection (k m : Nat) :=
  {f : Fin k → Fin m // ((List.finRange k).map f).Sublist (List.finRange m)}

theorem Selection.strict (f : Selection k m) (i j : Fin k) (ij : i < j) : f.val i < f.val j := by
  have h := List.Pairwise.sublist f.property (range_inc m)
  have u := List.pairwise_iff_getElem.mp h i.val j.val (by simp) (by simp) ij
  simpa using u

def Tuple.select (x : Tuple l r m) (f : Selection k m) : Tuple l r k :=
  ⟨fun i => x.atIdx (f.val i),fun i => x.inside (f.val i),fun i j ij => x.strict _ _ (f.strict i j ij)⟩

theorem restrict {p : Poly k a.dim} {seed : Lift.KeyAt k n} {s : Field.Sign}
    (w : Lift.Predict ws p C (blocks l r k u) seed s) (seq : Tuple l r m) :
    Lift.Predict ws p C (fun (f : Selection k m) i => u (seq.atIdx (f.val i))) seed s := by
  rcases w with z|⟨j,⟨m,nz,dom⟩,sg⟩
  · exact .inl z
  exact .inr ⟨j,⟨m,nz,fun f => dom (seq.select f)⟩,sg⟩

theorem Good.predict_finite (g : Good v ws l r u C) (h : Model a U v)
    (inc : Increasing (l ++ r)) (p : Poly k a.dim) (seed : Lift.KeyAt k n)
    (seq : Tuple l r m) :
    ∃ s, Lift.Predict ws p C (fun (f : Selection k m) i => u (seq.atIdx (f.val i))) seed s := by
  obtain ⟨s,w⟩ := g.predict h inc p seed
  exact ⟨s,restrict (a:=a) w seq⟩

end BM.Pivot
