module

public import BM.Statement
public import BM.CompilePoly
public import BM.CompileRun
public import BM.Boolean
public import BM.Necessity

@[expose] public section

/-! Search positive ranks up to the dimension of the augmented lift.
All predicates share a single matrix and one list of observed terms. -/
namespace BM.Program
open EH26 EH26.Frame EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind BM.Compile BM.Lift BM.Joint
variable {d k m : Nat}

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

def witnesses (a : Input) (n : Nat) (F : Type) [Lean.Grind.Field F] [LE F] [LT F]
    [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] :=
  WithFields (count a n) (localTest a n) (extra a n)
    (tests (n+1) (options a n)) (Natural.value F)

theorem runAt_iff (a : Input) (n : Nat) (h : Valued.Laws (Natural.value F)) :
    runAt a n = true ↔ Often (witnesses a n F) :=
  ⟨run_sound h _ _ _ _ _,run_complete h _ _ _ _ _ (fun _ _ _ => Scale.necessary h.div h.nz)⟩

theorem observed {a : Input} (n : Nat) {p : Predicate a.dim} (hp : p ∈ a.family)
    {q : Poly p.arity a.dim} (hq : q ∈ atoms p.body) :
    polyTerms (basis a.family) q (seed n p.arity) ⊆ terms a n :=
  fun _ hx => List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,hx⟩⟩)

noncomputable def matrixAt (a : Input) (n : Nat) (e : Env F) :=
  fun i => Term.values (ops F) e (Local.matrix (n+1) ((basis a.family).length+1) i)

theorem alternative_iff {a : Input} (n : Nat) {p : Predicate a.dim} (hp : p ∈ a.family)
    {q : Poly p.arity a.dim} (hq : q ∈ atoms p.body) (s : Sign)
    (e : Env F) (w : Fin m → List (Natural.Group F)) (u : Fin m → Vec F (n+1))
    (hu : ∀ i j, (Natural.value F).val (u i j) = Valued.coordinate (w i) j.val) :
    Holds ((terms a n).map (Valued.Menu.signs e))
      (fun t => t.holds (Valued.obs (Natural.value F) e (terms a n)) ((List.finRange m).map w))
      (alternatives a n q s) ↔
    Predict (basis a.family) q (matrixAt a n e) (fun (f : Pick p.arity m) i => u (f.val i))
      (seed n p.arity) s :=
  poly_iff _ _ _ _ _ (observed n hp hq) e w u hu
end BM.Program
