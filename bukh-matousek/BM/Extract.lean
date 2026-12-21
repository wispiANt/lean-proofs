module

public import BM.Program
public import BM.FrameRestrict

@[expose] public section

/-! Restrict the single frame of a negative model at each finite length.
For a predicate use any gap tuple to select its Boolean branch, even
when the finite sequence is shorter than that predicate's arity. -/
namespace BM.Program
open EH26 EH26.Frame EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind BM.Compile BM.Lift BM.Joint BM.Pivot BM.Deterministic
variable {a : Input} {m n : Nat} {U : Ultra Trials} {v : Index → Tape (U.Power R)}

theorem extract (h : Model a U v) {l r : List Index} (inc : Increasing (l ++ r))
    {u : Index → Vec (U.Power R) (n+1)}
    {C : Fin (n+1) → Vec (U.Power R) ((basis a.family).length+1)}
    (g : Good v (basis a.family) l r u C) (m : Nat) :
    witnesses a n (U.Power R) m := by
  obtain ⟨cs,len,hc⟩ := Local.represent C
  obtain ⟨seq⟩ := Pivot.tuples inc m
  let e := pack cs
  let V := Natural.value (U.Power R)
  let z := fun i => u (seq.atIdx i)
  let w := fun i => (List.finRange (n+1)).map fun j => V.val (z i j)
  have val (i) (j : Fin (n+1)) : V.val (z i j) = Valued.coordinate (w i) j.val := by
    simp [Valued.coordinate,w,j.isLt]
  refine ⟨cs,w,len,⟨fun i => by simp [w],?_⟩,?_⟩
  · let ss := (terms a n).map (Valued.Menu.signs e)
    let Q := fun t : Scale.Test => t.holds (Valued.obs V e (terms a n)) ((List.finRange m).map w)
    apply (every_iff ss Q a.family (fun p => formula (alternatives a n) p.body false)).mpr
    intro p hp
    obtain ⟨x⟩ := Pivot.tuples inc p.arity
    let E := Trajectory.read (x.list.map v)
    apply formula_complete ss Q E (alternatives a n) p.body false
    · intro q hq
      obtain ⟨s,win⟩ := g.predict h inc q (seed n p.arity)
      have eq : reading E q = s := g.readout q (coverage hp hq) _ _ win x
      rw [eq]
      apply (alternative_iff n hp hq s e w z val).mpr
      rw [show matrixAt a n e = C from funext fun i => funext (hc i)]
      exact Pivot.restrict (a:=a) win seq
    · exact iff_of_false (h.negative p hp x.list x.ord x.len) Bool.false_ne_true
  · intro i
    apply (Local.lift_iff V e _ (basis a.family) (Local.matrix (n+1) _)).mpr
    refine ⟨fun j => v (seq.atIdx i) 0 j.val,z i,
      fun j => ⟨g.pos _ (seq.inside i) j,val i j⟩,fun j => ?_⟩
    simp only [e,hc]
    exact (g.expand (seq.atIdx i) j).symm

theorem complete (hv : Valued.Laws (Natural.value (U.Power R)))
    (h : Model a U v) : counterexamples a = true := by
  obtain ⟨n,l,r,u,C,pos,bound,inc,_,_,g⟩ := frame h (basis a.family)
  cases n with
  | zero => contradiction
  | succ n =>
    exact List.any_eq_true.mpr ⟨n,List.mem_range.mpr bound,
      (runAt_iff a n hv).mpr (fun m => ⟨m,Nat.le_refl _,extract h inc g m⟩)⟩
end BM.Program
