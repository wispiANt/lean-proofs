module

public import BM.Program
public import BM.Transfer

@[expose] public section

/-! From a successful finite search, realize one simultaneous lift per
position and transfer the resulting avoiding sequence to the reals. -/
namespace BM.Program
open EH26 EH26.Frame EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind BM.Compile BM.Lift BM.Joint
variable {a : Input} {m n : Nat} {U : Ultra Trials}

theorem realize (h : witnesses a n (U.Power R) m) : a.check m = true := by
  obtain ⟨cs,w,_,⟨_,test⟩,localOk⟩ := h
  let e := pack cs
  let C := matrixAt a n e
  let V := Natural.value (U.Power R)
  let ws := basis a.family
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice (fun i =>
    (Local.lift_iff V e (Valued.coordinate (w i)) ws (Local.matrix (n+1) _)).mp (localOk i))
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice hx
  let ss := (terms a n).map (Valued.Menu.signs e)
  let Q := fun t : Scale.Test => t.holds (Valued.obs V e (terms a n)) ((List.finRange m).map w)
  have all := (every_iff ss Q a.family
    (fun p => formula (alternatives a n) p.body false)).mp test
  apply transfer (U:=U) x
  intro p hp f sub bad
  let E := fun g : Pick p.arity m =>
    extend (ops (U.Power R)) (fun i => x (g.val i)) (empty (ops (U.Power R)))
  let rows := fun (g : Pick p.arity m) i => u (g.val i)
  have matchRows : Matches ws E C rows := by
    intro g
    funext i j
    have aeq : (fun z : Fin a.dim => E g 0 i.val z.val) = x (g.val i) := by
      funext z
      simp [E,extend,i.isLt,z.isLt]
    rw [aeq]
    exact ((hu (g.val i)).2 j).symm
  let g : Pick p.arity m := ⟨f,sub⟩
  have ok (q) (hq : q ∈ atoms p.body) (s) (pass : Holds ss Q (alternatives a n q s)) :
      reading (E g) q = s := by
    have win := (alternative_iff n hp hq s e w u (fun i j => ((hu i).1 j).2)).mp pass
    exact predict_sound ws q (coverage hp hq) C rows (seed n p.arity) E matchRows
      (fun y i j => ((hu (y.val i)).1 j).1) s win g
  exact Bool.false_ne_true ((formula_sound ss Q (E g) (alternatives a n) p.body false ok
    (all p hp)).mp bad)

theorem sound (hv : Valued.Laws (Natural.value (U.Power R)))
    (yes : counterexamples a = true) : ¬ Original a := by
  obtain ⟨n,_,pass⟩ := List.any_eq_true.mp yes
  rw [original_iff,a.failure]
  intro k
  obtain ⟨m,le,w⟩ := (runAt_iff a n hv).mp pass k
  obtain ⟨xs,l,avoid⟩ := (a.correct m).mp (realize (U:=U) w)
  exact ⟨xs.take k,by simp [l,Nat.min_eq_left le],
    fun p hp t ht => avoid p hp t (ht.trans (List.take_sublist _ _))⟩
end BM.Program
