module

public import BM.Statement
public import EH26.ValuedSyntax

@[expose] public section

/-! Symbolic leading sign and value at the top of a prescribed fiber. -/
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Trajectory

variable (v : Valuation F G) (o : Onto v) (e : Env F) (u : Nat → G)
open Test

theorem Stable.zeroStep {g h : G} {P : F → F} (k : Stable v g P .zero h) (a : F) :
    Stable v g (fun x => a+x*P x) (sign a) (if sign a = .zero then 0 else value v a) := by
  simp only [Stable,ite_true] at k
  by_cases z : a = 0
  · simp only [Stable,(sign_zero _).mpr z,ite_true]
    exact ⟨trivial,k.2.mono fun x _ t => by rw [t,Semiring.mul_zero,AddCommMonoid.add_zero,z]⟩
  rw [Stable,ite_eq_right (mt (sign_zero _).mp z),ite_eq_right (mt (sign_zero _).mp z),value,ite_eq_right z]
  refine ⟨Natural.mag a,⟨Natural.mag_pos z,mag_eq v _⟩,k.2.mono ?_⟩
  intro x _ t
  rw [t,Semiring.mul_zero,AddCommMonoid.add_zero]
  have := Natural.mag_pos z
  exact ⟨rfl,rfl,by grind⟩

include o in
theorem step_correct (a : Term) (g : Lin) (s : Sign) (b : Lin) (P : F → F)
    (k : Stable v (g.eval v e u) P s (b.eval v e u)) :
    let r := run v e u (headStep a g (s,b))
    Stable v (g.eval v e u) (fun x => a.eval (ops F) e + x * P x)
      r.1 (r.2.eval v e u) := by
  simp only [headStep,run]
  by_cases t : s = .zero
  · subst s
    simp only [ite_true,run]
    have q := Stable.zeroStep v k (a.eval (ops F) e)
    split <;> rename_i j <;> simp only [j,ite_true,ite_false] at q ⊢ <;> exact q
  rw [ite_eq_right t]
  by_cases z : sign (a.eval (ops F) e) = .zero
  · rw [ite_eq_left z,run]
    exact k.high o t _ (.inl ((sign_zero _).mp z))
  have n := mt (sign_zero _).mpr z
  rw [ite_eq_right z,ite_eq_right z,less_eq,Lin.eval,Lin.eval,value,ite_eq_right n]
  split
  · rename_i l
    simp only [run,Lin.eval,value,ite_eq_right n]
    exact k.low t _ n l
  · rename_i l
    exact k.high o t _ (.inr (Std.not_lt.mp l))

include o in
theorem lead_correct (g : Lin) (p : List Term) :
    let r := run v e u (lead g p)
    Stable v (g.eval v e u) (fun x => Poly.eval (ops F) x (Poly.spec (ops F) e p))
      r.1 (r.2.eval v e u) := by
  induction p with
  | nil =>
    simp only [lead,run,Stable,ite_true,Lin.eval,Poly.spec_nil,Poly.eval,ops,
      Lean.Grind.Ring.intCast_zero]
    exact ⟨trivial,.all o (fun _ _ => trivial)⟩
  | cons a p ih =>
    rw [lead,bind_eq]
    exact step_correct v o e u _ _ _ _ _ ih

include o in
theorem observe_correct (g : Lin) (a : Term) :
    let r := run v e u (observe g a)
    Late v (g.eval v e u) fun x =>
      sign (a.eval (ops F) (adj e x)) = r.1 ∧
      value v (a.eval (ops F) (adj e x)) = r.2.eval v e u := by
  let p := Poly.collect (0,0) a
  have eq (x : F) : Poly.eval (ops F) x (Poly.spec (ops F) e (p.map Tree.lower)) =
      a.eval (ops F) (adj e x) := by
    have t : Poly.spec (ops F) e (p.map Tree.lower) =
        Poly.spec (ops F) (Tree.pad (ops F) e) p := by
      simp only [Poly.spec,List.map_map,Function.comp_def,Tree.lower_eval (ringOps F).toGround]
    rw [t,Poly.collect_eval _ (ringOps F)]
    congr 1
    funext i j k
    cases i with
    | zero => cases j <;> cases k <;> simp [Field.put,adj,extend,Tree.pad]
    | succ i => rfl
  have q := lead_correct v o e u g (p.map Tree.lower)
  simp only [eq,Stable] at q
  split at q
  · rename_i h
    apply q.2.mono
    intro x _ z
    exact ⟨((sign_zero _).mpr z).trans h.symm,by rw [value,ite_eq_left z]; exact q.1.symm⟩
  · rename_i h
    obtain ⟨_,_,l⟩ := q
    apply l.mono
    rintro x _ ⟨s,b,_⟩
    exact ⟨s,by rw [value,ite_eq_right (fun z => h (s.symm.trans ((sign_zero _).mpr z)))]; exact b⟩

end EH26.Valued
