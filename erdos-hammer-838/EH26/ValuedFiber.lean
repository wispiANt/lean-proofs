module

public import EH26.ValuedInsert

/-! Effective projection of the simultaneous valuation graph of any
tuple of polynomials subject to an arbitrary ordered-ring formula. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Trajectory Test
variable (v : Valuation F G) (o : Onto v) (iv : P.IVT F) (e : Env F) (u : Nat → G)

def vanish (i : Nat) :=
  Test.lt (.var i) (.leaf false) (.lt (.scale (-1) (.var i)) (.leaf false) (.leaf true))

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem vanish_iff (i : Nat) : run v e u (vanish i) = true ↔ u i = 0 := by
  simp only [vanish,run,Lin.eval,IntModule.neg_zsmul,IntModule.one_zsmul]
  grind

def fiber (i : Nat) (p : Sentence) (ts : List Term) : Test Bool :=
  match ts with
  | [] => ofTree (compile (.ex 1 1 p))
  | t::ts =>
    either (both (vanish i) (fiber (i+1) (.both p (.equal t (.int 0))) ts))
      (cofinal (.var i) (cofinal (.scale (-1) (.var i))
        (fiber (i+1) (addBox p t) (ts.map (shift 1)))))
termination_by ts.length
decreasing_by all_goals simp

noncomputable def obs (v : Valuation F G) (e : Env F) (ts : List Term) :=
  ts.map (fun t => value v (t.eval (ops F) e))

def targets (u : Nat → G) (i : Nat) : Nat → List G
  | 0 => []
  | n+1 => u i :: targets u (i+1) n

omit [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem obs_shift (x r s : F) (ts : List Term) :
    obs v (adj (adj (adj e r) s) x) (ts.map (shift 1)) = obs v (adj e x) ts := by
  simp only [obs,List.map_map,Function.comp_def,shift_eq (agrees e x r s)]

include iv in
theorem pure_iff (p : Sentence) :
    run v e u (ofTree (compile p)) = true ↔ p.holds (ops F) e := by
  rw [ofTree_eq]
  exact compile_iff (P.library iv).laws e p

include iv o in
theorem fiber_iff (i : Nat) (p : Sentence) (ts : List Term) :
    run v e u (fiber i p ts) = true ↔ ∃ x, p.holds (ops F) (adj e x) ∧
      obs v (adj e x) ts = targets u i ts.length := by
  induction ts using WellFounded.induction (measure (fun l : List Term => l.length)).wf generalizing i p e with
  | h ts ih =>
    cases ts with
    | nil =>
      rw [fiber,pure_iff v iv,ex_scalar]
      simp [obs,targets]
    | cons t ts =>
      rw [fiber,either_iff,both_iff,vanish_iff,ih ts (show ts.length < (t::ts).length by simp),cofinal_iff v o]
      let q := fun x => p.holds (ops F) (adj e x) ∧
        obs v (adj e x) ts = targets u (i+1) ts.length
      let a := fun x => t.eval (ops F) (adj e x)
      have reform : (∃ x, p.holds (ops F) (adj e x) ∧
          obs v (adj e x) (t::ts) = targets u i (t::ts).length) ↔
          ∃ x, q x ∧ value v (a x) = u i := by
        apply exists_congr
        intro x
        simp only [q,a,obs,List.map_cons,targets,List.length_cons,List.cons.injEq]
        grind
      rw [reform,box_iff]
      apply or_congr
      · apply and_congr_right
        intro _
        apply exists_congr
        intro x
        simp only [q,a,Sentence.holds,Term.eval,Subst.zero]
        grind
      apply Late.iff
      apply Late.all o
      intro r _
      rw [cofinal_iff v o,Lin.eval,IntModule.neg_zsmul,IntModule.one_zsmul,Lin.eval]
      apply Late.iff
      apply Late.all o
      intro s hs
      rw [ih (ts.map (shift 1)) (show (ts.map (shift 1)).length < (t::ts).length by simp)]
      apply exists_congr
      intro x
      rw [addBox_iff _ _ _ _ _ _ hs.1,obs_shift,List.length_map]
      unfold q a
      grind

end EH26.Valued
