module

public import BM.Statement
public import EH26.FieldTree

@[expose] public section

/-! Do not project contradictory branches created by repeated tests of
the same symbolic polynomial. Only identical syntax is identified. -/
namespace EH26.Sweep.Scalar.Field.Tree

theorem same_iff (p q : Term) : same p q = true ↔ p = q := by
  induction p generalizing q <;> cases q <;> simp_all [same,and_assoc]

variable {F A : Type} {o : Ops F} (g : Ground o) (e : Env F)

theorem run_prune (m : Known) (t : Tree A)
    (h : ∀ p s, m p = some s → g.sgn (p.eval o e) = s) :
    run g e (prune m t) = run g e t := by
  induction t generalizing m with
  | leaf => rfl
  | ask p f ih =>
    rw [prune,run_ask]
    cases hm : m p with
    | some s => rw [h _ _ hm]; exact ih s m h
    | none =>
      simp only [run_ask]
      apply ih
      intro q s hs
      unfold insert at hs
      split at hs
      · rename_i hp
        rw [← (same_iff ..).mp hp]
        exact Option.some.inj hs
      · exact h _ _ hs

end EH26.Sweep.Scalar.Field.Tree
