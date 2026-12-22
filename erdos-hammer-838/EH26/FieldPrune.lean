module

public import EH26.FieldTree

/-! Do not project contradictory branches created by repeated tests of
the same symbolic polynomial. Only identical syntax is identified. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Tree

def same : Term → Term → Bool
  | .int a, .int b => a == b
  | .var i j k, .var u v w => i == u && j == v && k == w
  | .add a b, .add c d | .mul a b, .mul c d => same a c && same b d
  | _, _ => false

theorem same_iff (p q : Term) : same p q = true ↔ p = q := by
  induction p generalizing q <;> cases q <;> simp_all [same,and_assoc]

abbrev Known := Term → Option Sign

def insert (m : Known) (a : Term) (s : Sign) : Known :=
  fun p => if same a p then some s else m p

def prune {A : Type} (m : Known) : Tree A → Tree A
  | .leaf a => .leaf a
  | .ask p f =>
    match m p with
    | some s => prune m (f s)
    | none => .ask p fun s => prune (insert m p s) (f s)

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
