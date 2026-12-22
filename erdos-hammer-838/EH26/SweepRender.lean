module

public import EH26.SweepPairs
public import EH26.SweepScalar

/-! Reify the common and private witnesses of the actual EH25 terminal
goal into two existential blocks, including pairs in increasing order. -/

@[expose] public section
namespace EH26.Sweep.Scalar
open EH25.SweepCodes EH25.SweepOrder
variable {F A D U Z B C S W V T : Type} {o : Ops F}

/-- A finite tuple names every element. The representation can be
many-to-one and the tuple may have dimension zero. -/
structure Names (F X : Type) where
  dim : Nat
  unpack : Vec F dim → X
  onto : ∀ x, ∃ v, unpack v = x

/-- Input reification at the local level only. T is a symbolic saved
record. It can for instance hold a list of polynomial terms. The
field-independent local answer update is used verbatim. -/
structure Render (p : Spec A D U Z B C S W V) (o : Ops F) (T : Type) where
  move : Names F Z
  common : Names F W
  privateVal : Names F V
  replies : Enum B
  legal : ∀ u a c b, Decidable ((p.moves.game u).legal a c b)
  eval : Env F → T → S
  start : U → T
  up : T → T
  save : U → A → C → T → Vec Term move.dim → B → T
  init_ok : ∀ e u, eval e (start u) = p.moves.startS u
  up_ok : ∀ {k d} (M : Matrix F k d) e t, eval (extend o M e) (up t) = eval e t
  save_ok : ∀ e u a c t z b, eval e (save u a c t z b) =
    (p.moves.game u).save a c (eval e t) (move.unpack (Term.values o e z)) b
  unary : Unary A D U → C → T → Vec Term common.dim → Vec Term privateVal.dim → Sentence
  binary : Edge A D → U → U → C → C → T → T →
    Vec Term common.dim → Vec Term privateVal.dim → Vec Term privateVal.dim → Sentence
  unary_ok : ∀ e u c t w v, (unary u c t w v).holds o e ↔
    p.tests.unary u c (eval e t) (common.unpack (Term.values o e w))
      (privateVal.unpack (Term.values o e v))
  binary_ok : ∀ e edge u u' c c' t t' w v v', (binary edge u u' c c' t t' w v v').holds o e ↔
    p.tests.binary edge u u' c c' (eval e t) (eval e t') (common.unpack (Term.values o e w))
      (privateVal.unpack (Term.values o e v)) (privateVal.unpack (Term.values o e v'))

end EH26.Sweep.Scalar
