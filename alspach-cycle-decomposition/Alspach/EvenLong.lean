module

public import Alspach.EvenDefs

@[expose] public section

/-!
# Even-order statement of Long Lemma 3.4 (statement only; proved in EvenL34)

Bryant-Horsley 2009 (Long) §3 for `n` even: the `(M)*`-packing carries a 1-factor `F` and its
leave is `evenLeave F P`. This is the odd statement `LongLemma34` (LongSwitch)
with `IsPacking (completeEdges V) P` replaced by `IsEvenPacking F P`, `leave` by `evenLeave`,
and the new packing allowed a new 1-factor `F'` (V Lemma 24 gives `F' ∈ {F, π(F)}`). It is a
`Prop` here, proved in EvenL34 by transferring the odd proof.

A `K₆` example (matching `{aA, bB, cC}`, triangle `abc`, leave split both as `(ABC, aBcAbC)`
and `(BaCA, BCbAc)`) is an input for it.
-/

namespace Alspach

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- **Long Lemma 3.4**, `n` even. -/
def EvenLongLemma34 : Prop :=
  ∀ (F : Finset (Sym2 V)) (P : List (List V)) (A₁ A₂ : List V), IsEvenPacking F P →
    IsDecomp (evenLeave F P) [A₁, A₂] → A₁.length < A₂.length →
    2 ≤ (A₁.toFinset ∩ A₂.toFinset).card →
    ∃ (F' : Finset (Sym2 V)) (P' : List (List V)) (D₁ D₂ : List V), IsEvenPacking F' P' ∧
      P'.map List.length = P.map List.length ∧ IsDecomp (evenLeave F' P') [D₁, D₂] ∧
      D₁.length = A₁.length + 1 ∧ D₂.length + 1 = A₂.length ∧
      (D₁.toFinset ∩ D₂.toFinset).card = (A₁.toFinset ∩ A₂.toFinset).card

end Alspach
