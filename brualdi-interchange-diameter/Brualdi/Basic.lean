module

public import Mathlib

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ}

/-- P x and N x list the in-neighbors and out-neighbors of column x. -/
def Arc (P N : Fin c → Finset (Fin r)) :
    (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → Prop
  | .inl i, .inr x => i ∈ P x
  | .inr x, .inl i => i ∈ N x
  | _, _ => False

noncomputable def rowCount (P : Fin c → Finset (Fin r)) (i : Fin r) : ℝ :=
  ((Finset.univ.filter (fun x => i ∈ P x)).card : ℝ)

noncomputable def imbalance (P N : Fin c → Finset (Fin r)) : ℝ :=
  ((∑ i, |rowCount P i - rowCount N i|) +
    ∑ x, |((P x).card : ℝ) - ((N x).card : ℝ)|) / 2

noncomputable def totalLength (P N : Fin c → Finset (Fin r))
    (L : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ) : ℝ :=
  ∑ x, ((∑ i ∈ P x, L (.inl i) (.inr x)) +
        (∑ i ∈ N x, L (.inr x) (.inl i)))

end BipartiteFeedback
