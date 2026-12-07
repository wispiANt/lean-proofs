module

public import Baranyai

public section

/-!
# Proved solution

Comparator checks that the declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proof is the root-level `baranyai` in
`Baranyai/Final.lean`.
-/

namespace Baranyai

theorem baranyai (n k t : ℕ) (a : Fin t → ℕ)
    (ha : ∑ i, a i = n.choose k) :
    ∃ label : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → Fin t,
      let edges := (Finset.univ : Finset (Fin n)).powersetCard k
      let parts := fun i => edges.attach.filter (fun e => label e = i)
      ∀ i, (parts i).card = a i ∧
        ∀ v : Fin n,
          let d := ((parts i).filter (fun e => v ∈ e.val)).card
          d = (k * a i) / n ∨ d = (k * a i + n - 1) / n :=
  _root_.baranyai n k t a ha

end Baranyai
