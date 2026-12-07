module

public import Mathlib

@[expose] public section

/-!
# Baranyai's theorem with prescribed class sizes

Baranyai (1975): for any sizes `a₁, …, a_t` with `a₁ + ⋯ + a_t = C(n, k)`, the `k`-subsets of an
`n`-set can be split into classes of sizes `a₁, …, a_t` so that in each class every vertex lies
in either `⌊k aᵢ / n⌋` or `⌈k aᵢ / n⌉` of its sets. This is Theorem 4 of A. E. Brouwer and
A. Schrijver, *Uniform hypergraphs* (CWI, https://ir.cwi.nl/pub/10105/10105D.pdf, printed p. 56)
with multiplicity `s = 1`. When `k ∣ n`, taking every `aᵢ = n / k` gives the classical case:
the complete `k`-uniform hypergraph splits into perfect matchings (parallel classes).

Encoding. The vertex set is `Fin n`; the edges are the `k`-subsets (`powersetCard k`). A
labelling `label` assigns each edge one class in `Fin t`; class `i` is the fibre `parts i`.
Classes may be empty. For `n > 0`, `(k * a i) / n` is the floor of the average degree and
`(k * a i + n - 1) / n` its ceiling (natural division).
-/

namespace Baranyai

/-- **Baranyai's theorem** with prescribed class sizes, allowing empty classes. -/
theorem baranyai (n k t : ℕ) (a : Fin t → ℕ)
    (ha : ∑ i, a i = n.choose k) :
    ∃ label : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → Fin t,
      let edges := (Finset.univ : Finset (Fin n)).powersetCard k
      let parts := fun i => edges.attach.filter (fun e => label e = i)
      ∀ i, (parts i).card = a i ∧
        ∀ v : Fin n,
          let d := ((parts i).filter (fun e => v ∈ e.val)).card
          d = (k * a i) / n ∨ d = (k * a i + n - 1) / n := by
  sorry

end Baranyai
