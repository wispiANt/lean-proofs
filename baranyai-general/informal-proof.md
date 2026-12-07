# Baranyai's theorem with prescribed class sizes

Proof outline for the Lean formalization in this folder, 2026-12-07. The theorem is
classical; this note only explains the route the formalization takes.

## 1. Statement

Let n, k, t be natural numbers and a₁, …, a_t natural numbers with a₁ + ⋯ + a_t = C(n, k).
Then the k-subsets of an n-set X can be split into classes E₁, …, E_t with |Eᵢ| = aᵢ such that
in each class every vertex lies in ⌊k aᵢ / n⌋ or ⌈k aᵢ / n⌉ sets of Eᵢ.

This is Baranyai's theorem (Z. Baranyai, *On the factorization of the complete uniform
hypergraph*, 1975) in the form of Theorem 4 of A. E. Brouwer and A. Schrijver, *Uniform
hypergraphs* (CWI), with multiplicity s = 1. Since the degrees in class i sum to k aᵢ, "every
degree is the floor or the ceiling of k aᵢ / n" is the same as "the degrees differ by at most one".
When k divides n and every aᵢ = n / k, every degree is 1: each class is a perfect matching.

## 2. The induction

Brouwer and Schrijver (Theorem 11) remove one vertex at a time. The formalization runs the same
argument in the other direction, adding the vertices 0, 1, …, n − 1 one at a time; this is the
form van Lint and Wilson (Chapter 38) use for the k | n case.

A *stage m* is a table M(j, S): how many members of class j currently hold the partial set
S ⊆ {0, …, m − 1}. Write Dⱼ = k aⱼ, qⱼ = ⌊Dⱼ / n⌋, cⱼ = ⌈Dⱼ / n⌉, degⱼ(x) for the number of
members of class j whose set contains x, and Pⱼ for the total size of the sets of class j.
The stage is *good* when:

1. every held set lies inside {0, …, m − 1} and has at most k elements;
2. each such S with |S| ≤ k is held, over all classes, exactly C(n − m, k − |S|) times;
3. class j has aⱼ members in all;
4. qⱼ ≤ degⱼ(x) ≤ cⱼ for every placed vertex x < m;
5. qⱼ (n − m) ≤ Dⱼ − Pⱼ ≤ cⱼ (n − m).

Condition 5 says the degree still to be placed in class j averages between qⱼ and cⱼ over the
remaining n − m vertices. It does not follow from 1–4 and must be carried.

**Start.** At m = 0 every member of class j holds the empty set. Condition 2 is
∑ aⱼ = C(n, k), and condition 5 is qⱼ n ≤ Dⱼ ≤ cⱼ n.

**Step m → m + 1.** Put x(j, S) = M(j, S) (k − |S|) / (n − m). By condition 2 and Pascal's rule,
the column sum ∑ⱼ x(j, S) is C(n − m − 1, k − |S| − 1), an integer; the row sum ∑_S x(j, S) is
(Dⱼ − Pⱼ) / (n − m). The matrix rounding lemma (every real matrix has an integer rounding
whose entries, row sums and column sums are each the floor or the ceiling of the original)
gives integers y(j, S). Since k − |S| ≤ n − m, each y(j, S) ≤ M(j, S); add vertex m to y(j, S)
of the members of class j that hold S. Column sums are integers, so exactly
C(n − m − 1, k − |S| − 1) copies of S gain m, and condition 2 holds at m + 1 by Pascal's rule.
The new degree dⱼ of vertex m rounds (Dⱼ − Pⱼ)/(n − m), which by condition 5 lies in [qⱼ, cⱼ];
so qⱼ ≤ dⱼ ≤ cⱼ, and the same arithmetic keeps condition 5 at m + 1.

**End.** At m = n, condition 2 says each k-set is held exactly once and no other set is held.
Label each k-set by the class that holds it. Condition 3 gives the class sizes and condition 4
the degrees.

## 3. Where each part is in Lean

- `Baranyai/Rounding.lean`: the matrix rounding lemma (`Baranyai.rounding_fintype`), via integral
  max flow. Adapted from Juan Pablo Traverso Gianini's Apache-2.0 code (see README.md).
- `Baranyai/Step.lean`: conditions 1–5 (`BaranyaiStep.Good`), the start, the step and the
  induction (`BaranyaiStep.exists_good`), with the rounding lemma as a hypothesis.
- `Baranyai/Final.lean`: the end of the induction and the labelling (`baranyai`).
