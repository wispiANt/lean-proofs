# Baranyai's theorem with prescribed class sizes

Proof outline for the Lean formalization in this folder, 2026-12-07. The theorem is
classical; this note only explains the route the formalization takes.

## 1. Statement

Let n, k, t be natural numbers and a₁, …, a_t natural numbers with a₁ + ⋯ + a_t = C(n, k).
Then the k-subsets of an n-set X can be split into classes E₁, …, E_t with |Eᵢ| = aᵢ such that
for n > 0, in each class every vertex lies in ⌊k aᵢ / n⌋ or ⌈k aᵢ / n⌉ sets of Eᵢ. When n = 0
there is no degree condition.

This is Baranyai's theorem (Z. Baranyai, *On the factorization of the complete uniform
hypergraph*, 1975) in the form of Theorem 4 of A. E. Brouwer and A. Schrijver, *Uniform
hypergraphs*, in A. Schrijver (ed.), *Packing and Covering in Combinatorics*, Mathematical Centre Tracts 106, Mathematisch Centrum, Amsterdam, 1979, pp. 39–73, with multiplicity s = 1. For n > 0, since the degrees in class i sum to k aᵢ, "every
degree is the floor or the ceiling of k aᵢ / n" is the same as "the degrees differ by at most one".
For 0 < k and 0 < n with k dividing n, taking all class sizes equal to n/k gives a factorization into perfect matchings.

## 2. The induction

We specialize Brouwer and Schrijver's vertex-removal proof of Theorem 11 (§3.6, pp. 62–63) to one
uniform layer and organize the induction by adding vertices. The forward induction for the divisible
case is presented in van Lint and Wilson, *A Course in Combinatorics*, 2nd ed., Ch. 38, where they
credit Brouwer and Schrijver.

For n = 0 the class sizes alone determine the assignment: the unique empty edge goes in the unique
size-one class if k = 0, and there are no edges otherwise. Assume n > 0 below.

A *stage m* is a table M(j, S): how many members of class j currently hold the partial set
S ⊆ {0, …, m − 1}. Write Dⱼ = k aⱼ, qⱼ = ⌊Dⱼ / n⌋, cⱼ = ⌈Dⱼ / n⌉, degⱼ(x) for the number of
members of class j whose set contains x, and Pⱼ for the total size of the sets of class j.
The stage is *good* when:

1. every held set lies inside {0, …, m − 1} and has at most k elements;
2. each such S with |S| ≤ k is held, over all classes, exactly C(n − m, k − |S|) times;
3. class j has aⱼ members in all;
4. qⱼ ≤ degⱼ(x) ≤ cⱼ for every placed vertex x < m;
5. qⱼ (n − m) ≤ Dⱼ − Pⱼ ≤ cⱼ (n − m).

When m < n, condition 5 says the degree still to be placed in class j averages between qⱼ and cⱼ over the
remaining n − m vertices. It does not follow from 1–4 and must be carried.

**Start.** At m = 0 every member of class j holds the empty set. Condition 2 is
∑ aⱼ = C(n, k), and condition 5 is qⱼ n ≤ Dⱼ ≤ cⱼ n.

**Step m → m + 1.** Put x(j, S) = M(j, S) (k − |S|) / (n − m). For |S| < k, the binomial identity
r C(N, r) = N C(N − 1, r − 1), with N = n − m and r = k − |S|, and condition 2 give the integer column
sum ∑ⱼ x(j, S) = C(N − 1, r − 1); for |S| = k it is zero, and no copy gains m. The row sum ∑_S x(j, S) is
(Dⱼ − Pⱼ) / (n − m). The matrix rounding lemma (every real matrix has an integer rounding
whose entries, row sums and column sums are each the floor or the ceiling of the original)
gives integers y(j, S). If M(j, S) > 0, condition 2 gives k − |S| ≤ n − m; if M(j, S) = 0,
x(j, S) = 0. Thus rounding gives 0 ≤ y(j, S) ≤ M(j, S); add vertex m to y(j, S) of the members of
class j that hold S. Column sums are integers, so exactly the column sum of copies of S gain m, and
Pascal's rule then gives condition 2 at m + 1.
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
