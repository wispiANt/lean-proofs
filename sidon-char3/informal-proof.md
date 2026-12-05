# Missing differences of a maximum Sidon set in characteristic 3

**Theorem.** Let V be a vector space over 𝔽₃ with |V| = n², and let S ⊆ V be a Sidon set with
|S| = n. Then T = {0} ∪ {v ≠ 0 : v is not a difference of two elements of S} is a subgroup of V.

A set S is *Sidon* if a nonzero difference a − b (a, b ∈ S) determines a and b.

The proof has two steps. Step 1 holds in every abelian group of odd order n² and reduces the
subgroup property to a parity condition. Step 2 checks the parity condition in characteristic 3.
The Lean proof follows these steps (`SidonChar3/Basic.lean`: `sub_notMem_diffs_of_parity`, then
`midpoint_even` and `missing_add_subgroup`).

## Setup

Let G be an abelian group of odd order n², and S ⊆ G a Sidon set with |S| = n. Write
D = {a − b : a, b ∈ S, a ≠ b} for the nonzero differences and T = G ∖ D.

- By the Sidon property the n² − n ordered pairs (a, b) with a ≠ b give distinct differences, so
  |D| = n² − n and |T| = n.
- 0 ∈ T, and T = −T because D = −D.

For x ∈ G let c(x) be the number of ways to write x = s + t with s ∈ S and t ∈ T, and let
f(x) = #{s ∈ S : 2s − x ∈ S}. Counting all pairs (s, t) gives Σₓ c(x) = |S|·|T| = n².

## Step 1: odd counts force a subgroup

**Lemma 1.** If x ∈ S then c(x) = 1. If x ∉ S then c(x) ≡ n − f(x) (mod 2).

*Proof.* If x ∈ S, then x − s ∈ D for every s ∈ S with s ≠ x, so only s = x (with t = 0) counts.

Let x ∉ S. Call s, s′ ∈ S partners if s + s′ − x ∈ S. A point s ∈ S has a partner exactly
when x − s ∈ D. In that case the partner is unique: x − s = s′ − b with s′, b ∈ S, and the
Sidon property fixes s′ and b. The relation is symmetric, so it splits the points s with
x − s ∈ D into pairs {s, s′} with s ≠ s′, and fixed points s = s′, of which there are f(x). The
remaining points, with x − s ∈ T, number c(x). Hence n = c(x) + f(x) + (an even number). ∎

**Proposition 2.** If f(x) is even for every x ∉ S, then T is a subgroup of G.

*Proof.* Since n is odd, Lemma 1 makes every c(x) odd, so c(x) ≥ 1 for every x. The counts sum
to n² = |G|, so c(x) = 1 for every x: each x ∈ G is s + t in exactly one way.

Now let u, v ∈ T and suppose u − v ∈ D, say u − v = a − b with a, b ∈ S and a ≠ b. Then
b + u = a + v gives two different representations of the same element, a contradiction. So
T − T ⊆ T. Since 0 ∈ T, T is a subgroup. ∎

## Step 2: the parity condition in characteristic 3

Let V be a finite 𝔽₃-vector space with |V| = n², and S ⊆ V Sidon with |S| = n. Then |V| is a
power of 3, so n is odd and Step 1 applies.

**Lemma 3.** For every x ∉ S, f(x) is even.

*Proof.* Let L = {s ∈ S : 2s − x ∈ S} and σ(s) = 2s − x. Since 3 = 0 in V,
σ(σ(s)) = 4s − 3x = s, so σ is an involution of L. A fixed point would satisfy s = 2s − x, so
s = x ∈ S, which is impossible. So σ pairs up the elements of L, and |L| = f(x) is even. ∎

Lemma 3 and Proposition 2 prove the theorem.

## Remarks

- In Lean the subgroup is stated as {v | v = 0 ∨ v ∉ S − S}, with S − S the set of all
  differences a − b (a, b ∈ S); this is the set T above.
- Consequence (not formalized): when V = 𝔽₃^{2k}, T has 3^k elements, so it is a k-dimensional
  subspace, and S is a (3^k, 3^k, 3^k, 1) relative difference set relative to T. Hence S is,
  after a linear change of coordinates, the graph of a planar function 𝔽₃^k → 𝔽₃^k (Pott,
  Schmidt and Zhou, arXiv:1401.3294).
- The argument does not extend to all odd primes: in 𝔽_p² with p > 3 the map s ↦ 2s − x is not
  an involution, and the corresponding statement is Eberhard and Manners' Conjecture 5.3.
