# A negative answer to Problem 2.12 of Friedgut, Kuperwasser, Samotij and Schacht for s = 3, r = 2

## The question

Friedgut, Kuperwasser, Samotij and Schacht (*Sharp thresholds for Ramsey properties*, Forum
Math. Sigma 14 (2026), e32, doi:10.1017/fms.2026.10178; arXiv:2207.13982) ask in Problem 2.12:

> Does assumption (A4), with r = 2, imply that Ω(p_H) is a lower bound on the threshold for
> r-colourability of every nonclustered sequence of s-uniform hypergraphs, provided that s ≥ 3?

In arXiv:2207.13982v1 the ending reads "on the threshold for every non-clustered sequence of
s-uniform hypergraphs, provided that s = 3?" The journal adds "for r-colourability" and allows
s ≥ 3. The example with s = 3 and r = 2 answers both.

Here H_p = H[V_p], where V_p keeps each vertex independently with probability p, and
p_H = (v(H)/e(H))^{1/(s−1)}. For s = 3, *nonclustered* (Definition 2.2) means Δ₁(H) = O(e/v) and
Δ₂(H) = o(p_H · e/v). Assumption (A4) with r = 2 says: for every fixed k, with probability tending
to 1, V_{p_H} contains no set W of at most k vertices such that H[W] is not 2-choosable from [2].
Since the only 2-element list from [2] is [2] itself, this means H[W] is not 2-colourable.

**Answer for s = 3, r = 2: no.** We give a nonclustered sequence of 3-uniform hypergraphs that
satisfies (A4) and probabilities p = o(p_H) at which H_p is, with probability tending to 1, not
2-colourable. So no threshold for 2-colourability is Ω(p_H).

## Construction (parameter t ≥ 2)

**Tile.** On five vertices a, b, z, u, w take all ten triples except {a, b, z}. In a proper
2-colouring some colour class has at least 3 vertices, and the only triple allowed to be
monochromatic is {a, b, z}; so {a, b, z} is one colour class and in particular c(a) = c(b). If any
one vertex is deleted, the remaining triples have a proper colouring with any prescribed colours on
a and b (finite check).

**Chain.** Take vertices x₀, …, x_t and, for each i < t, a tile on x_i, x_{i+1} and three new
vertices. Add the triple {x₀, x₁, x_t}. This has b = 4t + 1 vertices and 9t + 1 triples. In a
proper 2-colouring all x_i get the same colour (tile by tile), so {x₀, x₁, x_t} is monochromatic:
the chain is not 2-colourable. If any one vertex is deleted, it becomes 2-colourable: choose a
tile j containing the deleted vertex, give x_i colour 1 if i > j and colour 0 otherwise, and extend
inside each tile (tile j has lost a vertex, every other tile sees equal colours on its two
x-vertices). The closing triple sees colour 0 on x₀ and colour 1 on x_t.

**Padding.** Add a disjoint Latin-square system on 3t vertices {0, 1, 2} × Z_t with the t² triples
{(0, i), (1, j), (2, i + j)}. Every vertex has degree t, two vertices lie in at most one common
triple, and colouring row 0 one colour and rows 1, 2 the other colour is proper.

**Block and family.** A block is a chain plus a padding: 7t + 1 vertices and t² + 9t + 1 triples.
H_t is N = t^b disjoint copies of the block. It is simple and 3-uniform.

## Verification

1. **Nonclustered.** e/v = (t² + 9t + 1)/(7t + 1) ≥ t/7. Degrees are at most max(t, 13) and
   codegrees at most 4. So Δ₁ = O(e/v), and p_H · e/v = √(e/v) → ∞, so Δ₂ ≤ 4 = o(p_H · e/v).
2. **Colourability of samples.** A vertex sample induces a 2-colourable subhypergraph if and only
   if it contains no whole chain: a whole chain is not colourable; otherwise each chain misses a
   vertex and is colourable by vertex-criticality, and the paddings are colourable.
3. **(A4).** A set of fewer than b vertices cannot contain a whole chain, so every induced
   subhypergraph on at most k vertices is 2-colourable once b = 4t + 1 > k. The probability in
   (A4) is then exactly 0.
4. **Failure below p_H.** By 2 and independence across copies,
   P(H_p not 2-colourable) = 1 − (1 − p^b)^N. At p = 2/t, N p^b = 2^b, so this is at least
   1 − exp(−2^b) → 1. Meanwhile p_H = √(v/e) ≥ √(7/(t + 9)), so p = 2/t = o(p_H).

The Lean statement leaves the sequence and the probabilities existential; the proof instantiates it with t = n + 2 and p = 2/(n + 2).

## What this does and does not show

- It answers Problem 2.12 as printed for s = 3 and r = 2. Since the problem asks about every
  s ≥ 3, one counterexample at s = 3 gives a negative answer to the question as stated; other
  values of s are not treated.
- The hypergraphs are disjoint unions of copies and are **not vertex-transitive**. The paper's main
  theorem assumes symmetry (A1); Problem 2.12 does not, and this example does not address the
  vertex-transitive case.
- The minimal obstructions have size b ≈ log N / log log N: unbounded, but only logarithmic in the
  number of vertices, and the codegree condition holds with a margin of only √t. The authors
  suggest strengthening nonclusteredness so that Δ_t ≪ p_H^{t−1} e/v hides a polynomial factor
  in v(H). This construction does not meet that strengthened condition and does not address
  that version.

## Relation to earlier work

- The problem is motivated, in the source paper, by Nenadov and Steger [NS, Lemma 3.1, p. 135] and by
  Nenadov, Person, Škorić and Steger [NPSS, Meta-Theorem]. The paper's main theorem
  (Theorem 2.1) proves a sharp threshold under assumptions (A1)–(A5), including symmetry (A1).
- On the strengthened condition the journal version says: "It is not unlikely that one can extend the methods from subsection 7.4 and from the subsequent works [17, 18] to prove the statement under this strengthened assumption." References [17] and [18] are [KS] and [KSW] below.
  That version is not addressed here.
- The example is consistent with the paper's Theorem 1.17: when Δ₂ = O(1), H_p is 2-choosable
  with probability tending to 1 for p ≤ c · v^{−1/2}. Here v ≥ t^{4t+1}, so v^{−1/2} is far below
  p = 2/t.
- The construction is elementary and the answer may be folklore. Our literature search (works
  citing the paper, arXiv, MathOverflow, GitHub, formal-conjecture collections and the Palomar
  registry, December 2026) found no earlier answer to Problem 2.12; this is not a claim of
  priority.

## References

- [FKSS] E. Friedgut, E. Kuperwasser, W. Samotij, M. Schacht, Sharp thresholds for Ramsey
  properties, Forum Math. Sigma 14 (2026), e32, doi:10.1017/fms.2026.10178; arXiv:2207.13982.
- [NS] R. Nenadov, A. Steger, A short proof of the random Ramsey theorem, Combin. Probab.
  Comput. 25 (2016), 130–144, doi:10.1017/S0963548314000832.
- [NPSS] R. Nenadov, Y. Person, N. Škorić, A. Steger, An algorithmic framework for obtaining
  lower bounds for random Ramsey problems, J. Combin. Theory Ser. B 124 (2017), 1–38,
  doi:10.1016/j.jctb.2016.12.007.
- [KS] E. Kuperwasser, W. Samotij, The list-Ramsey threshold for families of graphs, Combin.
  Probab. Comput. 33 (2024), 829–851, doi:10.1017/S0963548324000245.
- [KSW] E. Kuperwasser, W. Samotij, Y. Wigderson, On the Kohayakawa–Kreuter conjecture, Math.
  Proc. Cambridge Philos. Soc. 178 (2025), 293–320, doi:10.1017/S0305004125000143.
