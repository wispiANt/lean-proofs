# Fractional packings of transitive 4-tournaments

Research note, 2026-12-07.

## Abstract

Let ν₄*(T) be the fractional packing number of transitive 4-tournaments (TT4) in a tournament T, and let
f(n) be its minimum over n-vertex tournaments. We prove that every n-vertex tournament has

  ν₄*(T) ≥ (3/4)·(C(n,2) − t₇(n)),

where t₇(n) is the number of edges of the balanced complete 7-partite (Turán) graph. We also prove
f(n) = C(n,2) − t₇(n) exactly for every n ≤ 16. Both results are formalized in Lean 4 (Section 5). The proof
deletes a seven-set of minimum cover weight and uses an eight-vertex local lemma, checked by exact rational
LP certificates for every marked eight-vertex tournament.

For each tournament, the integral and fractional TT4 packing numbers differ by o(n²) by Kabiya–Yuster, Corollary 2.2, a specialization of Nutov–Yuster, Theorem 1.2. Corollary 2.3 gives the corresponding comparison of the minima. Thus every n-vertex tournament has at least (3/56)n² − o(n²) arc-disjoint TT4s. This
improves the lower bound 113/3000 of Kabiya and Yuster (2008, Proposition 4.3) to 3/56. The upper bound
1/14 (Yuster 2004; Kabiya–Yuster, Section 4.1) is unchanged. The transfer is not formalized.

This is the TT4 member of the same family as our fractional transitive-triple package
(`fractional-tt3-packing`), which proves the TT3 analogue ν₃*(T) ≥ C(n,2) − t₃(n) for every n.

## 1. Definitions and statements

A *tournament* T on vertex set V, |V| = n, has exactly one of the arcs uv, vu for every two distinct
vertices. A *TT4* is a four-set Q of vertices on which T is transitive. A TT4 is determined by its vertex
set, and its six arcs are the arcs of T inside Q.

A *fractional TT4 packing* is a weight w(Q) ≥ 0 on each TT4 Q such that, for every arc e, the TT4s
containing e have total weight at most 1. ν₄*(T) is the largest total weight. The integral packing number
ν₄(T) is the same maximum with w restricted to {0, 1}, so ν₄(T) ≤ ν₄*(T). Write

  f(n) = min over n-vertex T of ν₄*(T),  ν₄(n) = min over n-vertex T of ν₄(T),
  g(n) = C(n,2) − t₇(n) = Σᵢ C(pᵢ, 2),

where p₁, …, p₇ are the part sizes of the balanced 7-partition of n. The constant in question is

  c₄ = liminf ν₄(n)/n².

The bounds below hold for the liminf, and so for the limit wherever it exists.

**Theorem 1 (main bound).** For every tournament T on n vertices, ν₄*(T) ≥ (3/4)·g(n).

**Theorem 2 (exact values).** For every n ≤ 16, f(n) = g(n). The minimum is attained by a balanced blow-up
of the quadratic-residue tournament QR₇.

**Corollary (asymptotic; informal).** c₄ ≥ 3/56.

*Proof of the corollary.* g(n) = n²/14 − O(n), so Theorem 1 gives f(n) ≥ (3/56)n² − O(n). Kabiya–Yuster,
Corollary 2.3, compares the minima over n-vertex tournaments and gives ν₄(n) ≥ f(n) − o(n²). Hence
ν₄(n) ≥ (3/56)n² − o(n²). ∎

**Bound comparison.**

| | lower bound on c₄ | upper bound on c₄ |
|---|---|---|
| Kabiya–Yuster 2008 | 113/3000 ≈ 0.0377 (Prop. 4.3) | 1/14 ≈ 0.0714 (Section 4.1; Yuster 2004) |
| this note | **3/56 ≈ 0.0536** | 1/14 (unchanged) |

## 2. Proof of Theorem 1

### 2.1 Duality

By LP duality ν₄*(T) = τ₄*(T), the minimum of Σₑ yₑ over *fractional TT4 covers*: weights y ≥ 0 on the
arcs with y(Q) := Σ_{e ⊂ Q} yₑ ≥ 1 for every TT4 Q. Only the direction "every cover costs ≥ b implies a
packing of value ≥ b" is needed, together with weak duality.

### 2.2 The local lemma L(0) ≥ 3/4

For a cover y and a vertex set X, write y(X) for the weight on arcs inside X, and y(v, X) for the weight on
arcs between v and X.

**Local lemma.** Let T be a tournament on 8 vertices, v a vertex, S = V ∖ {v}, and y a fractional TT4 cover
of T such that y(S) ≤ y(V ∖ {u}) for every vertex u (S has minimum inside weight among the seven-sets; ties
allowed). Then y(v, S) ≥ 3/4.

*Proof (computer-assisted, exact).* For fixed (T, v) this is an LP: minimize y(v, S) subject to y ≥ 0, the
TT4 rows y(Q) ≥ 1 and the seven swap rows y(V ∖ {u}) − y(S) ≥ 0. A feasible dual solution of value ≥ 3/4
proves the bound by weak duality. Every marked 8-tournament is isomorphic to a pair (T₇, N), with T₇ one of
the 456 isomorphism classes of 7-tournaments and N ⊆ V(T₇) the out-neighbourhood of v. For all
456 × 128 = 58,368 such pairs an exact rational dual of value ≥ 3/4 was found (HiGHS, then an exact
rational check). The bound is tight: the minimum 3/4 is attained, for example by QR₇ with a twin of one
vertex. ∎

### 2.3 Deletion and induction

Let y be an optimal cover of an n-vertex tournament T, n ≥ 8. Choose a seven-set S of minimum y(S), and let
R = V ∖ S, r = n − 7. For each v ∈ R, the restriction of y to S + v is a cover of T[S + v], and the global
minimality of S gives every swap row of the local lemma (each S − u + v is a seven-set of V). So
y(v, S) ≥ 3/4. The restriction of y to R is a cover of T[R], so y(R) ≥ f(r). The arc sets inside S, between
each v ∈ R and S, and inside R are disjoint, hence

  ν₄*(T) = Σₑ yₑ ≥ y(R) + Σ_{v∈R} y(v, S) ≥ f(n − 7) + (3/4)(n − 7).

Adding seven vertices adds one to each balanced part, so g(n) − g(n − 7) = Σᵢ pᵢ(n − 7) = n − 7, and g(n) = 0
for n ≤ 7. Strong induction gives f(n) ≥ (3/4) g(n). ∎

Only L(0) ≥ 3/4 and the minimum-inside rule are used for Theorem 1; Section 3 is needed only for the exact
values.

## 3. Proof of Theorem 2

Yuster (2004, §4) gives the blow-up of the unique TT4-free seven-vertex tournament (the quadratic-residue tournament). Kabiya–Yuster (2008, §4.1) observe that it also bounds fractional packings. We formalize that construction as the upper-bound half of the exact result.

**Upper bound.** Let B be the balanced blow-up of QR₇: parts by residue mod 7, the QR₇ orientation between
parts, any orientation inside parts. QR₇ contains no TT4, so every TT4 of B has two vertices in one part
and therefore an arc inside a part. Weight 1 on the g(n) arcs inside parts is a cover, so ν₄*(B) ≤ g(n).

**Lower bound, n ≤ 16.** The charged local lemma: under the hypotheses of Section 2.2,
9·y(v, S) + y(S) ≥ 9, equivalently L(1/9) ≥ 1 for L(α) = min (y(v, S) + α·y(S)). It is proved in the same
way, with exact duals for all 58,368 marked cases. With r = n − 7 ≤ 9 and y(S) ≥ 0,

  y(S) + Σ_{v∈R} y(v, S) ≥ Σ_{v∈R} (y(v, S) + y(S)/9) ≥ r,

so f(n) ≥ f(n − 7) + (n − 7) for 8 ≤ n ≤ 16, and f(n) ≥ g(n) by induction. ∎

For α ≥ 0, the two lower bounds and the feasible pairs (y(v, S), y(S)) = (1, 0) and (3/4, 9/4) give
L(α) = min(1, 3/4 + 9α/4). Summing this uniform local bound with α = 1/r gives rL(1/r) = min(r, (3r + 9)/4),
which falls short of r for r ≥ 10. So this one-step payment estimate alone does not give the exact
recurrence when n > 16.

## 4. Conjecture F4 and data

**Conjecture F4.** For every n, f(n) = C(n,2) − t₇(n). It would give c₄ = 1/14.

Its integral analogue is immediate: every 8-tournament contains a TT4 (by Stearns's bound; see also Reid–Parker 1970), so the arcs not hit by an integral
TT4 cover form a K₈-free graph, and Turán's theorem gives τ₄(T) ≥ C(n,2) − t₇(n). Conjecture F4 says the
fractional cover τ₄* never drops below this bound.

| n | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|
| f(n) = g(n) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 11 |

Supporting computations (HiGHS; rational certificates for the reported census minimizers):
- The numerical scan of all 198,944 isomorphism classes on 4 through 9 vertices found one minimizer up to
  isomorphism for each of n = 8 and n = 9 (QR₇ with one or two doubled vertices); their values were
  certified exactly.
- Known before: f(n) = g(n) for n ≤ 8 (Stearns's bound gives a TT4 in every 8-tournament; Reid–Parker 1970 show that QR₇ is the unique TT4-free 7-tournament up to isomorphism) and f(10) = 3
  (Kabiya–Yuster, by computer). Theorem 2 also covers n = 9 and 11 ≤ n ≤ 16.
- For equal-part blow-ups of base tournaments on at most nine vertices, we numerically tested covers with
  one common weight within each part and one between each pair of parts. The smallest coefficient of n²
  found in this model was 1/14, given by the QR₇ construction.
- For every fixed r ≥ 2, c₄ ≥ f(r)/(r(r − 1)): by subset averaging (Kabiya–Yuster, Lemma 2.4) for r ≥ 5,
  and trivially since f(r) = 0 for 2 ≤ r ≤ 4. This coefficient is at most g(r)/(r(r − 1)) < 1/14, so no
  single finite value reaches the conjectured constant by averaging.

## 5. Formalization (Lean 4 / Mathlib)

`Challenge.lean` states, in namespace `FracTT4`:
- `nu4Star_ge`: ν₄*(T) ≥ (3/4)(C(n,2) − t₇(n)), for every n and T (Theorem 1);
- `nu4Star_ge_exact`, `nu4Star_exact_attained`, `f_exact`: Theorem 2 for n ≤ 16. The public statements
  give the lower bound, an attaining tournament, and the exact minimum for n ≤ 16. The solution constructs
  the attaining tournament as a balanced QR₇ blow-up; its shape is not part of the public statement;
- `local8`: the local lemma of Section 2.2, over real covers.

ν₄*(T) is defined as a supremum over packings and f(n) as an infimum over tournaments; the library proves
the supremum is attained. The library proves LP duality in the needed direction by Hahn–Banach separation,
the deletion recurrence and the Turán arithmetic by hand. The local lemmas are proved by kernel-checked
certificates (`decide +kernel`): the extension tables show every labeled 7-tournament is a relabeling of one
of the 456 representatives, and the 2 × 58,368 dual certificates are checked by a computable checker whose
soundness (weak duality) is proved by hand. No `native_decide` is used. The axioms are propext,
Classical.choice and Quot.sound.

Not formalized: the transfer to integral packings (Kabiya–Yuster Corollaries 2.2–2.3) and hence the asymptotic
corollary c₄ ≥ 3/56; the census and blow-up data of Section 4.

## 6. Remarks on novelty

We checked forward citations of Kabiya–Yuster and of Yuster (2004) (OpenAlex, OpenCitations, Semantic
Scholar), arXiv, a web search, Lean/Isabelle/Coq searches, the openai/math index and the Palomar registry.
The 2018 thesis of Naia dos Santos cites Kabiya–Yuster only for vertex-disjoint tilings and has no TT4
packing content. As of 2026-12-08, our search found no earlier proof of an asymptotic arc-disjoint TT4 packing lower bound of at least 3/56, or of the exact minimum fractional TT4 packing number for n = 9 or 11 ≤ n ≤ 16. Novelty is not established; this is not a claim of priority. Google Scholar could not be queried.

## References

- M. Kabiya, R. Yuster, Packing transitive triples in a tournament, Annals of Combinatorics 12 (2008)
  291–306. https://math.haifa.ac.il/raphy/papers/tt3.pdf (Section 4.1, Proposition 4.3: the TT4 bounds;
  Corollaries 2.2–2.3: the integral–fractional transfer).
- R. Yuster, The number of edge-disjoint transitive triples in a tournament, Discrete Math. 287(1–3) (2004)
  187–191. doi:10.1016/j.disc.2004.07.005; author preprint https://arxiv.org/abs/math/0304180 (§4: the QR₇
  blow-up).
- R. Stearns, The Voting Problem, American Mathematical Monthly 66(9) (1959) 761–763.
  https://doi.org/10.1080/00029890.1959.11989405
- K. B. Reid, E. T. Parker, Disproof of a conjecture of Erdős and Moser on tournaments, J. Combin. Theory 9
  (1970) 225–238. https://doi.org/10.1016/S0021-9800(70)80061-8
- Z. Nutov, R. Yuster, Packing directed cycles efficiently, Discrete Applied Mathematics 155(2) (2007)
  82–91 (Theorem 1.2).
- T. Naia dos Santos, Large structures in dense directed graphs, PhD thesis, University of Birmingham, 2018.
- P. Turán, Egy gráfelméleti szélsőértékfeladatról [On an extremal problem in graph theory], Matematikai és
  Fizikai Lapok 48 (1941) 436–452. https://real-j.mtak.hu/7297/
