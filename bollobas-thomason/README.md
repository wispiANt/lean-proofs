# Partitions meeting many edges in every class

For a finite hypergraph with $m≥1$ edges of size $r≥1$, one can colour the vertices with $r$ colours so that **every colour meets at least $rm/(2r-1)$ edges**. The complete $r$-graph on $2r-1$ points shows that the fraction is sharp. The proof allows repeated edges and isolated vertices.

For $m=0$ the meeting inequality holds for any colouring if empty classes are allowed. The Lean theorem assumes $m≥1$ because it also requires every colour to occur, which is impossible on fewer than $r$ vertices.

This proves the conjecture of Béla Bollobás and Andrew Thomason stated in [Scott, §4.2, Conjecture 4.7, printed p. 114](https://people.maths.ox.ac.uk/scott/Papers/bccsurvey.pdf#page=20) for $r≥3$ and in [Bollobás and Scott, abstract and p. 2](https://people.maths.ox.ac.uk/scott/Papers/3uniform.pdf) for $r≥1$. Rank one is immediate and rank two follows from a maximum cut.

Béla Bollobás and Alex Scott also conjectured in [Problems and results on judicious partitions, p. 16](https://people.maths.ox.ac.uk/scott/Papers/judprob.pdf#page=16) that for fixed $r,k≥2$ every $r$-uniform hypergraph admits a partition into $k$ classes each meeting at least $(1-(1-1/k)^r-o(1))m$ edges as $m$ grows. The leading coefficient is the expected fraction for a single class under independent uniform vertex colouring. The conjecture is false. We formalize an elementary counterexample for $r=3$, $k=4$.

## Results

The declarations in [Solution.lean](Solution.lean) use the namespace `BollobasThomason`. A colour meets an edge if at least one of its vertices has that colour. Each edge index counts once per colour it meets.

| Declaration | Conclusion |
| --- | --- |
| `bound` | The uniform bound above, with a surjective colouring and the denominator cleared. |
| `mixed` | For $k≥2$, edge sizes $h_e≥k$ and nonnegative real weights of positive sum, each of $k$ nonempty classes meets weight at least $C=\sum_e w_e h_e/(h_e+k-1)$. |
| `optimality` | For all $r≥1$ the complete example has $\binom{2r-1}r>0$ distinct edges. The bound is attained and every colouring has a class meeting at most that many edges times $r/(2r-1)$. |
| `characterization` | Under the mixed hypotheses the optimum minimum equals $C$ exactly when every positive-weight edge has size $k$, and exactly $2k-1$ vertices occur in positive-weight edges, all with equal weighted degree. |
| `finiteStar` | On a centre and $N≥2$ leaves take the $\binom N2$ triples through the centre. In every four-colouring a class omitting the centre meets fraction at most $5/9+2/(9(N-1))$. |
| `counterexample` | Such simple stars have arbitrarily many edges and can force a deficit of at least $1/64$ from $37/64$. The asymptotic assertion fails. |
| `surveyFalse` | The negation alone, at rank three and four colours. Even empty classes are allowed. This example does not settle the restriction $k≤r$. |

See the [proof](informal-proof.md) and [metadata](formalization.yaml). The solution uses finite sums. Section 6 describes separate random-order estimates proved in the library. The seven results above do not depend on those estimates.

## Context and provenance

**Earlier bounds.** The [Bollobás–Scott manuscript, Lemma 2, pp. 4–5](https://people.maths.ox.ac.uk/scott/Papers/3uniform.pdf#page=4) already gives the coefficients $h/(h+1)$ for edges of size $h≥2$ in an unweighted bipartition, with a separate term $(m_1-1)/3$ for the number $m_1$ of singleton edges. Haslegrave proved $3m/5$ for triples in [Theorem 16](https://arxiv.org/abs/0911.0563v1) and bounds allowing repetitions, including $rm/(3r-4)$ for $r≥4$, in [Theorem 5](https://arxiv.org/abs/1701.05855v1). For simple triples in three classes [Spink and Tiba, Theorem 1.1](https://arxiv.org/abs/1810.01731v1) give asymptotic coefficient $19/27$. Lin and Zeng give $37m/64-O(m^{8/9})$ for [simple four-graphs in four classes, Theorem 1.10](https://arxiv.org/abs/2610.19800v1), which implies the Bollobás–Thomason bound for sufficiently large $m$. Their [weighted uniform bound, Theorem 1.2](https://arxiv.org/abs/2611.13660v1) gives a fraction $(11-\sqrt{13})/18$ for $r≥2$.

**Earlier obstruction.** [Ma and Yu, author manuscript, pp. 2–3](https://yu.math.gatech.edu/Papers/new2sets.pdf#page=2) give a graph star in which some pair of three classes spans at least $m/2$ edges. By their complement identity the remaining class meets at most $m/2$, below the proposed $5m/9$. This already disproves the universal asymptotic assertion. The triple star in this package uses a different pair of parameters.

**Related Lean work.** [Google DeepMind](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2611.13660/JudiciousPartitions.lean#L46) states the simple-family conjecture with a placeholder. [shaivsaga](https://github.com/shaivsaga/formal-math-shelf/blob/a8a5134fcd93555c2f250a28d88a53df8576947f/results/judicious/Solution.lean#L347) proves degree-restricted simple cases, sometimes with stronger coefficients. The metadata gives the declarations and related graph results. These comparisons are based on source inspection. The proofs here do not rely on these developments. Mathematical novelty and formal priority remain unsettled.

| Files | Origin and licence |
| --- | --- |
| `BollobasThomason.lean`, `BollobasThomason/*.lean` | Project proof and definitions, Apache-2.0. No vendored Lean code. |
| `Challenge.lean`, `Solution.lean` | Project interfaces, Apache-2.0. Challenge copies the statement definitions and has seven deliberate placeholders. Solution imports only the proved library. |
| Lake dependency | [Mathlib at 58f6e1ab](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), Apache-2.0, imported unchanged. |

## Verify

Use Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the [repository root](https://github.com/wispiANt/lean-proofs) on Linux with elan, Bubblewrap, Python and PyYAML installed, run

```sh
python3 -I scripts/check-lean-sources.py
(cd bollobas-thomason && lake exe cache get)
scripts/check-challenge.sh bollobas-thomason
(cd bollobas-thomason && lake build)
python3 -I scripts/axiom-probe.py bollobas-thomason
scripts/verify-comparator.sh bollobas-thomason
```

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
