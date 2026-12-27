# Exact judicious bipartitions of uniform hypergraphs

For a fixed integer $r\ge4$, let $H$ consist of $m$ distinct $r$-element subsets of a finite set $V$. There is a threshold $M(r)$ such that whenever $m\ge M(r)$, some $A\subseteq V$ satisfies

$$
\max\{e(A),e(V\setminus A)\}\le m/2^r,
\qquad e(B)=|\{S\in H:S\subseteq B\}|.
$$

[Scott.exact_bipartition](Solution.lean) joins the individual ranks 4–93, certified intervals and the large-rank proof. The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

[Challenge](Challenge.lean) states the full target independently in Mathlib terms. The threshold is independent of the vertex type. A finite set of finite sets enforces simplicity. The two counts are integers and Lean compares them with the same real quotient. The partition need not be a bisection. We allow isolated vertices and empty parts. The claim gives neither an explicit threshold nor a classification of small exceptions.

## Question and proof

Béla Bollobás and Alexander D. Scott asked for the bound for every edge count and every $r\ge3$ in [Conjecture 9, author copy p. 19](https://people.maths.ox.ac.uk/scott/Papers/hyperjud.pdf#page=19). Scott suggested finitely many exceptions immediately after [Conjecture 4.4, printed p. 113](https://people.maths.ox.ac.uk/scott/Papers/bccsurvey.pdf#page=19). We treat that qualification for fixed ranks at least four. Each family uses at most $rm$ nonisolated vertices, so bounded edge count gives only finitely many types up to relabelling and isolated vertices.

The expected count in either color of a fair random coloring is $m/2^r$. The difficulty is attaining the two bounds simultaneously. The [proof outline](informal-proof.md) explains how a strict saving for traces handles a vertex of linear degree and how two perturbations handle the other case.

## Sources and provenance

[Yang and Zeng, p. 2](https://arxiv.org/pdf/2612.39569v1#page=2) point out that the Fano plane refutes the unrestricted conjecture at rank three. Its seven triples force at least one internal edge, exceeding $7/8$. Their Theorem 1.3 gives a stronger estimate for sufficiently many triples. Neither result concerns the ranks proved here. We adapt their pivotal-vertex calculation in Lemmas 2.5 and 2.7. Our trace argument uses the random greedy order attributed to [Pluhár](https://doi.org/10.1002/rsa.20267), as described by [Grill and Linzmayer, §2](https://arxiv.org/abs/2403.05674v3). The [dense theorem of Wu and Hou](https://doi.org/10.1007/s10878-017-0153-x) allows a sublinear error under a density hypothesis. [Hu and Xu, Theorem 1.4](https://doi.org/10.1016/j.disc.2026.115349) allow an additional half maximum degree on one side. See [formalization.yaml](formalization.yaml) for source roles.

Related formalizations give asymptotic bounds for [rank four](https://github.com/wispiANt/lean-proofs/tree/6af2a86f1d0a9388c62f449014dc23251c5522af/bollobas-scott-mixed-partition) and [rank five](https://github.com/wispiANt/lean-proofs/tree/17a43fbefcac5901573da2367b536625dfbef534/judicious-five-uniform). Their additive errors need not vanish. The [weighted meeting theorem](https://github.com/wispiANt/lean-proofs/tree/458e988ba2ba9354a36d182e75af5ff11b6ea472/bollobas-thomason) gives at most $m/(r+1)$ internal edges per side for two classes and uniform edges of unit weight. This is weaker than $m/2^r$ in our range. A bound on the total number of internal edges also need not control each side separately. None of these projects is imported. We make no priority claim.

| Files | Origin and changes |
| --- | --- |
| Challenge, Solution, LowerRanks, UpperRanks | Statement and assembly written for this project. |
| Exact reduction, weighted trace library and checker | Project proofs in Lean and Mathlib. The reduction adapts the mathematical identity cited above. The common trace and list lemmas are shared across ranks. |
| Batch, MidRank, ExactLow and Six certificates | Project-generated rational data and Lean proofs. The generators were low.py (4–5), six.py (6), emit.py (7), plan.py (8–29 and 50), mid_plan.py (30–49), mid_emit.py (51–93) and batch.py (intervals from 94). They proposed parameters and subdivision trees. All required comparisons are checked in Lean. |
| Lake files | Project configuration for the pinned Mathlib release. |

The `single.py` labels in the data headers for ranks 7–29 and 50 identify the shared proposal family. The table lists the generation drivers used before packaging and optimization.

Some Lean comments preserve section, appendix, theorem, lemma and equation labels from earlier derivations. These labels refer to material outside this package. In particular, “Theorem 2” refers to the trace estimate specialized here to equal probabilities and a common law. The earlier names `TwoColours.exact_input` and `TwoColours.of_hubBound` describe antecedents of [ExactSplit.trace_of_weighted](ExactLowInput.lean) and [ExactSplit.large](ExactHubs.lean). Comments describing remaining or unresolved estimates mark intermediate proof obligations discharged elsewhere in the library.

The scripts used to search for witnesses are outside this package. The inputs were the rank or interval, mesh resolution and, for planned ranks, a subdivision plan. The checked Lean files contain the complete witnesses. No search program is needed for verification.

## Verify

Lean v4.37.1 and [Mathlib 58f6e1ab](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) are pinned. From the [repository root](https://github.com/wispiANt/lean-proofs), with the CI dependencies installed, run

```sh
(cd scott-exact && lake exe cache get)
scripts/check-challenge.sh scott-exact
(cd scott-exact && lake build)
python3 -I scripts/axiom-probe.py scott-exact
scripts/verify-comparator.sh scott-exact
```

The single placeholder in Challenge is the independent specification for Comparator. Solution imports only the proof library. The statement uses the same theorem name and type in both files. Comparator checks the proof against the statement with Lean, con-ron and NanoDa.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
