# Bounded missed multiplicity under switching on trees

**Partial answer to [Problem 1.6, p. 5](https://arxiv.org/pdf/2609.27046v1#page=5).**
There exist a finite set $F$ of real numbers and a natural number $C$ such that every finite tree admits one vertex signing with both properties below.

* Every non-main eigenvalue of the switched adjacency matrix belongs to $F$.
* The sum of the algebraic multiplicities of those non-main eigenvalues is at most $C$.

Both constants are independent of the tree. An eigenvalue is main if some eigenvector has nonzero coordinate sum. A miss of multiplicity seven costs seven. The bound also applies to the one- and two-vertex trees. For trees of order at least three, Akbari, Kumar, Mohar and Pragada ask for **zero** misses. That question and the connected regular case remain outside this result. The proof gives no useful numerical estimate of $C$.

[Challenge](Challenge.lean) states the result. [Solution](Solution.lean) proves it as `TreeSwitch.bounded_missed_multiplicity`. The vertex set is `Fin n`, which represents every finite tree up to relabelling. A sign is a unit of the integers. For the diagonal sign matrix $D$, [Switch.lean](TreeSwitch/Switch.lean) identifies the entries of $DAD$, proves characteristic polynomial invariance and proves equality of the entire multiset of misses with the non-main roots of $DAD$. The filter in `missed` retains all copies of each failed root of the original characteristic polynomial.

## Why one signing works

[The informal proof](informal-proof.md) explains the weighted count of ordered pairs sharing an active coordinate. This estimate controls obstructions from large rational factors. A fixed reserve of coordinates separates small supports from the other demands, which concern high multiplicity. Both types of demand enter the same feasibility argument. The [assembly](TreeSwitch/Assembly.lean) and [reduction](TreeSwitch/Reduction.lean) state their inputs explicitly. [Obstruction.lean](TreeSwitch/Obstruction.lean) discharges the last input.

## Background and credit

The broader conjecture is due to [Akbari, França, Ghasemian, Javarsineh and de Lima](https://doi.org/10.1016/j.laa.2020.04.029). The question used here is the tree part posed by [Akbari, Kumar, Mohar and Pragada](https://arxiv.org/abs/2609.27046v1), whose Theorem 1.4 bounds missed multiplicity by $O(n/(\log n)^{1/4})$ for general graphs of order $n$. Theorem 1.5 counts distinct values separately. [Shao and Yuan](https://arxiv.org/abs/2106.07878v3) treat harmonic trees in Section 2. [Dong](https://doi.org/10.5281/zenodo.23070713) proves zero misses for trees of diameter at most four other than the single edge. There are also [results for families of diameter five](https://github.com/claude-make-no-mistakes/diameter-five-switching/tree/7f9602fdd9c2dab5826bed8664aafa9734f09503).

The [switching notes in Cinna Davis’s AI-assisted collection](https://github.com/1337isnot1337/solved-conjectures/tree/66011b0f6f3f049f730395861fbfef963a824fca/results/switching-main-eigenvalues) give a signing hitting all eigenvalues with rational square on trees other than the single edge. Their [rank criterion, Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/66011b0f6f3f049f730395861fbfef963a824fca/results/switching-main-eigenvalues/KOSZUL.md) gives a possibly different signing. If $s$ counts simple integer eigenvalues, at most $\lfloor s/2\rfloor$ eigenvalues are missed, all simple integers. The edge estimate following the theorem gives $O(n^{1/3})$ misses on trees. For maximum degree at most $D$, the spectrum lies in $[-D,D]$, so the integers in that interval and the bound $D$ already suffice. Here the same $F$ and $C$ work across all degrees and diameters. We do not show that the misses are simple integers.

We adapt the support argument in SQUARES.md, which credits the essential-cover principle of [Linial and Radhakrishnan](https://doi.org/10.1016/j.jcta.2004.07.012). Our proof freezes coordinates outside one support and handles the reserved coordinates explicitly. We also use the [rational grouping idea](https://github.com/1337isnot1337/solved-conjectures/blob/c4de2be0cd812830d22ab6d7217967eeafef4d06/research/switching-main-eigenvalues/README.md#2-rational-spectral-grouping), proving it by a rank-one update.

## Provenance

| Files | Source and changes |
| --- | --- |
| Challenge, Solution, TreeSwitch and all files under TreeSwitch/ | Project proofs and definitions, Apache-2.0. Target, Potential, Pivot and Closing were developed as standalone lemmas and reorganized into modules. No third-party Lean files were copied. |
| Lake configuration and comparator.json | Project configuration following the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0). Lake generated the manifest. |
| Imported library | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0. The manifest pins its dependencies. |
| Related statements and infrastructure | [DeepMind’s per-paper formalization](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2609.27046/Papers/arxiv_2609_27046), [PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/c08757b1306869250cd489f94b650f049d74646b) were consulted for comparison. No imports. See [metadata](formalization.yaml) for declarations. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Verify

Use Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this folder run

```sh
lake exe cache get
lake build
```

The only intentional hole is the statement in Challenge. From the [repository root](https://github.com/wispiANt/lean-proofs), with the verification dependencies installed, run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb tree-switching/formalization.yaml
python3 -I scripts/axiom-probe.py tree-switching
./scripts/verify-comparator.sh tree-switching
```
