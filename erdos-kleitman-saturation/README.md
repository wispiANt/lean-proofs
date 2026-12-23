# Erdős–Kleitman saturation with symmetric blocks

How small can a maximal family with no s disjoint members be? For s = r + 1 the conjectured minimum density is 1 − 2⁻ʳ. [EK.symmetric_threshold](Solution.lean) proves this lower bound for all sufficiently large r when the ground set splits into r blocks of size at least r and membership depends only on the counts in those blocks. It also classifies equality. This is a partial answer to Conjecture 3 of Bucić, Letzter, Sudakov and Tran. The block and size assumptions are restrictions introduced here.

## What the theorem says

Fix a finite set V with such a partition. The family consists of nonempty subsets. It contains no r + 1 pairwise disjoint members, and adding **any** omitted nonempty subset creates such a matching, even if the addition breaks symmetry. Count the empty subset among omissions. At most 2⁻ʳ of the whole power set is omitted. Equality holds exactly in these two cases.

* Every block has odd size. A set belongs precisely when it takes a strict majority of at least one block.
* There is a fixed block of size r. A set belongs precisely when it meets that block.

For a uniform lower bound n ≥ r on the block sizes, every equality family has the majority form if and only if n ≥ r + 1. The cutoff in r is uniform over V and all block sizes. No numerical crossover or unrestricted bound follows. See [the definitions](Challenge.lean) and [the proof](informal-proof.md).

## Sources and credit

Erdős and Kleitman asked the minimum question in [1970](https://users.renyi.hu/~p_erdos/1970-04.pdf) (§I₃, p. 148 and question 4°, pp. 152–153). In [1974](https://users.renyi.hu/~p_erdos/1974-09.pdf#page=5) they define the forbidden matching in §1.3 (p. 283) and ask problem (4) on p. 285. With k forbidden disjoint members the subtraction printed in both versions is 2ⁿ⁻ᵏ. We follow [Bucić, Letzter, Sudakov and Tran, Conjecture 3, p. 2](https://arxiv.org/pdf/1801.05471v3#page=2), subtracting 2ⁿ⁻⁽ˢ⁻¹⁾ on n points. Their Theorem 4 gives the general lower bound 1 − 1/s. Their Example 11 (p. 7) includes both constructions. Odd majorities are maximal intersecting. For the second construction distribute the points of the fixed block one per part and test for that point in each part. The converse here concerns the prescribed partition.

[Ge, Wang and Xu](https://arxiv.org/pdf/2603.18948v1) give an unrestricted lower bound (Theorem 1.2) and use equal odd majority blocks in Proposition 5.1. The related [Lean definition](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2603.18948/Papers/arxiv_2603_18948/Defs.lean) `Papers.arxiv_2603_18948.IsMatchingSaturated` uses indexed tuples. The empty set could repeat in that convention. Allowing it once with distinct members changes the question.

## Provenance

| Files | Origin and changes | License |
|---|---|---|
| Challenge.lean, Solution.lean, EK.lean, EK/*.lean, documentation | Local proof and exposition by wispiANt with AI assistance. No external Lean code vendored. | Apache-2.0 |
| lakefile.toml, lake-manifest.json, lean-toolchain, comparator.json | [Repository configuration](https://github.com/wispiANt/lean-proofs/tree/2b570e5911b9a1867135bd22fbdf597f0b06a04a/loomplanes) with package, library and target names changed. | Apache-2.0 |
| Imported library | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), unmodified Lake dependency | Apache-2.0 |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release. No human mathematical review is claimed.

## Verify

Use Lean v4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with PyYAML and bubblewrap installed, run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py erdos-kleitman-saturation
./scripts/verify-comparator.sh erdos-kleitman-saturation
```

Only Challenge contains a deliberate placeholder. Solution uses propext, Classical.choice and Quot.sound.
