# Nonequivalent abelian squares in a word

An abelian square consists of two adjacent nonempty words with the same letter counts. Count two squares only once if their letter counts agree. Write SQ(n, σ) for the maximum count over length n words on σ available letters.

For every σ ≥ 2, **SQ(n, σ) grows faster than n^(3/2)**. In fact, for every real s below log 6 / log 3, SQ(n, σ) ≥ n^s for all sufficiently large n. For n ≥ 2 one can use c(s)n^s with a positive constant independent of σ. Taking s = 8/5 suffices to refute both proposed bounds.

* Kociumaka, Radoszewski, Rytter and Waleń posed [Hypothesis 7.1, p. 12](https://arxiv.org/pdf/1604.02238v1#page=12). `AbelianSquares.abelianClauseUniform_false` refutes the abelian clause. The proof also rules out alphabet-dependent constants. The order-preserving and parameterized clauses are outside this result.
* Fici, Mignosi and Shallit restate the upper bound in [Conjecture 28, p. 17](https://arxiv.org/pdf/1701.00948v3#page=17). `AbelianSquares.conjecture28_false` rules out any eventual O(n√n) bound for every fixed σ ≥ 2.

Gabriele Fici recorded the upper bound in [Dagstuhl Reports 4(3), §3.5, Conjecture 3, p. 36](https://doi.org/10.4230/DagRep.4.3.28) and credited Wojciech Rytter with also proposing it in a personal communication. Fici and Mignosi stated it again in [Conjecture 2, p. 11](https://arxiv.org/pdf/1506.03562v1#page=11). Kociumaka et al. already proved a binary Ω(n^(3/2)) lower bound in Theorem 2.6. Their Theorem 3.3 gives a general upper bound of (n−1)^(11/6) for positive n, and Theorem 3.6 gives O(n√n) for words with O(√n) constant blocks.

**The growth exponent.** For a finite set of real pairs (a,b) with distinct differences, let N be the largest number of distinct first coordinates, second coordinates or sums. Let C be the infimum of α for which every such set has size at most N^α. This specializes [Katz and Tao, Definition 3.1](https://arxiv.org/pdf/math/0102135v1) to slopes 0, 1 and ∞. Allowing a constant factor gives the same infimum.

For each fixed σ ≥ 2, `AbelianSquares.exponent_eq_ktExponent` proves that log SQ(n, σ) / log n tends to C. The package proves log 6 / log 3 ≤ C ≤ 2. These bounds do not determine C. The conditional estimate SQ(n, σ) ≤ (n−1)^α for admissible α and σ ≥ 1 adapts Theorem 3.3 of Kociumaka et al. The Lean argument does not establish admissibility of 11/6. The explicit word construction adapts [Katz and Tao’s example, p. 2](https://arxiv.org/pdf/math/9906097v3#page=2), which they credit to a variant of Ruzsa’s construction. See the [argument](informal-proof.md) and [all twenty statements](Challenge.lean). Priority is unknown.

**Related formalizations.** The numerical bounds on C overlap with [singletaps’ real sum–difference result](https://github.com/singletaps/ghz-sum-difference/blob/348dfa8d259eea6f2dc232f8eeb45b8e52c987c4/lean/Public.lean) and its elementary upper bound. The lower bound there is stronger, log₂(2√3). Choosing one pair per difference converts the restricted-difference formulation to the injective one without increasing N. Several projects also give stronger upper bounds, including [the bound 414/227](https://github.com/math-optimization-problems/c3b-kakeya-sum-difference/blob/f085c8f90ddfc68273feee05b121a921342d963b/upper-bound-lean/Solution.lean). These results concern C. Relating C to finite words still requires both the prefix estimate and the construction from projection examples. See [the metadata](formalization.yaml) for the relevant declarations and related word definitions. Comparisons are based on source inspection.

## Provenance

| Files | Origin and changes |
| --- | --- |
| `Challenge.lean`, `Solution.lean`, `AbelianSquares.lean`, `AbelianSquares/*.lean` | Original Lean proofs and definitions for this project, packaged with public module imports and exposed sections. No external proof files incorporated. |
| `lakefile.toml`, `lean-toolchain`, `comparator.json`, `lake-manifest.json` | Project configuration and Lake dependency lock. The lock records transitive revisions. Regenerate with `lake update` using the pinned toolchain and Mathlib tag in a separate copy. |
| `README.md`, `formalization.yaml`, `informal-proof.md` | Written for this package following the [repository layout](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter). |

The [repository root](https://github.com/wispiANt/lean-proofs) supplies the Apache-2.0 license. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) is an Apache-2.0 dependency.

## Verify

Use Lean `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository root run

```sh
ruby scripts/validate-formalization.rb abelian-squares/formalization.yaml
python3 -I scripts/check-lean-sources.py
(cd abelian-squares && lake exe cache get)
scripts/check-challenge.sh abelian-squares
(cd abelian-squares && lake build)
python3 -I scripts/axiom-probe.py abelian-squares
scripts/verify-comparator.sh abelian-squares
```

Only Challenge contains deliberate placeholders. Comparator permits propext, Classical.choice and Quot.sound.

## Credit and review

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus (version 5.6) and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

Only Lean comments changed in the formalization inputs. They clarify monotonicity, the parameterized clause and the origin of the digit example. The accompanying documents also clarify the proof and related work. The independent reviews were separate from development checks. No human review is claimed.
