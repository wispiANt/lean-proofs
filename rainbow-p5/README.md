# Rainbow paths of length four in four colours

For four simple graphs on the same $n$ vertices, maximize the smallest edge count subject to having no path on five distinct vertices whose four edges come from distinct graphs. The graphs may share edges. With $s=\sqrt2$ and $\tau=153-108s$, the answer lies within $12n$ of $\tau n^2/2$. Dividing by $\binom n2$ gives the limiting density $\tau$.

[Antoniuk, Grzesik, Prorok and Ruciński](https://arxiv.org/pdf/2608.25079v2#page=26) pose the limiting density equality as Conjecture 36. They give the lower bound in Figure 9. The linear error estimate is additional. Choose disjoint sets $A_1,A_2,A_3$ of size $\lfloor n/(3+2s)\rfloor$ and let $B$ be the complement of their union. The paper's fourth graph, indexed by 0 here, is the clique on that union. For $1\le i\le3$, graph $i$ consists of separate cliques on $A_i$ and $B$.

The [proof](informal-proof.md) assigns local types to vertices, checks a quartic inequality to concentrate the mass on four types and bounds the cost of moving to the rounded construction.

## Statements

[Challenge.lean](Challenge.lean) imports only Std. It gives the definitions and six statement holes. [Solution.lean](Solution.lean) proves the same six statements in namespace `RainbowP5`. The ordered field is arbitrary, with $s^2=2$ and $s\ge0$.

| Declaration | What it proves |
|---|---|
| `conjecture36` | Both finite bounds for every $n$, including zero. |
| `density` | Both binomial bounds with error $\varepsilon>0$ once $\varepsilon(n-1)\ge25$. |
| `maximum` | At total mass $3+2s$ the maximum minimum quadratic form on the 64 types equals 9. |
| `equality` | Exactly the four core configurations attain 9, expressed through integrals of indicator functions. |
| `vectorEquality` | At the same total mass, nonnegative weights are optimal iff after relabeling the weights at 2, 7, 23 and 52 equal $1,1,1,2s$ respectively. All other weights vanish. |
| `stability` | If the system is rainbow-path-free, $n>0$, $D\ge0$ and every doubled edge count is at least $\tau n^2-D$, a single colour permutation and rounded partition require at most $18{,}000{,}000(D+144n)$ unordered pair edits per colour. |

The equality classification concerns compressed weights. The graph stability estimate implies $o(n^2)$ edits per colour when $D=o(n^2)$. It does not classify exact finite extremizers.

For the finite and binomial bounds, every free system has a colour meeting the upper bound and a single free example meets the lower bound in every colour. Over the reals the cutoff gives the usual limit by taking the finite maximum and using a smaller positive tolerance.

### Label order

The “pilot's survivor order” in the two definitions of `shape` ([Challenge](Challenge.lean#L177) and [Vector](RainbowP5/Vector.lean#L42)) means the zero-based list returned by `types()` in [the original enumeration](scripts/verify.py#L34-L51). Here “pilot” refers to the original implementation of the enumeration. It orders nonempty palettes by increasing bit mask, then stars by centre 0 to 3 and triangles by omitted colour 0 to 3. It repeatedly removes the first row dominated on all remaining columns in all colours. The 64 survivors retain their order. [The table generator](scripts/generators/generate.py) uses this list for every matrix and permutation. Its labels 2, 7 and 23 have palettes {0,1}, {0,2} and {0,3} with star centre 0. Label 52 has palette {1,2,3} and triangle 123. All data needed to reproduce the order are included.

## Verify

Use the pinned Lean 4.37.0 toolchain. The mathematical development uses only Std, so no Mathlib revision or cache is needed. Run these commands from the package root on Linux with Python 3.10 or later and Bubblewrap installed. Start from a fresh checkout for Comparator.

```sh
export LEAN_NUM_THREADS=4
python3 -I scripts/check-lean-sources.py
python3 -B scripts/check_generated.py
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), use the following checks with PyYAML installed for the axiom probe. Run the isolated statement check before building. Use a clean checkout for the last command.

```sh
python3 -I scripts/check-lean-sources.py
scripts/check-challenge.sh rainbow-p5
(cd rainbow-p5 && lake build)
python3 -I scripts/axiom-probe.py rainbow-p5
scripts/verify-comparator.sh rainbow-p5
```

The package also provides `bash scripts/verify-comparator.sh` for standalone use from the package root. The script registers the bundled con-ron and NanoDa checkers alongside Lean's kernel. It uses a temporary copy of [comparator.json](comparator.json). The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the six statements in Challenge have deliberate holes. The checked-in library contains all finite witnesses. The build and independent checks can each take tens of minutes.

## Related work

[Im, Kim, Lee and Seo](https://arxiv.org/abs/2312.15956v1), Theorems 1.1–1.3, give general results on existence, optimization and algebraicity for rainbow densities, including trees. Here we compute the four-colour value for this path. The source paper's Theorem 5 assumes a complete union, whereas here a pair may be absent from every graph. Priority is unknown.

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Combinatorics/ExtremalGraphTheory/RainbowSubgraph.lean) defines `SimpleGraph.HasRainbowCopy` for graph families. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/Arxiv/2312.15956/RainbowTuranDensity.lean) states tree algebraicity with an incomplete proof at the linked revision. Neither project is imported here.

## Provenance

The authors of the paper posed the problem and supplied Figure 9. We adapt the construction and prove the upper bound, the optimizer description and stability. The mathematical code and integer data are from this project's own development. The package uses the [Apache 2.0 licence](LICENSE).

| Files | Origin and changes |
|---|---|
| `RainbowP5/*.lean`, `RainbowP5.lean`, `Solution.lean`, `Challenge.lean` | Project proofs organized into public modules under RainbowP5, with a separate statement file. Explicit nonzero witnesses and inline proofs keep the definitions identical in separate modules. |
| `RainbowP5/Tables.lean`, projection in `Raw.lean` | Project generators `scripts/generators/generate.py` and `compress.py` use the permission rule from `scripts/verify.py` and the 802 weights in `scripts/certificate.txt`. |
| `RainbowP5/Generated/*.lean` | Project generator `scripts/generators/sweep.py` splits the 64-label test into 189 slice files, 16 symmetry files and two assembly modules. The generator check above regenerates the data in memory and in a temporary directory and compares it to the shipped files. |
| `LICENSE`, `lean-toolchain`, `scripts/check-lean-sources.py`, `scripts/verify-comparator.sh` | [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0), Apache 2.0. Only the shell script changed, omitting the cache command specific to Mathlib. |
| Other scripts, configuration, metadata and documentation | Prepared by the project. The [informal proof](informal-proof.md) explains how the certificate relates to the formal inequalities. Run `python3 -B scripts/verify.py` for the additional orbit calculation. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.
