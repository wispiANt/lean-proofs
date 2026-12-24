# Splitting binary divisible point sets

[Sascha Kurz, *Divisible Codes*, v5, Conjecture 11.13, printed p. 100](https://arxiv.org/pdf/2112.11763v5#page=103)
asks for a positive integer function $f(r)$ tending to infinity such that every
binary $2^r$-divisible set of $f(r)(2^{r+1}-1)$ points splits into $f(r)$
pairwise disjoint $(r+1)$-spaces. Here $r$ is positive and dimension means
vector dimension.

[`Kurz.conjecture_11_13`](Solution.lean) proves this statement.
The key stronger result, [`Kurz.eventual_splitting`](Kurz.lean), fixes **any**
positive multiplier $d$ and proves splitting for every sufficiently large $r$.
The threshold is independent of the ambient dimension. The proof gives no
practical small threshold. See the [additive proof](informal-proof.md).

## Reading the statement

[Challenge.lean](Challenge.lean) imports only mathlib. Each binary point has
one nonzero vector. The set excludes zero, and every linear functional must
be nonzero on a multiple of $2^r$ elements. The zero functional contributes
the empty test. For every nonzero vector the number of selected subspaces
containing it is exactly one on the set and zero off it. Thus the subspaces
can meet only at the origin. Extending the function to zero leaves the limit
unchanged. Its value there is immaterial.

## Proof map

| Step | Lean files |
| --- | --- |
| Statement and intermediate estimates | [Statement](Kurz/Statement.lean), [Basic](Kurz/Basic.lean) |
| Walsh transforms, lattice and restricted second moment | [Spectral](Kurz/Spectral.lean), [Moment](Kurz/Moment.lean) |
| Energy, sumsets and span size | [Energy](Kurz/Energy.lean) |
| Annihilator refinement and rounding | [Walsh](Kurz/Walsh.lean), [Extraction](Kurz/Extraction.lean) |
| Overlap, exhaustion and exact partition | [Intersection](Kurz/Intersection.lean), [Exhaustion](Kurz/Exhaustion.lean), [Partition](Kurz/Partition.lean) |
| Multiplicity one, thresholds and selection | [One](Kurz/One.lean), [Kurz](Kurz.lean), [Growth](Kurz/Growth.lean) |

## Verify

Use Lean `v4.36.0` and [mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
From this directory run

```sh
lake exe cache get
lake build
lake comparator
```

In a checkout with the [repository verification scripts](https://github.com/wispiANt/lean-proofs/tree/3c9c45236276d1ed277e35fb9083cb11ceba0690/scripts)
and this folder named `kurz`, run from the [repository root](https://github.com/wispiANt/lean-proofs)

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb kurz/formalization.yaml
bash scripts/verify-comparator.sh kurz
```

The comparator script runs the bundled NanoDa and con-ron kernels as well.
Only the challenge statement has a proof hole. The solution and the uniform
theorem use `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and credit

Sascha Kurz posed Conjecture 11.13 in [*Divisible Codes*, chapter 11](https://arxiv.org/pdf/2112.11763v5#page=101).
The one-space case is Lemma 11.2. [`Kurz.simplex`](Kurz.lean) gives a separate
Walsh transform proof of its binary case for every positive $r$. Lemma 11.6
covers two spaces over $\mathbb F_2$ for $r\ge 2$. Kurz reports an enumeration
for three spaces at $r=4$ and asks about all $r\ge 4$ in Exercise 11.12.
[Heinlein, Honold, Kiermaier, Kurz and Wassermann](https://arxiv.org/abs/1703.08291)
discuss exceptions for three spaces at $r=1,2,3$.

For an example of why the multiplier matters at small $r$, take the five
basis vectors of $\mathbb F_2^5$ and their sum. The six vectors sum to zero,
so every linear functional has even weight. No two distinct members sum to
a third, so these six points cannot split into two projective lines.
Thus $d=2$ fails at $r=1$, where the proof can use $d=1$.

The proof for fixed $d$ uses the Balog–Szemerédi–Gowers theorem,
Plünnecke–Ruzsa bounds and Ruzsa covering. The coding definitions in [PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/InformationTheory/Coding)
give related weight and partial spread formulations. We use direct point counts.

| Local files | Source and changes | Licence |
| --- | --- | --- |
| `Kurz.lean`, `Kurz/*.lean`, mathematical content of `Challenge.lean` and `Solution.lean` | Written for this proof. The challenge repeats the three statement definitions verbatim. | [Apache-2.0](LICENSE) |
| Lake layout, challenge and solution structure, `comparator.json`, metadata structure and `LICENSE` | [PalomarTemplate 0b86903f](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0). Replaced sample theorem, library, metadata and toolchain pins. Lake generated the manifest. | [Apache-2.0](LICENSE) |
| `PaperLib/Combinatorics/Additive/{BalogSzemerediGowers,CommonEnergy,PlunneckeRuzsa}.lean`, `PaperLib/LICENSE` | Google DeepMind, [formal-papers 6fbdced1](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Additive). All three Lean files are unmodified. `PaperLib/LICENSE` copies the [repository-root licence](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/LICENSE) unchanged. | [Apache-2.0](PaperLib/LICENSE) |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean statement and proof. The literature search was limited and no priority claim is made.

No human mathematical review is claimed.
