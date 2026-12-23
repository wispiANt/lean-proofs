# Domatic bounds from forbidden double stars

How large a partition into dominating sets can minimum degree force? For each finite tree $H$ of diameter at most three, the answer grows without bound among finite nonempty simple graphs with no induced copy of $H$.

This proves **sufficiency in Conjecture 3**, posed by Quentin Chuet, Selma Djelloul, Hoang La, François Pirot and Hossein Zaredehabadi in [A Domatic Analogue of χ-Bounded Graph Classes and the Gyárfás–Sumner Conjecture](https://arxiv.org/pdf/2606.02030v1#page=2), p. 2. Their conjecture is an equivalence for connected $H$. They give the necessity argument, which lies outside this formalization. Their Theorems 4 and 6 already give bounds for stars and the four-vertex path. For split graphs excluding an induced $S(r,r)$ with $r\ge1$, Zixuan He’s abstract reports $\mathrm{DOM}(G)\ge\lfloor\delta/(8\ln\delta)\rfloor$ when $\delta\ge32r$.

## Results

Write $\delta$ for minimum degree. A dominating set meets each closed neighbourhood, and a total dominating set meets each open neighbourhood. On finite nonempty graphs the domatic number $\mathrm{DOM}$ is the largest number of pairwise disjoint dominating sets. For a positive number of classes one can distribute leftover vertices arbitrarily to obtain a partition.

The [statements](Challenge.lean) and [proofs](Solution.lean) use namespace `DomaticStars`. The first three results support the last. Here $r\ge1$ is an integer and $G$ excludes the induced double star $S(r,r)$, two adjacent centres each with $r$ private leaves.

| Declaration | Result |
|---|---|
| `theorem_one` | For integers $k\ge1$, if $\delta\ge4k\max(r,15+6\ln k+2\ln r)$, then $G$ has $k$ pairwise disjoint total dominating sets. |
| `corollary_two` | If $\delta\ge1$, then $\mathrm{DOM}(G)\ge\lfloor\delta/(32\ln\delta+4r+60)\rfloor$. |
| `domaticNumber_tendsto` | For each natural $m$ there is a threshold depending only on $r,m$ above which (including equality) $\mathrm{DOM}(G)\ge m$. |
| `conjecture_three_sufficiency` | For each finite tree $H$ of diameter at most three, some positive unbounded function $f$ satisfies $\mathrm{DOM}(G)\ge f(\delta)$ for all nonempty finite induced-$H$-free graphs. |

The [proof](informal-proof.md) uses an order on closed neighbourhoods to colour some vertices and leave at least half of each neighbourhood free. The order limits how often random choices at a free vertex can affect other vertices. A finite counting version of the Lovász local lemma finishes the colouring.

## Sources and provenance

The paper defines DOM-boundedness on pp. 1–2 and states the general local lemma in Theorem 8, p. 4. We adapt the ordering, near-containment, partial precolouring and local lemma strategy for split graphs described in Zixuan He's *A minimum-degree domatic bound for induced-double-star-free split graphs* ([DataCite abstract](https://api.datacite.org/dois/10.5281/zenodo.24700575)). The abstract presents this stronger split-graph estimate as an answer to Problem 3. We had access only to the abstract and neither verified nor assumed its bound.

The earlier public draft [*Coloring neighborhoods without double stars*](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/071cd17c30690af11c8fb33f5a132f20beae30d3/research/open-problem-sprint/double-stars/DoubleStars.pdf) (18 December 2026, Theorem A and its consequence, p. 1) also claims the connected classification. For fixed $r$ it claims a total domatic lower bound of $(1-o(1))\delta/\ln\delta$. The draft identifies itself as AI-generated and unreviewed. Its one-stage argument (pp. 2–3) already yields growth. Adjusting its neighbourhood mass cutoff to $2r+4$ also gives a route to our finite threshold, which the draft does not state. Both approaches partially colour the graph before a random completion. Here the greedy order uses degree levels and we bound exceptions separately at each level. We prove no sharp asymptotic constant and make no priority claim.

Related Lean work in PaperLib includes [domatic partitions, the upper bound and the one-colour criterion](https://github.com/google-deepmind/formal-papers/blob/bad099820035dac0f20e8ee86ef297a3174c1c3e/PaperLib/Combinatorics/Domination/Domatic.lean) and [coupon colourings](https://github.com/google-deepmind/formal-papers/blob/bad099820035dac0f20e8ee86ef297a3174c1c3e/PaperLib/Combinatorics/TotalDomination/Basic.lean). We use disjoint families and prove the growth bound directly. No code from these projects is incorporated.

| Paths | Origin and changes |
|---|---|
| `*.lean` and `DomaticStars/*.lean` | Project code under the [repository Apache-2.0 licence](../LICENSE). Module headers, public imports, exposed sections and source credits prepared for this layout. Solution mirrors the variable context in Challenge to align universe names. No vendored proof code. |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `comparator.json` | Project build configuration and Lake dependency lock. Challenge is included in the default build. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) is an unmodified Apache-2.0 dependency. |
| `README.md`, `formalization.yaml`, `informal-proof.md` | Project documentation under the same repository licence. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus (version 5.6) and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. The Lean changes corrected comments about degree levels, parameter ranges, module contents, the supremum and complete graphs. No human mathematical review.

## Verify

Use Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the [repository root](https://github.com/wispiANt/lean-proofs) with the CI prerequisites including PyYAML and bubblewrap, run

```sh
ruby scripts/validate-formalization.rb domatic-stars/formalization.yaml
python3 -I scripts/check-lean-sources.py
(cd domatic-stars && lake exe cache get)
scripts/check-challenge.sh domatic-stars
(cd domatic-stars && lake build)
python3 -I scripts/axiom-probe.py domatic-stars
scripts/verify-comparator.sh domatic-stars
```

The four `sorry` declarations in `Challenge.lean` are intentional. The [configuration](comparator.json) allows only `propext`, `Classical.choice` and `Quot.sound`.
