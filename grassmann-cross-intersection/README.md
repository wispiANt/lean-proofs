# Cross-intersection and width on Grassmannians

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.6 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

The independent statement checks preceded the documentation revisions. No human mathematical review is claimed.

We prove the mixed-rank inequality, classify equality, verify both constructions and derive width and weighted product bounds.

[Frankl and Tokushige (2016), §8, manuscript p. 25](https://real.mtak.hu/44164/1/jcta50_survey_u.pdf#page=25) state “Conjecture 8.1. Let $(r-1)/r\ge\max\{k_1/n,\ldots,k_r/n\}$. If $\mathcal F_1\subset {V_n\brack k_1},\ldots,\mathcal F_r\subset {V_n\brack k_r}$ are $r$-cross intersecting, then $\prod_{i=1}^r|\mathcal F_i|\le\prod_{i=1}^r{n-1\brack k_i-1}$.”
The brackets count subspaces over the fixed field. Conjecture 8.1 asks for the inequality alone.

Let $V$ have dimension $n$ over any finite field of order $q$. Take $r\ge2$
and a family $\mathcal F_i$ of $k_i$-dimensional subspaces in each slot, with

$$
1\le k_i<n,\qquad r k_i\le (r-1)n\quad\text{for every }i.
$$

Suppose every choice $A_i\in\mathcal F_i$ satisfies
$\dim(\bigcap_i A_i)\ge1$. Choices in different slots may coincide. Then

$$
\prod_{i=1}^r |\mathcal F_i|\le\prod_{i=1}^r {n-1\brack k_i-1}_q.
$$

**Equality holds exactly in the following cases.**

* There is one line $P$ and each family consists of **all** $k_i$-spaces containing $P$.
* When $r=2$ and $2k_1=2k_2=n$, both families may also consist of **all**
  half-dimensional subspaces of one common hyperplane.

For $n=2$ at this boundary the hyperplane is itself a line. An empty
family gives strict inequality at positive ranks. If rank zero is allowed,
cross-intersection forces an empty family and the product vanishes. Under the
[negative-index convention of Li–Lv–Wen, p. 2](https://arxiv.org/pdf/2609.05848v1#page=2),
the bound is then zero too. The separate zero-rank statement proves vanishing directly.

## Equal ranks give Shimizu–Tokushige Conjecture 2

[Shimizu and Tokushige, v1, p. 2](https://arxiv.org/pdf/2608.28013v1#page=2) state “Conjecture 2. Let $n,k,r$ be positive integers with $r\ge2$ and $(r-1)n\ge rk$. If $\mathcal F_1,\ldots,\mathcal F_r\subset {V_n\brack k}$ are $r$-cross intersecting families, then $\prod_{i=1}^r|\mathcal F_i|\le {n-1\brack k-1}^{r}$. Moreover, equality holds if and only if $\mathcal F_1=\cdots=\mathcal F_r=\{F\in {V_n\brack k}:L\le F\}$ for some line $L\in {V_n\brack 1}$, or $r=2$, $n=2k$, and $\mathcal F_1=\mathcal F_2={H\brack k}$ for some $H\in {V_n\brack n-1}$.” Set $k_i=k$ without identifying the families to obtain this corollary.

The threshold is sharp for equal ranks with $1\le k<n$. If $r(n-k)<n$,
even the full levels satisfy the intersection condition by subadditivity
of codimension, and they exceed the star bound.

## Mixed-rank width

The width and weighted product results below extend earlier theorems. They are supplementary to the two conjectures above. The Gaussian identities and the existence and uniqueness of width are supporting lemmas.

We use [Shimizu–Tokushige’s cross-union condition and width convention, p. 3](https://arxiv.org/pdf/2608.28013v1#page=3), allowing rank $j_i$ in slot $i$. No choice of one member from each family spans $V$.
For positive rank j and a nonempty family F, `Width.width` is the unique
w in [j,n] satisfying

$$
|F|=B_j(w)=\prod_{h=0}^{j-1}\frac{q^w-q^h}{q^j-q^h}.
$$

The real Gaussian agrees with the subspace count at integer dimensions. Width is zero for the empty family.

* [Shimizu and Tokushige, v1, p. 3](https://arxiv.org/pdf/2608.28013v1#page=3) state “Theorem 5. Let $r\ge3$ and let $l\ge r$ be a sufficiently large positive integer depending on $q$ and $r$ only. If $l+1\le n\le rl$, and $\mathcal F_1,\mathcal F_2,\ldots,\mathcal F_r\subset {V_n\brack l}$ are $r$-cross union families, then $\sum_{i=1}^r\|\mathcal F_i\|_l\le r(n-1)$. Moreover, equality holds if and only if $\mathcal F_1=\mathcal F_2=\cdots=\mathcal F_r={H\brack l}$ for some hyperplane $H\in {V_n\brack n-1}$.” Here `shimizu_tokushige` removes the size threshold while retaining $d=l\ge r$. Their Theorem 7 already gives the two-family result for $l\ge2$, $l+1\le n\le2l$, including both equality types.
* **`nonempty`** covers r ≥ 2 and 1 ≤ jᵢ < n with n ≤ r jᵢ in every slot.
  For nonempty families the sum of widths is at most r(n−1).
  Equality forces every width to be n−1. The two alternatives in
  `Extremal` are the full families in a common hyperplane and, only
  for r = 2 and both ranks n/2, both full stars through a common line.
  For n = 2 and r = 2 these descriptions coincide. See also `extremal_cross`
  and `extremal_ne` for admissibility.
* **`empty_slot`** gives the exact bound (r−1)n with a specified slot
  empty and $1\le j_i<n$ in every slot. Equality requires all other slots full.
  For `including_empty`, assume cross-union, $2\le r\le n$ and
  $n\le r j_i$ in every slot as well. Thus an empty slot is
  strict for n > r and gives this additional equality case for n = r
  (`including_empty`). For n < r, `empty_counterexample` constructs a
  violation. Shimizu–Tokushige already note the estimate and strictness
  for $n>r$ after Theorem 5. The equality test and the cases $n=r$ and
  $n<r$ follow directly from the zero convention.
* **`weighted`** assumes $r\ge2$, $1\le j_i<n$ and $n\le rj_i$ for all $i$.
  For cross-union it bounds the product of
  $(|F_i|/B_{j_i}(n-1))^{1/c_{j_i}}$ by one, where
  $c_j=\sum_{h<j}q^{n-1-h}/(q^{n-1-h}-1)$.
  **`weighted_star`** gives the dual statement for cross-intersection,
  with rank kᵢ, star denominator $B_{k_i-1}(n-1)$ and weight $1/c_{n-k_i}$
  when r kᵢ ≤ (r−1)n in every slot. Both include empty families (product
  zero). Union equality is exactly `Width.Extremal` as in `nonempty`.
  Star equality is exactly `FT.Extremal` as in the unweighted product.
  In particular, the extra empty-slot equality for the sum at n = r never
  gives equality for either product.

### What follows from earlier width bounds

For nonempty families let $d=\min_i j_i$. Replace each family by all $d$-spaces
contained in its members. This preserves cross-union. Iterating the
[Chowdhury–Patkós shadow inequality, survey Theorem 8.2, p. 25](https://real.mtak.hu/44164/1/jcta50_survey_u.pdf#page=25)
shows that no width decreases. Thus Theorems 5 and 7 above already imply
the mixed sum for sufficiently large $d$ depending on $q,r$ when $r\ge3$,
and for every $d\ge2$ when $r=2$, subject to $d+1\le n\le rd$.

At equality no width can have increased. If the shadows fill a common
hyperplane, each original space lies in it, and the counts force full levels.
In the alternative $r=2,n=2d$ with two line-stars, any space of rank
greater than $d$ contains a $d$-space missing the line. Both ranks must
therefore equal $d$.

The [tangent inequality](informal-proof.md#width-and-weighted-products) gives

$$
\frac{\log(|F_i|/B_{j_i}(n-1))}{c_{j_i}}\le (w_i-n+1)\log q.
$$

Summing proves the weighted product in the same ranges, and annihilators
give its star counterpart. Equal ranks give equal exponents and recover
the ordinary products, including Theorems 4 and 6. For unequal ranks
the weights differ, so this deduction does not give the ordinary mixed product.

## Theorem statements

[Challenge.lean](Challenge.lean) lists all 21 statements. The [metadata](formalization.yaml)
maps them to the results. The table covers the intersection results.

| Result | Declaration in namespace `FT` |
|---|---|
| Conjecture 8.1 | `mixed_bound` |
| Complete equality criterion | `mixed_equality` |
| Common line, intersection and attainment | `star_attains` |
| Common hyperplane, intersection and attainment | `hyperplane_attains` |
| Conjecture 2, powered bound | `shimizu_tokushige` |
| Conjecture 2, explicit equality criterion | `shimizu_tokushige_equality` |
| Vanishing at a zero rank | `zero_rank` |
| Gaussian product formula with denominators cleared | `gaussian_product` |

[Solution.lean](Solution.lean) separates the conclusions of
[`FT.frankl_tokushige`](FT.lean) and specializes them to constant ranks.
[`FT.gaussian`](FT/Gaussian.lean) counts subspaces of the coordinate space.
The proof uses induction on the set of slots in [Main](FT/Main.lean),
a rectangular disjointness estimate in [Spectrum](FT/Spectrum.lean),
and scaled projection in [Mixed](FT/Mixed.lean) and
[EqualProjection](FT/EqualProjection.lean). See the [proof](informal-proof.md)
for the induction, the two-family argument, and the numerical boundary cases.

[`Width/Main.lean`](Width/Main.lean) assembles the sum bounds and
[`Width.lean`](Width.lean) proves both weighted products. Width imports
the same FT library used by Solution. FT has no Width dependency.
See the [width proof map](informal-proof.md#width-and-weighted-products).

## Prior results and scope

This comparison concerns public statements and their consequences. It makes no priority claim.

P. Frankl and N. Tokushige, [*Invitation to intersection problems for finite sets*, JCTA 144 (2016), 157–211](https://doi.org/10.1016/j.jcta.2016.06.017), explicitly propose **Conjecture 8.1** in [§8, p. 25 of the repository manuscript](https://real.mtak.hu/44164/1/jcta50_survey_u.pdf#page=25). The [Hungarian Academy of Sciences record](https://real.mtak.hu/44164/) identifies this as the 2016 journal article. Page 25 is manuscript pagination. The definitions, conjecture and note on known cases are on the same page.

Put $K=\max_i k_i$, $m=\min_i k_i$ and $d=n-K$. The dimension condition
is exactly $n\le rd$. Each member counts once. A line is a one-dimensional subspace. [Li–Lv–Wen, Conjecture 1, p. 2](https://arxiv.org/pdf/2609.05848v1#page=2) and [Cao–Lu–Lv–Wang, Conjecture 1, p. 2](https://arxiv.org/pdf/2201.06339v1#page=2) agree with this statement.

The survey and both Conjecture 1 restatements ask only for the inequality. Shimizu–Tokushige Conjecture 2 additionally asks for equality at equal ranks.

### Product bounds and equality

[Wan and Wang, Theorem 2, p. 2](https://arxiv.org/pdf/2612.27169v1#page=2) prove the same positive-rank product bound and common-line equality classification for $r\ge3$. Sort the ranks in decreasing order to identify their hypothesis $(r-1)n\ge rk_1$ with ours. Together with Suda–Tanaka for two families this covers the product conjectures, including the equal-rank equality cases. Wan and Wang’s theorem does not state the width or weighted extensions proved here. Their [preprint](https://arxiv.org/abs/2612.27169v1) and the [original Lean commit](https://github.com/wispiANt/lean-proofs/commit/78bbc0e855d795eb6ad084809955e2db161d9809) are both dated 16 December 2026. We make no priority claim.

### Earlier results and their scope

| Source | Scope and consequence |
|---|---|
| [Chowdhury–Patkós, 2010](https://doi.org/10.1016/j.jcta.2009.10.010), as stated in [Frankl–Tokushige, Thm. 8.1](https://real.mtak.hu/44164/1/jcta50_survey_u.pdf#page=25) | A single family repeated in every slot, throughout the admissible range. For the half-rank classification at $r=2$, [Shimizu–Tokushige, Theorem 1, p. 2](https://arxiv.org/pdf/2608.28013v1#page=2) credit Newman and cite Godsil–Newman. |
| [Suda–Tanaka, Thm. 1.1 and footnote 2, p. 1](https://arxiv.org/pdf/1304.5466v1#page=1), [BLMS 46 (2014)](https://doi.org/10.1112/blms/bdt101) | Two possibly different ranks, $n\ge2\max(k_1,k_2)$. Both equality types are explicit. Tokushige treated equal-rank pairs. If all slots are nonempty, each pair of choices extends to a full tuple. Multiply this inequality over all pairs and take the $(r-1)$-st root to get the full product whenever $n\ge2K$. |
| [Cao–Lu–Lv–Wang, Thm. 1.1, pp. 2–3](https://arxiv.org/pdf/2201.06339v1#page=2), [JCTA 193 (2023)](https://doi.org/10.1016/j.jcta.2022.105688) | Sort $k_1\ge\cdots\ge k_r\ge t\ge1$. The mixed $t$-intersection product and common $t$-star equality for $n\ge k_1+k_2+t+1$. |
| [Wen–Lv, JCTA 220 (2026), 106127](https://doi.org/10.1016/j.jcta.2025.106127) | Mixed-rank bound for $n\ge K+m+1$ if $q\ge3$, and $n\ge K+m+2$ if $q=2$. These ranges can include zero slack. See [Shimizu–Tokushige, pp. 3–4](https://arxiv.org/pdf/2608.28013v1#page=4) and [Li–Lv–Wen, p. 2](https://arxiv.org/pdf/2609.05848v1#page=2). |
| [Shimizu–Tokushige, 28 August 2026, v1](https://arxiv.org/abs/2608.28013), [Conj. 2 and Thms. 4–7, pp. 2–3](https://arxiv.org/pdf/2608.28013v1#page=2) | Conjecture 2 includes equality. Theorem 4 proves it for $r\ge3$ and sufficiently large $n-k$ depending on $q,r$. Theorems 5 and 6 give the corresponding large-rank width and union-product bounds. Theorem 7 gives the two-family width classification for every $l\ge2$ with $l+1\le n\le2l$. The exponent in Conjecture 2 and Theorem 4 is $r$, omitted in the abstract. |
| [Li–Lv–Wen, 5 September 2026, v1](https://arxiv.org/abs/2609.05848), [Thm. 1.1 and Remark 1, p. 3](https://arxiv.org/pdf/2609.05848v1#page=3) | $r\ge3$, $k_i\ge t$, $t\ge1$, $n\ge r(K+t)/(r-1)+1$. Includes the common $t$-star classification. Remark 1 acknowledges the independent equal-rank asymptotic result. Thms. 1.2 and 1.3 concern a repeated family and nontrivial systems with other hypotheses. |

* **Independent finite claim.** The [AI Has Taste README](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/README.md) lists [BW2-L260905848-P01](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-L260905848-P01/source/problem.md) as proved. The claim covers $q=2,n=5,r=3,k_1=k_2=k_3=3$, including the common-star classification at $35^3$. We checked only the catalog and statement. We did not verify the proof.

### Comparison with earlier parameter ranges

For $r\ge3$ and $t=1$, Li–Lv–Wen require $rd-n\ge2r-1$. For fixed $r,K$, the least admissible integer is $n_0=K+\lceil K/(r-1)\rceil$ and their least covered integer is $n_1=K+2+\lceil(K+1)/(r-1)\rceil$. Thus $n_1-n_0=3$ when $r-1$ divides $K$, and $2$ otherwise. Other prior results cover some of these cases. In particular Wen–Lv apply for $m\le d-1$ over $q\ge3$, or $m\le d-2$ over $q=2$.

**Examples outside the Li–Lv–Wen range.** For every $r\ge3$, prime power $q$, integer $a\ge2r-2$ and $j\in\{0,1,2\}$, take
$$
 K=(r-1)a,\qquad (k_1,\ldots,k_r)=(K,\ldots,K,K-1),\qquad n=ra+j .
$$
Li–Lv–Wen require $n\ge ra+3$. Here $n<K+m$, the ranks differ, and every proper subcollection of slots intersects automatically. Indeed, even the largest possible sum of $r-1$ codimensions is $(r-1)(a+j)+1$, leaving dimension at least $a-(r-2)j-1\ge1$. The full tuple can have zero intersection since its codimensions sum to at least $n$, so one can choose coordinate annihilators spanning the dual. Consequently inequalities using only the cross-intersection of proper subcollections cannot force the proposed bound. The full Grassmannians would pass every such test.

Raising all ranks to $K$ by upper shadows preserves cross-intersection but can decrease the ratio to the corresponding star. For instance the full $k$-level has ratio $(q^n-1)/(q^k-1)$, strictly decreasing with $k$. In the example above one can take the full $K-1$ level and let every other family consist of the same single $K$-space. Since $2K-1>n$, the tuple is cross-intersecting. This rules out a direct monotonicity argument. The equal-rank width theorem likewise bounds an unweighted sum of widths, whereas the factors ${x\brack n-k_i}_q$ depend on the individual ranks. In contrast, [lower shadows in the dual](#what-follows-from-earlier-width-bounds) transfer the width sum and the slope-weighted products in the known equal-rank ranges.

### Similar claims with different scope

* [Chang–Liu–Liu, 24 August 2026, v2, Theorem 1.8, p. 5](https://arxiv.org/pdf/2607.21589v2#page=5) and [Theorem 1.9, p. 6](https://arxiv.org/pdf/2607.21589v2#page=6) settle the uniform and biased **ordinary-set** products, corresponding by complements to [§4, Conjs. 4.3–4.4](https://real.mtak.hu/44164/1/jcta50_survey_u.pdf#page=18). Encoding a $k$-space as its $[k]_q$ projective points preserves intersection, but the set theorem normalizes by all $\binom{[n]_q}{[k]_q}$ subsets. Only ${n\brack k}_q$ of them arise from subspaces. The resulting bound is too large in general.
* [Yao–Liu–Wang](https://arxiv.org/abs/2310.18939v2) impose equal ranks and individual nontriviality. [Liu–Lv–Wang–Wen](https://arxiv.org/abs/2610.04270v1) study a single nontrivial family. [Suda's mixed-fibre theorem](https://arxiv.org/abs/2610.32499) treats two families. [Jia–Xiang–Xiao, Thm. 5](https://arxiv.org/pdf/2611.35988v1#page=3) bound minimum degrees in two equal-rank families. [Zhu–Lv–Wang](https://arxiv.org/abs/2612.22847) restrict two families to a bilinear forms graph.
* Two-family results also cover [individual nontriviality at mixed ranks](https://arxiv.org/abs/2608.00505v1) (Zhu–Lv–Wang), [almost cross-intersection](https://arxiv.org/abs/2602.11532v1) and [maximum sums](https://arxiv.org/abs/2606.16637v1) (Liu–Wang–Yao), and [weak cross-intersection](https://arxiv.org/abs/2605.09557v2) (Yu–Ji).
* [He, 10 December 2026](https://doi.org/10.5281/zenodo.25026728) weights individual subspaces in one family across levels. [The q-EKR deposit](https://doi.org/10.5281/zenodo.23073077) records a one-family statement with a proof gap. The [formalized equal-bias product result](https://github.com/google-deepmind/formal-papers-2026/blob/main/arxiv/2606.15618/README.md) concerns ordinary sets.
* [Tanaka–Tokushige, Theorem 3](https://arxiv.org/pdf/2404.17385v2#page=5) give the limiting $n$th root of the maximum product of two measures across ranks. [Shimizu–Tokushige, Theorem 2](https://arxiv.org/pdf/2609.33187v1#page=1) concern biased measures on ordinary sets. Neither is the finite product with rank-dependent exponents here.

## Related Lean results

[PaperLib, GrassmannExtremal.lean](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Combinatorics/SetFamily/GrassmannExtremal.lean#L451-L457)
proves the equal-rank case of `FT.mixed_bound` for two families.
For $k \ge 1$ and $2k \le n$, the theorem
`Submodule.natCard_mul_natCard_le_sq_qBinom_of_cross_not_disjoint`
bounds the product by the square of the number of $k$-spaces through a line.
The comparison concerns the theorem statement. It does not cover unequal ranks,
more than two families or the equality classification.

[PaperLib, Hsieh.lean](https://github.com/google-deepmind/formal-papers/blob/6dd67a89b48d42cb9023f599d9554b65ef5cd032/PaperLib/LinearAlgebra/FiniteDimensional/Hsieh.lean#L192-L259)
counts stars and hyperplane families. Its [equality theorem](https://github.com/google-deepmind/formal-papers/blob/6dd67a89b48d42cb9023f599d9554b65ef5cd032/PaperLib/LinearAlgebra/FiniteDimensional/Hsieh.lean#L875)
treats a single intersecting family when $2k<n$.
[GrassmannCounting.lean](https://github.com/google-deepmind/formal-papers-2025/blob/fde6d4f5b0e0d4fd44b90146a5cc341c0dfcb504/journals/toc-v021a010/Papers/toc_v021a010/GrassmannCounting.lean#L636)
counts the $k$-spaces containing a fixed subspace of arbitrary admissible rank,
including the line case used in `FT.star_attains`.

[TauCeti](https://github.com/TauCetiProject/TauCeti/blob/0e9d92a3853f25ee45d1b1d8c857c001e078f638/TauCeti/LinearAlgebra/Submodule/CardFinrank.lean#L62) and
[GrassmannMinSupport](https://github.com/linh-math-proofs/filmus-ihringer-2612-11396-ia8ac0632/blob/3fa0fd54a8e2603b568426684abfef35b2773d09/SubspaceCounting.lean#L397)
also count subspaces and stars. These declarations overlap the counting steps in
`FT.gaussian_product` and `FT.star_attains`. Neither count by itself bounds
the product for arbitrary cross-intersecting families. This comparison is based
on the source statements. We did not rebuild the external projects.

## File provenance

| Files | Role and source |
| --- | --- |
| `FT/`, `FT.lean` | Mixed-rank proof of the Frankl–Tokushige inequality and equality cases |
| `Width/`, `Width.lean` | Width and weighted product arguments using the intersection proof |
| `Challenge.lean`, `Solution.lean`, `Audit.lean` | Statement interface, exports and axiom checks for this package |
| `scripts/check-lean-sources.py` | The wrapper changes the imports and file reporting. Scanner helpers are adapted from [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/blob/371b10270cd842146ac1d535cfa756092da526ff/scripts/source_requirements.py), [MIT notice](scripts/PALOMAR-NOTICE.txt) |
| `scripts/verify-comparator.sh` | Runs the toolchain’s Comparator with this package’s `comparator.json` |

## Verification

Use Lean v4.35.0-rc2 and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. From this directory run `lake build` and `lake env lean Audit.lean`.

From the [repository root](../), run `bash scripts/verify-comparator.sh grassmann-cross-intersection`.

The 21 placeholders are confined to the challenge statements. [Audit.lean](Audit.lean) checks the solution declarations and their axiom dependencies. See the [verification scripts](scripts/).
