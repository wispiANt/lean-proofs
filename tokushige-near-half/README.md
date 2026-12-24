# Multiply intersecting families near half

A family of subsets of an $n$-element set is $r$-wise $t$-intersecting if
every $r$ choices, with repetitions allowed, have at least $t$ points in
common. Fix a core $C$ of size $t+ra$. Write $B_a(C)$ for the sets missing
at most $a$ core points and $F_a(C,k)$ for its full rank $k$. These families
satisfy the intersection condition because the choices miss at most $ra$
core points in total.

## Results

1. **[NearHalf.general_uniform](NearHalf/Uniform.lean).** Fix any integers
   $r\ge3$ and $t\ge1$. Let $I$ be the set of natural indices maximizing
   $V_a=2^{-(t+ra)}\sum_{j=0}^a\binom{t+ra}{j}$. This set is finite and
   nonempty. There are $\varepsilon>0$ and $n_0$ such that for all
   $n>n_0$ and $0\le k\le n$ with $|k/n-1/2|<\varepsilon$, the largest
   admissible $k$-uniform family has size $\max_{a\in I}|F_a(C,k)|$.
   Exactly the full layers attaining this maximum are optimal, on any
   suitable core. For $r\ge3$ this answers the near-half part of Norihide Tokushige's
   [broader uniform question](https://n-tokushige.github.io/x/jh-new.pdf),
   Conjecture 1, p. 1. The neighborhood includes densities above half.
2. **[NearHalf.conjecture1](NearHalf/Uniform.lean).** For
   $r\ge3$ and $1\le t\le 2^{r+1}-3r-1$, the same conclusion holds
   with the maximum over $a=0,1$. If the two sizes agree both types win.
3. **[NearHalf.conjecture2](NearHalf/Antichain.lean).** Fix $4\le r\le6$
   and the same range of $t$. Among all admissible antichains, for all
   sufficiently large $n$, the maximum is the size of the following
   layers and these are exactly the optimizers. With $T=2^r-r-1$, use
   $F_0$ at $t+\lfloor(n-t)/2\rfloor$ or $t+\lceil(n-t)/2\rceil$
   if $t<T$. For $t\ge T$ use only $F_1$ at
   $t+r-1+\lceil(n-t-r)/2\rceil$, even at $t=T$.

The last two results are Tokushige's [2007 questions](https://n-tokushige.github.io/x/rwise-web.pdf),
pp. 2–3, in the author version dated 22 February. See the
[standalone statements](Challenge.lean), [solution definitions](NearHalf/Challenge.lean) and [proof guide](informal-proof.md).
The size formula chooses the omitted core points and then the outside
points. Its equality with the actual count is proved in [Models](NearHalf/Models.lean).
All bounds have witnesses. No core uniqueness or shift assumption is imposed.

## Prior results

Theorem 1 of the 2007 paper covers its list A. Its Theorem 3 treats $r\ge7$,
and §4.2 supplies the within-block argument adapted here. For $t=1$ see [Frankl's uniform bound](https://doi.org/10.1016/0097-3165(76)90073-x)
and [Gronau's Sperner result](https://doi.org/10.1016/0097-3165(80)90058-8). [Frankl and Tokushige](https://n-tokushige.github.io/x/random-web.pdf),
Theorem 2, handle $(3,2)$ near half. For $r=4$ and $1\le t\le7$, Tokushige's
[four-wise paper](https://n-tokushige.github.io/x/4wise.pdf) (3 September 2006)
gives the uniform result in Theorem 5, p. 2, and the Sperner result in
Theorem 10, p. 3, both with equality cases. Repetition transfers the
star bounds to higher multiplicities when the same star is admissible.
The main remaining tests in these comparisons are $r=3$, $3\le t\le6$
for uniform families and $r=4$, $8\le t\le19$ for both questions.

[Frankl, Wang, Yang and Zhang, Theorem 1.1](https://arxiv.org/abs/2612.26851v1)
treat the unrestricted Boolean cube for $r\ge5$. A bound on the total
size across all ranks does not by itself optimize a fixed rank or classify
extremal antichains.

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/RWiseUnion.lean#L246)
already formalizes the uniform $t=1$ case by complementation, including
[equality](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/RWiseUnion.lean#L763).
The complements have size $n-k$ and no $r$ of them cover the ground set.
For fixed $r\ge3$ sufficiently near half, $n\le r(n-k)$, so the bound
and the avoiding-star characterization apply. See [metadata](formalization.yaml)
for related asymptotic and product-measure results. No code from those
formalizations is used here.

Tokushige's [random walk survey](https://n-tokushige.github.io/x/survey-balaton.pdf),
Theorems 1 and 10, gives conditional transfers from a bias neighborhood.
The proof here starts with a product bound and equality at the single
bias $1/2$. It derives approximation by deletion and uses a separate
shadow argument to obtain exact equality on layers.

## Provenance

| Files | Origin and changes |
|---|---|
| NearHalf.lean, NearHalf/, Solution.lean and Challenge.lean | Our proof. Moment adapts our earlier three-row Cube, Sections, Pilot and Moment arguments to arbitrary row counts and a larger bias interval. Containment adapts the forced-pattern estimate and uses three coupled tails. Module interfaces and product inequality names updated for Lean 4.36. |
| EF/ | Our [general cross-intersection library](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross/EF), including EF.biased_theorem and EF.optimizers. The package includes their local import closure. |
| EF/Three, Transfer, FourDraw, FourTransfer and LayerControl | Use ThreeWise.theorem2, union_theorem, missing_cube and restricted_density. FourDraw adapts Sampling. |
| EF/Union, Weight, Balance, Prefix, Shadow, Restricted, Reflection, Reversal, Rank, Charge, Deficit, WeightedBall, WeightedSlots, WeightedMoments and WeightedGap | Generalizations of ThreeWise counting, shifting, moment and missing-set arguments. |
| ThreeWise.lean and ThreeWise/ | Unchanged from [the three-wise package](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three), Apache 2.0. |
| ThreeWise/Filtration, Sampling and Slice | As detailed in [the original provenance table](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three#provenance), these adapt finite averages, avg_insert and mix_psd from [EMC](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC), Apache 2.0. Filtration narrows imports and combines parts of Basic, SwapAvg, MomentsCount, SpectralCore, SpectralK and SpectralRatio. Sampling changes the sampling law. Slice uses unequal layers in the SpectralMixed argument. |
| Lake and Comparator configuration | Adapted from our strong stability configuration for this library and these three targets, using the [repository format](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter). Mathlib is a separate Apache 2.0 dependency. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Verify

Use Lean 4.36.0 with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run `lake exe cache get` here. From the repository root run `scripts/check-challenge.sh tokushige-near-half`, then run `lake build` in the package directory. The standalone challenge repeats the definitions used in EF/Challenge.lean and NearHalf/Challenge.lean. Only the three Challenge statements contain placeholders. The proof uses only propext, Classical.choice and Quot.sound. From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
ruby --disable-gems scripts/validate-formalization.rb tokushige-near-half/formalization.yaml
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py tokushige-near-half
scripts/verify-comparator.sh tokushige-near-half
```
