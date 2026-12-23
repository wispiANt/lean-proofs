# The three-wise biased maximum and the cross product

Let $2≤t≤n$, $P(t)=2/(√(4t+9)-1)$ and $0<p≤P(t)$. Include each of the
$n$ labels independently with probability $p$. A family has measure equal
to the probability that the resulting set belongs to it.

If every three members of a family have at least $t$ common labels,
its measure is at most $p^t$. Choices can repeat. Equality holds precisely
for the following families, up to relabeling.

* All supersets of a fixed $t$-set.
* At $p=P(t)$ and $n≥t+3$, all sets missing at most one point of a fixed
  $(t+3)$-set.

For three families, require the same intersection condition when choosing
one member of each. The product is at most $p^{3t}$. Equality means that
all three families are identical and use **one common block** as above.
Both constructions attain equality. Empty rows are allowed and give zero
product. There are no closure, shifting or maximality assumptions.

## What was known

[Tokushige, Theorem 1](https://arxiv.org/pdf/2112.08685v3#page=2) proves the single-family conclusion for $t≥15$ and asks immediately afterwards for $2≤t≤14$. The three-family theorem strengthens that conclusion. The power sums below support its proof.

At $p=1/2$ and $t=2,3$, complementing each set gives Frankl's cross-union theorem, including equality. See [Frankl and Tokushige, Theorem 4.2(i)](https://real.mtak.hu/44164/1/jcta50_survey_u.pdf#page=16). For smaller biases take the increasing closure of each family, which preserves the cross condition. Apply [Chang, Liu and Liu, Lemma 3.2](https://arxiv.org/pdf/2606.15618v1#page=7) with upper bias $1/2$ to each factor. The product bound follows by raising the fair bound to $\log(p)/\log(1/2)$. Equality forces equality at half and leaves no room to omit any set from an increasing closure, since every set has positive mass.

[Frankl and Tokushige, Theorem 2](https://n-tokushige.github.io/x/a.pdf#page=2) give the single-family value for $t=2$ and $p<0.5018$. [General R](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross) covers $p≤1/2$, which includes the full requested interval for $t≥4$. [Tokushige.triple](https://github.com/wispiANt/lean-proofs/blob/1ada99238495910191b7423bcb0954b878486483/tokushige-strong/Strong.lean) also gives common containment near equality for $t≥4$.

Other single-family ranges follow from [Balogh and Linz, Theorem 9](https://arxiv.org/pdf/2104.00778v4#page=5), which gives the bound for $0<p<β$ where $β=(1-β)^t$, and [Frankl and Wang, Theorem 1.5](https://arxiv.org/pdf/2409.19344v1#page=2). The latter is a uniform theorem. For $p≤1/(1+\sqrt{2.5t})$, add free coordinates to reach dimension $N$ and restrict to rank $\lfloor pN\rfloor$. The uniform star bound applies for large $N$, and the distribution on the original labels converges to the independent model. Both comparisons give upper bounds at smaller biases.

[Blinovsky, Conjecture 2 and its claimed proof](https://arxiv.org/pdf/1402.1505v4#page=3) concern uniform families. That claim would imply the single-family value for $t=2,3$ by adding free coordinates and taking layers with density tending to $p$. Fixed model scores converge to the corresponding biased measures, bounded by $p^t$ by [Tokushige, Claim 4](https://arxiv.org/pdf/2112.08685v3#page=7). Scores for growing blocks tend to zero by concentration, since the required fraction is at least $2/3>p$. The argument on pp. 12–13 of v4 appears to reverse an inequality. When $k>n/2$, positivity of the left side in (27) implies $\delta<(k-1)/(n-2)$. If the endpoint value holds, [Ellis, Keller and Lifshitz, Lemma 2.7(1)](https://arxiv.org/pdf/1604.02160v4#page=11) applied to the increasing closure gives star uniqueness for strictly smaller biases. We leave the uniform argument unresolved. The uniform claim does not state the three-family product or classify equality at the biased endpoint.

[Frankl's 2019 paper](https://doi.org/10.1016/j.jctb.2018.11.001) gives the single-family value for $t=4$ at half, as recorded in the [publisher summary](https://zbmath.org/1414.05290). We draw no conclusion about its equality cases from the summary.

In Lean, [PaperLib's pairwise theorem](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/WeightedIntersection.lean#L600) implies the single-family bound for $p≤1/(t+1)$ because repeating a choice gives pairwise $t$-intersection. PaperLib also computes the [star mass](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/BooleanFunction/ProductMeasure.lean#L381) and [one-omission mass](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/WeightedIntersection.lean#L212), the latter with parameter $t+1$. We use no code from PaperLib.

## Lean results

| [Statement](Challenge.lean) | [Proof](Solution.lean) scope |
|---|---|
| TB.conjecture | The conjectured single-family range including both equality cases |
| TB.product_bound | Three rows for every $t≥2$ with equality iff as above |
| TB.attainment | Each listed model satisfies the intersection condition and realizes the product |
| TB.diagonal_bound | Single family for every $t≥2$ with equality iff as above |
| TB.critical_two | For nonempty cross rows at $t=2$, $p=P(2)$, the sum of $(μ_p(F_i)/p^2)^{9/20}$ is at most three |
| TB.critical_three | For nonempty cross rows at $t=3$, $p=P(3)$, the sum of $(μ_p(F_i)/p^3)^{1/5}$ is at most three |

See the [proof outline](informal-proof.md). No fixed-layer conclusion is asserted.

## Provenance

All incorporated libraries use Apache-2.0. See [LICENSE](LICENSE).

| Files | Origin and changes |
|---|---|
| EF/ and ThreeWise/ with ThreeWise.lean | Unchanged import closure of EF.Biased and EF.Optimizers from [General R](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross#provenance). EF/Challenge contains definitions only. |
| ThreeWise/Filtration, Sampling, Slice | [ThreeWise](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three#provenance) adapts finite averages, sampling and spectral estimates from [EMC](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC). |
| FW and TT | Companion proofs for two and three common points. Their entry points are FW/Results and TT/Results. Defs, Shift, Closure, Induction and Reverse adapt EF and ThreeWise intersections, shifts, sections and reversal. TT adapts FW with a different base, exponent schedule and estimates. |
| FW/Dim6–Dim28, Schedule, Five and TT/Cells7–Cells9, CutoffTable | Integer bisection, rational subdivision and root enclosures supply witnesses. Lean checks the inequalities and coverage without external computation. |
| TB, Challenge and Solution | Shared definitions, endpoint algebra, optimizer classification and diagonal reduction. The statements repeat the definitions independently. |
| Dependencies | Lean and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). |

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run `lake exe cache get` in this folder, then from the
[repository root](https://github.com/wispiANt/lean-proofs) run

```sh
scripts/check-challenge.sh tokushige-biased
(cd tokushige-biased && lake build)
ruby scripts/validate-formalization.rb tokushige-biased/formalization.yaml
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py tokushige-biased
scripts/verify-comparator.sh tokushige-biased
```

The probe requires PyYAML and Comparator needs Linux with bubblewrap.
The permitted axioms are propext, Classical.choice and Quot.sound.

## Contributions and review

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The following reviews were separate from the checks made during development.
The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

Opus checked the main reduction and selected details of the two small cases. Astra traced the component proofs through their lemmas and certificate checks. Neither review included a manual replay of every numerical witness.
