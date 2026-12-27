# Concave Hamming costs at four densities

[Fang and Huang, Question 3.2](https://arxiv.org/pdf/2610.40486v1#page=7) asks about four sizes of families in the binary cube. [Solution.lean](Solution.lean) proves all four sizes in `FangHuang.question32`.

For $k=1,2,3,4$ and $n\ge k$, let $a_0,\ldots,a_n$ be nonnegative reals with nonnegative, nonincreasing successive differences. Among families of $2^{n-k}$ vertices, every subcube fixing any $k$ coordinates to arbitrary bits minimizes
$$\sum_{x\in F}\sum_{y\in F}a_{d_H(x,y)}.$$
The sum counts ordered pairs and includes the diagonal. Ties are allowed. At $n=k$ every family is a singleton of cost $a_0$. A constant cost gives a tie for every family.

The standalone [Challenge.lean](Challenge.lean) states three goals with placeholders. Comparator checks the proofs in Solution against these goals. The targets `firstTwo`, `firstThree` and `question32` cover respectively the first two, the first three and all four values of $k$.

## Prior mathematics

Yijia Fang and Hao Huang posed the weighted question in [v1, pp. 6–7](https://arxiv.org/pdf/2610.40486v1#page=6). The older problem of Ahlswede and Katona concerns average distance, obtained by taking $a_i=i$ and dividing by the fixed squared cardinality. Fang and Huang (p. 1) credit Althöfer and Sillke with a linear bound sharp at half size.

Write $B_r(F)$ for the number of ordered pairs at distance at most $r$. At equal sizes,
$$W(F)-W(C)=\sum_{r=0}^{n-1}(a_{r+1}-a_r)(B_r(C)-B_r(F)).$$
Indeed, each increment contributes once for every pair farther apart than $r$.

* At **one half**, a subcube maximizes every $B_r$ by a bound attributed to Kahn, Kalai and Linial. See [Rashtchian and Raynaud, (3)](https://arxiv.org/pdf/1909.10435v2#page=3). This gives the entire half-size result even without concavity.
* At **one quarter**, [Lei Yu, pp. 8–9](https://arxiv.org/pdf/2002.03296v2#page=8) gives this comparison for $r\le n/2-1$. Thus it covers $a_i=\min(i,t)$ through $t=\lfloor n/2\rfloor$. Fu, Wei and Yeung's average-distance bound covers linear cost at both sizes, as recalled by [Yu and Tan](https://arxiv.org/pdf/1910.09416v1).
* Constants and nonnegative combinations of the covered costs follow by linearity. In general, the drop in slope at $t$ gives the coefficient of $\min(i,t)$, taking the slope after $n$ to be zero. The [discussion of Question 3.2](https://github.com/the-omega-institute/trureturing/issues/24215#issuecomment-6524163276) gives this reduction and the equivalent cumulative pair counts. The discussion leaves the question unresolved. The restricted radius comparison and linear bound alone leave intermediate caps to address.
* At **all four sizes**, the cap $t=2$ amounts to maximizing the number of internal edges. See [Rashtchian and Raynaud, Theorem 1](https://arxiv.org/pdf/1909.10435v2#page=2), which credits Harper, Lindsey, Bernstein and Hart.
* At **one eighth**, Fang and Huang (Theorem 1.1) prove the linear case with an equality characterization, answering [Lei Yu, Problem 2](https://arxiv.org/pdf/2504.02593v2#page=29). For concave costs we adapt their trigonometric majorant (Lemma 2.3, p. 3) and use Walsh levels to compare capped distances. Fourteen exact certificates handle exceptions to the general estimates. SciPy proposed the multipliers. Lean checks the rational inequalities directly.
* At **one sixteenth**, [Maxwell Koegler](https://doi.org/10.5281/zenodo.24963700) and [Kias Henry](https://doi.org/10.5281/zenodo.25112641) give the sharp mean distance bound $(n-4)/2$ with equality characterized by subcubes (Koegler, Theorem 1.3 and Corollary 1.4, Henry, Theorem 1.2). The argument here uses Koegler’s sign inequality.
* [Tomás Correia](https://doi.org/10.5281/zenodo.25361396) reports a single-cell inequality in the abstract. At $\alpha=1/16$ it gives first-level Fourier weight of the indicator $W_1\le(12/5)\alpha^2+\alpha/10=1/64$. The mean distance $n/2-W_1/(2\alpha^2)$ is then at least $(n-4)/2$. This implication relies on the reported inequality. We have not verified the manuscript proof.
* [Ganesh Ajjanagadde, Theorem 2](https://hdl.handle.net/1721.1/127011) covers half size for nondecreasing potentials and quarter size for a narrower class with alternating higher differences, up to additive constants (equations (2.4) and (2.7)). The broader quarter-size comparison in (2.6) assumes an alphabet larger than binary. His energy drops the diagonal and divides by family size, both harmless for minimization at fixed size. In Conjecture 1 (pp. 70–71), Ajjanagadde also proposed subcube optimality in the binary cube for $n\ge4$ and $k=3,4$ for negations of completely monotone functions. Adding a constant makes these potentials nonnegative without changing the minimizers. Their alternating higher differences make this a narrower antecedent of Question 3.2.

Priority for the general result is unknown.

## Proof and formal work

See the [proof](informal-proof.md) and [metadata](formalization.yaml). The metadata pins the related declarations. The comparisons below are based on source inspection. We have not checked the full dependency chains of these external projects.

* Google DeepMind’s [formal statement](https://github.com/google-deepmind/formal-papers-2026/blob/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2610.40486/Papers/arxiv_2610_40486/ConcludingRemarks.lean#L553-L558) is equivalent by its characterization of dimension in terms of fixed bits. The unfolding lemmas restate the question. The project proves the constant case and the linear case at one eighth. Its linear result at one sixteenth assumes `densityOneSixteenthSignSumConjecture`.
* [SharpEighth](https://github.com/dvgyl/math-and-theory/blob/35f81bf23648b1b12fc9388e0b2c177c7f443298/papers/mathematics/sharp-eighth/SharpEighth.lean) weights vertices by indicators and treats linear distance at one eighth. Koegler’s separate GitHub theorem `Hamming.hamming_avgDist` treats linear distance at one sixteenth. AFTD treats that case in dimensions four and five.
* TauCeti and DeepMind’s hypercube edge inequalities imply the cap-two case. PaperLib provides related Walsh identities.

### File provenance

| Files | Provenance | License |
|---|---|---|
| Challenge.lean, Solution.lean, FangHuang.lean, FangHuang/*.lean, OneEighth/*.lean and OneSixteenth/ except Koegler/ | Project statements, proofs and generated certificates. | Apache-2.0 |
| OneSixteenth/Koegler/{Defs,Rademacher,RegimeL}.lean | Adapted from Maxwell Koegler, [Zenodo v2, Lean archive](https://doi.org/10.5281/zenodo.24963700), Base/ files of the same names. Renamed `Hamming.regimeL` to `FangHuang.Koegler.regimeL` with the namespace change. Changed module headers, imports and a heartbeat limit. | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| lean-toolchain, lakefile.toml, lake-manifest.json, comparator.json and .gitignore | Project configuration. Lake setup and manifest adapted from [kneser-grundy](https://github.com/wispiANt/lean-proofs/tree/af56dafe56eb48fc846301c1ff38ec003f4ee361/kneser-grundy). | Apache-2.0 |
| README.md, informal-proof.md and formalization.yaml | Project documentation and metadata. | Apache-2.0 |
| LICENSE | Repository license text. | Apache-2.0 |
| Lake dependency | [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | Apache-2.0 |

### Certificate provenance

The package includes generated witnesses as Lean data. Lean checks the inequalities and case coverage directly. No generator or solver is needed to verify the proof.

| Output | Role |
|---|---|
| CertCell and CertData1–5 | Gap bounds for the large-coordinate split and certificates for dimensions 7–59 |
| CertLate1–7 | Exceptional dimension and cap pairs for the uniform comparison |
| Uniform/Rows | Exact tests of dual bounds for dimensions 60–499 |
| SmallGap/Data and the sign tables | Rational witnesses for the projection and trigonometric bounds |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.

## Verify

Use Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In the [repository root](https://github.com/wispiANt/lean-proofs), with this folder installed, run

```sh
python3 -I scripts/check-lean-sources.py
(cd fang-huang && lake exe cache get)
bash scripts/check-challenge.sh fang-huang
(cd fang-huang && lake build)
python3 -I scripts/axiom-probe.py fang-huang
bash scripts/verify-comparator.sh fang-huang
```
