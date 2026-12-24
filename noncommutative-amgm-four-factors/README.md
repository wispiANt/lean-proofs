# Noncommutative AM–GM inequalities for two, three and four factors

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.

The seven families concern real symmetric and complex Hermitian positive semidefinite (PSD) matrices. Write $S=\sum_i A_i$ and $F_m$ for the sum of products over ordered, pairwise distinct indices. In the sampling inequalities the norm acts on the average. Recht–Ré (9) and averages of norms are separate questions.

Write $M=S/n$ and $W_m=F_m/(n)_m$, where $(n)_m=n!/(n-m)!$. [Recht and Ré, COLT 2012](https://proceedings.mlr.press/v23/recht12/recht12.pdf#page=6), p. 11.6, Conjecture 1, consider PSD matrices. Inequality (8) asks whether $\|W_m\|_{op}\le\|M^m\|_{op}$, comparing ordered draws without and with replacement. Inequality (9) averages $P^*P$ for each product $P$.

| Family | Import | Targets | Selected declarations |
|---|---|---:|---|
| Zhang's four-matrix block | `Solution` (library `Zhang`) | 19 | `Zhang.block_sharp_bounds`, `Zhang.norm_equality_iff_frame`, `Zhang.upper_equality_dimension` |
| Four-factor Recht–Ré | `Solution` (library `Recht`) | 4 | `Recht.four_factor`, `Recht.four_factor_lowner` |
| Ordered triples | `Cubic` | 11 | `Cubic.sandwich`, `Cubic.zhang`, `Cubic.sharp`, `Cubic.scale_obstruction` |
| Fixed dimension and stability | `Zhao` | 16 | `Zhao.lower_attained`, `Zhao.matrix_reducing_block`, `Zhao.matrix_optimal_exponent` |
| Two-factor invariant norms | `Norms` | 22 | `Recht.Two.recht_re`, `Recht.Two.trace_eq_iff`, `Recht.Two.negative_eq_iff` |
| Three-factor invariant norms and support | `UI3` | 14 | `Recht.Three.recht_re₃`, `Recht.Three.kyFan₃_spectral_iff` |
| Four-factor special cases and reductions | `UI4` | 37 | `UI4.projection_singular`, `UI4.projection_norm`, `UI4.lower_sharp` |

Import `Combined` for all seven libraries or `Solution` to include the publication names for the first two families. The other five families retain their library theorem names. [Challenge.lean](Challenge.lean) states all 123 targets (the original 72 followed by 51 additions) independently. The [statement guide](statements.md) gives the sources and conventions for each part. The challenge includes its own copies of the [support definitions](Challenge/). The solution never imports the challenge. [comparator.json](comparator.json) is the sole target list.

## Verification

The shared verification scripts are in the [repository root](../).

Comparator checks the names of auxiliary proofs inside definitions. Lean can reuse a proof across definitions in the single challenge file that it generates separately in different solution modules. To keep the names consistent, both sides give the same six numeral witnesses explicit names (see [Zhang/Numerals.lean](Zhang/Numerals.lean)) and define `Zhao.error` before `Zhao.proj` in the same module.

Use the pinned [toolchain](lean-toolchain) and [dependencies](lake-manifest.json). The [verification script](scripts/verify-comparator.sh) lists the required executables. Run these commands from the package directory.

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean CubicAudit.lean
scripts/verify-comparator.sh
```

The six Boolean theorems in `UI4.Certificates` belong to the full build and axiom audit. They are arithmetic checks outside the 123 mathematical targets. The [cutoff checker](reproduction/four_cutoff_check.py) lists the optional replay dependencies. Run `python3 -B reproduction/bases.py` then `lake env lean --run reproduction/Check.lean`. This checks four finite certificates separately from the target comparison.

The build emits one intentional placeholder warning per challenge theorem. [Audit.lean](Audit.lean) checks transitive axiom dependencies of the configured targets and the imported solution modules. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The extra cubic audit also specializes the statements to both scalar fields. The verification script runs the three-kernel check.

See the [proof guide](informal-proof.md) and [source and scope metadata](formalization.yaml). The optional command `python3 reproduction/generate_grams.py` regenerates `Recht/{Gp,Gm,Hp,Hm}.lean` from the two bundled JSON files using exact rational arithmetic. Run `python3 reproduction/generate_triples.py` to regenerate the ten triple Gram proofs, rotations and trace identity, and `python3 reproduction/generate_tables.py` to regenerate the embedded four-factor integer lists. All generators use local JSON. The kernel checks the resulting proofs independently of the generators.

## Sharp four-matrix block bounds

All names below are in the namespace `Zhang`. Matrices are indexed by any finite type over an `RCLike` field. The scopes `MatrixOrder` and `Matrix.Norms.L2Operator` select Löwner order and the Euclidean operator norm.

For PSD inputs let $S=A+B+C+D$ and $T=A(BC+CB)D+D(BC+CB)A$. Zhang, §4, p. 287, Conjecture 1, proposes $\|T\|_{op}\le\|S\|_{op}^4/64$. This fails. For the sharp bounds set $k=4/27$, $f(t)=t^3(1-t)+kt$, and $c=1849/11664$. The theorem `root_exists` supplies the unique $r$ in $(4/5,1)$ satisfying $4r^3-3r^2=k$.

* `sharp_bounds` proves $-f(r)I \le 4T \le cI$ when $S\le I$.
* `sharp_all` proves both order bounds with the extra factor $\|S\|^4$ and the norm inequality $\|T\|\le f(r)\|S\|^4/4$. The latter is also available as `sharp_norm`.
* `attain_lower` and `attain_upper` give real PSD quadruples attaining the respective endpoints in dimensions three and four. The upper example has $\|S\|=1$. The lower example has $S=I$. Theorems `lower_model_over` and `upper_model_over` transport the models to either field in the equality coordinates of the proof guide. Use `Data.recover` to obtain the original inputs.
* `norm_classification` and `upper_classification` characterize equality for $S\le I$ by the existence of the corresponding reducing block. Upper equality means $c/4$ belongs to the spectrum of $T$. Theorems `norm_minimum` and `upper_minimum` give the sharp dimension lower bounds. The latter also excludes $S=I$.
* `Counterexample.rational_counterexample` verifies the four rank-one matrices of one rational example over the reals. Theorems `Counterexample.value` and `Counterexample.norm` compute $T=\mathrm{diag}(-24,6)/625$ and $\|T\|=24/625$.

[Zixuan He](https://doi.org/10.5281/zenodo.25121070) independently reports the same witness. At $(c,s)=(3/5,4/5)$ conjugating He’s matrices by $U=\begin{pmatrix}2&1\\1&-2\end{pmatrix}/\sqrt5$ gives our $(A,C,B,D)$. Swapping $B,C$ preserves $T$. He gives the maximizing $c=(1+\sqrt{17})/8$ in the equal-weight two-basis family.

## Four-factor Recht–Ré

For $n\ge 4$ PSD matrices over any `RCLike` field, write $S=\sum_i A_i$ and let $F_4$ sum $A_iA_jA_kA_l$ over all ordered tuples with distinct indices. With the Euclidean operator norm, `Recht.recht_re` proves

$$\left\|\frac{F_4}{n(n-1)(n-2)(n-3)}\right\| \le \left\|\left(\frac S n\right)^4\right\|.$$

The same theorem characterizes equality. Either $S=0$ or some nonzero vector $x$ satisfies $A_i x=(\|S\|/n)x$ for every $i$. The zero case also covers the empty matrix type. `Recht.withReplacement_sum` expands the right-hand matrix into the average over unrestricted ordered tuples. `Recht.norm_and_equality` gives the unaveraged result. `Recht.normalized` gives both Löwner bounds for $S\le I$, with the null-vector conclusions in `Recht.Bounds`.

## Zhang’s three-factor question

Zhang’s final question (§4, p. 287) asks whether
$9N(ABC+ACB+BAC+BCA+CAB+CBA)\le2N(A+B+C)^3$
for positive definite inputs and every unitarily invariant norm. Downscaling the norm disproves this even for positive scalars. Rank-one normalization suffices, including for singular inputs.

This family reuses `Recht.Expansion` and `Zhang.Norm`. All results hold over an `RCLike` field, including real and complex matrices, with singular PSD inputs allowed.

* `Cubic.sandwich` bounds the ordered distinct triple sum `Cubic.triples A` between $-c\|S\|_{op}^2 S$ and $c\|S\|_{op}^2 S$ for $n\ge3$, $S=\sum_i A_i$ and $c=(n-1)(n-2)/n^2$.
* `Cubic.mixed` gives $N(F_3)\le c\|S\|_{op}^2 N(S)$ using only the seminorm laws and two-sided unitary invariance in `Cubic.Invariant`. The proof derives norm comparison by pinching.
* `Cubic.normalized` gives $N(F_3)\le cN(S)^3$ when $N(uu^*)=1$ for every unit vector. `Cubic.zhang` spells out the six products for Zhang (2018), §4.
* `Cubic.sharp` proves simultaneous attainment by equal rank-one projections. `Cubic.operator_norm` verifies a concrete normalized example. `Cubic.scale_obstruction` gives a one-dimensional positive definite counterexample for each rescaling of the operator norm by a factor in $(0,1)$.

## Fixed dimension and quantitative rigidity

Import `Zhao` and open the `MatrixOrder` scope. All names below are in
the `Zhao` namespace. Write $S=\sum_i A_i$ and
$F=\sum_i\sum_{j\ne i} A_i A_j$. The definition `ordered` counts both
orders. The identifier `op K d` converts matrices to operators on
$K^d$ with the Euclidean norm.

* `lower_bound` and `lower_attained` give $F\ge -c_r I$ and a unit eigenvector
  at equality for some admissible tuple in every dimension. Here $S\le I$,
  $n\ge 2$, $d\ge 1$, $r=\min(n,d)$ and $c_r=(r-1)/(4r)$.
  `gap` computes $c_n-c_r$ for $d<n$.
* `scaled_lower` and `scaled_attained` allow $S\le sI$ for any $s>0$.
  `zhao_lower` takes $s=n$ and `average_lower` divides the sum by $n(n-1)$.
* `matrix_reducing_block` assumes $n\ge2$ and $S\le I$. For a unit vector $v$ with
  $\langle v,Fv\rangle\le -c_n+\delta^2$ and $0\le\delta\le 1/(8n)$,
  it supplies a linear isometry $T:K^n\to K^d$ taking the flat unit vector
  $e$ to $v$. Each $\|A_iT-Tu_i u_i^*\|_{\rm op}$ is at most $60n\delta$,
  where $u_i=(I-ee^*+ee^*/\sqrt 2)e_i$. No dimension lower bound is assumed.
  The deficit is measured from the dimension-free endpoint $c_n$. At $\delta=0$ the range of $T$ reduces every input and the model action is exact.
* `matrix_optimal_exponent` fixes any $n\ge 2$, $\alpha>1/2$, $C\ge0$ and
  $\varepsilon>0$. It gives an admissible example in dimension $n$ with
  $0<g=c_n+\langle v,Fv\rangle<\varepsilon$ in the stability regime.
  Every isometry has error greater than $C g^\alpha$ for **each** index,
  even without prescribing $Te$. The exact formulas are `model_deficit`
  and `model_error` (a lower bound on the error).

## Two factors in every unitarily invariant norm

For $n\ge2$ real or complex PSD matrices let $S=\sum_i A_i$ and
$F_2=\sum_{i\ne j} A_i A_j$ with ordered pairs. Then for every two-sided
unitarily invariant norm, including orthogonal invariance over the reals,

$$
\left\|\frac{F_2}{n(n-1)}\right\|
\le \left\|\left(\frac{S}{n}\right)^2\right\|.
$$

[Lai and Lim](https://proceedings.mlr.press/v119/lai20a/lai20a.pdf#page=2), §1, p. 5609, after (1), write “While one may also ask if (1) holds for other norms, the most natural and basic choice is the spectral norm, i.e., the operator 2-norm.” Here $N(W_m)\le N(M^m)$ holds for two-sided invariant seminorms at $m=2,3$ for all $n\ge m$, and at $m=4$ for projection sums. Arbitrary norms can fail already at $m=n=2$ (see the proof guide).

In the namespace `Recht.Two`, write $a=1/n$, $c=1-a$, $T=F_2/c$, $B=S^2$, $Z_i=A_i-aS$.
The common factor for the two averages is $1/n^2$.

| Declaration | Result |
|---|---|
| [recht_re](Norms/Dominance.lean) | The displayed inequality for a `Seminorm` with left and right unitary invariance. No normalization or invertibility hypothesis. |
| [kyFan_averages, kyFan_eq_iff](Norms/Singular.lean) | All singular-value prefix inequalities and equality for $0\le k\le d$, with $d$ the ambient dimension. `kyFanNorm` uses $\sqrt{X^*X}$. Prefixes beyond $d$ are padded with zeros. |
| [comparison](Norms/KyFan.lean) | $K_k(T)\le K_k(B)$. Equality means a rank-$k$ projection $P$ maximizes $\operatorname{tr}(PB)$ and $A_iP=aSP$ for every $i$. |
| [trace_eq_iff](Norms/Trace.lean) | Equality for the full prefix holds exactly when all inputs agree. |
| [signed_compression, kyFan_signed](Norms/Singular.lean) | The [signed compression estimate](informal-proof.md#channel-proof-over-both-fields) and $K_k(T_-)\le K_k(B)/4$, with $T_-=(\sqrt{T^*T}-T)/2$. |
| [negative_eq_iff](Norms/Signed.lean) | For $S\ne0$ and $1\le k\le d$, exact simultaneous block equations and a spectral cutoff for equality at $1/4$. |
| [negative_dimension](Norms/Dimension.lean), [negative_sharp](Norms/Sharp.lean) | For $S\ne0$ and $1\le k\le d$, equality needs $d\ge nk$. Explicit PSD examples attain $K_k(B)=4k$ and $K_k(T_-)=k$ in dimension $nk$. |

## Three factors in every unitarily invariant seminorm

Write $M=S/n$, $(n)_m=n(n-1)\cdots(n-m+1)$, $W_m=F_m/(n)_m$
and $c_m=(n)_m/n^m$. For $n\ge3$, [Recht.Three](UI3/Theorem.lean)
proves $N(W_3)\le N(M^3)$ for every two-sided invariant seminorm.
Here the cube is **inside** the norm. Scaling the seminorm scales both sides
equally. The earlier `Cubic.normalized` puts the cube **outside** and gives
$N(W_3)\le N(M)^3$ under rank-one normalization. For example, on a
two-dimensional identity matrix the trace norm gives $N(I^3)=2$ and
$N(I)^3=8$. The mixed bound has a third right side, $\|M\|_{op}^2N(M)$.

* `kyFan₃` and `kyFan₃_averages` compare every singular-value prefix
  $K_k(F_3)\le c_3K_k(S^3)$ and the equivalent averages.
  `ordered₃` and `Cubic.triples_eq` identify both ordered sums with
  `Recht.F₃`. All three-factor statements use `Cubic.coeff`.
* For $0\le k\le\dim d$, equality holds precisely when a rank-$k$
  orthogonal projection $P$ maximizes the trace against $S^3$ and
  $A_iP=SP/n$ for every input. This specifies the full action on the
  selected space. For positive $k$, `kyFan₃_spectral_iff` describes the
  space using a cutoff of $S$, allowing choices within ties. At full
  dimension `trace₃_eq_iff` requires and suffices that all inputs coincide.
* `invariant₃` uses `Recht.Two.Invariant`. The shared
  `Invariant.ofSeminorm` gives the `Seminorm` version `recht_re₃`.

## Four factors in invariant norms

For $n\ge4$, [UI4](UI4.lean) proves the following results.

| Hypothesis | Conclusion |
|---|---|
| Arbitrary PSD inputs | `first_comparison` gives $K_1(F_4)\le c_4K_1(S^4)$ with the operator equality condition above. Equal inputs give the matrix identity $F_4=c_4 S^4$. |
| $S=I$ | `unital_norm` gives $N(W_4)\le N(M^4)$. `unital_singular` gives the prefix comparison and its equality criterion. |
| $S$ an orthogonal projection, including singular projections | `projection_bounds` gives $-c_4 S\le F_4\le c_4 S$. `projection_norm` and `projection_singular` extend both unital conclusions. |
| A common maximizing projection | `common_saturates` gives $c_4K_k(S^4)\le K_k(F_4)$, the lower direction. |
| All prefix inequalities assumed | `norm_of_ky` deduces $N(W_4)\le N(M^4)$. |
| $-c_4\|S\|_{op}^3S\le F_4\le c_4\|S\|_{op}^3S$ assumed | `relative_norm_of_sandwich` deduces $N(F_4)\le c_4\|S\|_{op}^3 N(S)$. |

For projection sums and $k\le\dim d$, equality in $K_k(F_4)\le c_4 K_k(S^4)$
is equivalent to `UI4.TopCommon`. A rank-$k$ projection commutes with
$S$, maximizes the trace against $S^4$ and satisfies $A_iP=SP/n$.
These equality criteria concern Ky Fan prefixes. The general four-factor
invariant-norm comparison, general prefix equality classification and
relative sandwich remain unproved here. [Upper](UI4/Unital.lean) and
[lower](UI4/Sharp.lean) sharpness rule out smaller relative constants
on their respective sides. The [proof guide](informal-proof.md) explains
the majorant, interpolation, cutoff and restoration targets separately.

## Prior work and scope

### Which comparison?

[Recht and Ré](https://proceedings.mlr.press/v23/recht12.html) treat two matrices in §3.1 (p. 11.6). Their COLT title begins “Toward a Noncommutative Arithmetic-geometric Mean Inequality”. The [preprint](https://arxiv.org/abs/1202.4184), “Beneath the valley of the noncommutative arithmetic-geometric mean inequality: conjectures, case-studies, and consequences”, numbers the operator comparison Conjecture 3.1 (3.1), p. 6.

[Zehua Lai and Lek-Heng Lim](https://proceedings.mlr.press/v119/lai20a.html), ICML 2020, Proposition 1 (p. 5610), give $N(AB+BA)\le N(A^2+B^2)$ and $2N(AB+BA)\le N((A+B)^2)$ for Hermitian inputs. The second holds for PSD inputs and fails in the stated generality, as the [scalar example](informal-proof.md#two-factor-invariant-norms-and-signed-equality) shows. Under $S\le nI$ for real symmetric PSD inputs, Theorems 1–2, (3)–(4), pp. 5610–5611, give $-I\le W_m\le I$ at lengths two and three. Theorem 4 (p. 5615) improves this to $W_2\ge-I/4$. These bounds overlap the $k=1$ cases here. The higher prefixes and their equality criteria also cover complex Hermitian inputs.

At $m=n=5$, Lai–Lim report numerical results and a Farkas certificate (Table 1 and §4, pp. 5613–5614). [De Sa](https://papers.nips.cc/paper_files/paper/2020/file/42299f06ee419aa5d9d07798b56779e2-Paper.pdf), §§2.1–2.3, pp. 3–5, gives distinct counterexamples for the norm of the average, the Gram average and the average of norms, including eigenvalue $-19/16$ for $W_5$ on p. 4. [JD Jones](https://github.com/JD-Jones-ASES/rr-exact/tree/141bddb9f263aa99c0c6a8be4af469389d2afca2) reports exact five-factor counterexamples in real dimension three and complex dimension two (PALOMAR-2026-10-17-000006).

[Duchi](https://proceedings.mlr.press/v23/duchi12/duchi12.pdf), p. 11.25, (2)–(3), and Lai–Lim, Conjecture 2 (p. 5616), consider averages of product norms. [Israel, Krahmer and Ward](https://arxiv.org/abs/1411.0333), Proposition 3.2 and Theorem 1.4 (pp. 5, 3), treat lengths two and three. [Patel](https://doi.org/10.37648/ijrst.v16i04.003), Theorem 1 (p. 23), treats four inputs of rank at most one. [Liu](https://arxiv.org/abs/2611.07649), Theorems 5.1, 5.3 and 6.1 (pp. 5–7), gives asymptotic ratio bounds and expected operator norm counterexamples for each fixed length at least six and arbitrarily large sample sizes. [Suvrit’s question](https://mathoverflow.net/q/126666) takes componentwise $n$th roots of the singular values of $W_n$ before weak majorization by those of $M$. Our comparisons with $M^n$ do not establish that stronger assertion.

### Block and cubic questions

[Zhang](https://doi.org/10.13001/1081-3810.3555) poses both questions in §4, p. 287. [rbajaj5](https://github.com/rbajaj5/four-color-structural-diagnostics/tree/6b2da31a25a43073e0b82d3984269d38f0c0d3f0/research_notes/zhang_conjecture_4_1) and [Jinze Zhao](https://arxiv.org/abs/2612.13728), Theorem 2.1 (p. 2), refute $1/64$ with the same four directions up to scaling. Zhao optimizes the weights on these rays (Proposition 3.1 and Remark 3.2, pp. 3–4) and gives a positive definite perturbation (Theorem 4.1, p. 4). The maximum $(1+\sqrt2)/64$ fails beyond this family, answering §6 (p. 5). He’s example above already gives that negative answer. The universal norm constant, separate order endpoints, reducing frames and minimum dimensions here concern arbitrary PSD quadruples.

Zhang (pp. 283–284) states the operator triple comparison for positive definite inputs with $3\mid n$. Continuity extends it to PSD inputs. Lai–Lim (Theorem 2, p. 5611) cover every $n\ge3$ for real symmetric PSD inputs. [Albar, Junge and Mingyu Zhao](https://arxiv.org/abs/1703.00546), Theorem 1.2 (p. 3), give the upper order bound $W_3^{1/3}\le I$ for self-adjoint inputs summing to $nI$ when $n\ge6$. The relative sandwich, mixed estimate and two placements of the power in this package have different hypotheses, detailed in the [proof guide](informal-proof.md).

### Two-factor rigidity

After Theorem 4, Lai–Lim (p. 5616) write “We conjecture that this bound is sharp for all m = 2, n ≥ 2.” [Jinze Zhao](https://arxiv.org/abs/2610.00155), Theorem 2.2, Proposition 4.1, Theorem 5.1 and Corollaries 6.1–6.2 (pp. 3, 5–6, 10), proves real attainment, the canonical reducing-block classification, minimum dimension $n$, a strict gap below $n$ and nonattainment for positive definite inputs. Section 8 (p. 13) asks for the fixed-dimension value and quantitative stability. Here the attained magnitude for $F_2$ under $S\le I$ is $(r-1)/(4r)$ with $r=\min(n,d)$ over both fields. The optimal exponent $1/2$ concerns the dimension-free endpoint. For signed prefixes the real nonzero equality case at $k=1$ overlaps Zhao’s model. At higher $k$ the spectral cutoff and dimension requirement $d\ge nk$ enter.

### Four factors

Lai–Lim, §6, p. 5616, write “An immediate open question is whether the conjecture is true for m = 4: Table 1 shows that it holds for (m, n) = (4, 4) and (4, 5); we suspect that it is true for all n ≥ 4.” Table 1 (p. 5613) is numerical. [lowrank/nagmc](https://github.com/lowrank/nagmc) reports 4, 5, 6 and multiples of four. [Zhong](https://doi.org/10.3934/fam.2026008), Theorem 1.2 (p. 27), gives $n\ge8$. Theorem 3.5 (p. 36) reaches $n\ge7$ since $n\sin^2(\pi/8)\ge1$. The [real formalization](https://github.com/lowrank/noncommutative-amgm-lean/tree/26ecfa508fd375e3d8fae87a4526d0be5efd8b3f) includes the sine criterion (PALOMAR-2026-11-19-000002).

Independent public statements cover all $n\ge4$.

* The [anonymous repository releases](https://github.com/ipitchford/exact-low-length-recht-re-inequalities) claim the two-sided comparison for every $n\ge4$. The candidates are [v1.0.0, 30 July 2026](https://doi.org/10.5281/zenodo.21709239) and [v1.1.1, 21 August 2026](https://doi.org/10.5281/zenodo.22037371). [lskarada](https://github.com/lskarada/math-proofs/tree/182da4031c1d292f509b96c3a74d85d091e907f9/results/recht-re-amgm) reports the two-sided operator result over both fields.
* [Horizonfocus](https://github.com/Horizonfocus/recht-re-m4) reports sharp constants for $4\le n\le7$ and uses Zhong above that range.
* Eriksson’s [threshold theorem](https://github.com/lluiseriksson/noncommutative-am-gm-sharp-threshold/tree/e6597b92f2b631fdf8c1b8c037bb24246fa00f12) includes $(4,7)$. The [phase diagram](https://github.com/lluiseriksson/recht-re-amgm-phase-diagram), Theorem A, and [certificates](https://github.com/lluiseriksson/recht-re-m4-m5-lean4/tree/d2a91c60577c87bf1cd1af08b98d8ef79ab3eebd), Theorems 1.1–1.2, report all sizes with a sufficient strict lower bound in the latter. The [degree four and five project](https://github.com/lluiseriksson/recht-re-degree-4-5-resolution/tree/4728c8e01717a51f9e8805cb8d60be58450fcb7e) claims the sharp bound $W_4\ge -n^3(3n-4)^3 I/[108(n-1)^4(n-2)^2]$ under $S\le nI$.

The operator theorem here includes a common-eigenvector equality criterion. The $k=1$ comparison restates it. For projection sums, restricting to the support yields all prefix bounds, and the package characterizes equality. Bounds against the identity under a cap on $S$ leave the relative sandwich involving $\|S\|_{op}^3 S$ undecided. The sharpness tests rule out smaller relative constants on either side.

### Provenance and search scope

The comparisons with the power inside the seminorm at lengths two, three and four use the same Ky Fan dominance argument. The table identifies corresponding files at [wispiANt/lean-proofs, revision 3c9c4523](https://github.com/wispiANt/lean-proofs/tree/3c9c45236276d1ed277e35fb9083cb11ceba0690) (Apache-2.0).

| Source | Adaptation |
|---|---|
| weighted-freewan-hayajneh, [FH/Order.lean](https://github.com/wispiANt/lean-proofs/blob/3c9c45236276d1ed277e35fb9083cb11ceba0690/weighted-freewan-hayajneh/FH/Order.lean) (`sorted`) and [FH/Volume.lean](https://github.com/wispiANt/lean-proofs/blob/3c9c45236276d1ed277e35fb9083cb11ceba0690/weighted-freewan-hayajneh/FH/Volume.lean) (`Top.weight`) | [Norms/Spectral.lean](Norms/Spectral.lean) adapts sorting and trace weights to signed Hermitian inputs. |
| weighted-freewan-hayajneh, [FH/Dominance.lean](https://github.com/wispiANt/lean-proofs/blob/3c9c45236276d1ed277e35fb9083cb11ceba0690/weighted-freewan-hayajneh/FH/Dominance.lean) (`dominance`) | [Norms/Dominance.lean](Norms/Dominance.lean) extends dominance to signed Hermitian matrices over either field. |
| bourin-monotone-pair, [Bourin/Dominance.lean](https://github.com/wispiANt/lean-proofs/blob/3c9c45236276d1ed277e35fb9083cb11ceba0690/bourin-monotone-pair/Bourin/Dominance.lean) (`support`) | [Norms/Dominance.lean](Norms/Dominance.lean) adapts the supporting functional to finite index types in `Recht.Two.functional`. |

The two literature reviews through 16 December 2026 covered arXiv, Crossref, OpenAlex, Semantic Scholar, DataCite (including Zenodo), MathOverflow, repository READMEs, the formal-conjectures and openai/math indexes and Palomar abstracts. Some queries were rate-limited or unavailable. The searches included author queries and found no matching target in those two indexes. They found no matching outside statement of the universal sharp block classification, fixed-dimension formula with optimal stability, full prefix equality results at lengths two and three, signed prefix classification or four-factor operator equality criterion. This limited search establishes no priority. Repository claims reflect their authors’ statements without independent proof verification.
