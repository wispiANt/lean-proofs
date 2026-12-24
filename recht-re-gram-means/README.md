# Sharp rates for the Recht–Ré comparison of expected Gram matrices

How much larger can the expected Gram matrix be in operator norm when
sampling **without** replacement? De Sa (2020) settled the yes/no question
by disproving the proposed inequality. Here we prove two uniform estimates
for the worst possible ratio and give an exact certificate with six labels
in dimension 16. Our December 2026 review of the works discussed below
found neither rate for this supremum nor a six-label violation of (9).

## The question

Recht and Ré, [COLT 2012, p. 11.6](https://proceedings.mlr.press/v23/recht12/recht12.pdf#page=6),
Conjecture 1, display (9), with display (8) omitted and the formula transcribed.

> Let $A_1,\ldots,A_n$ be a collection of positive semidefinite matrices. Then we conjecture that the following two inequalities always hold:
>
> […]
>
> $$
> \left\|\mathbb E_{\rm wo}\left[\prod_{j=1}^k A_{i_{k-j+1}}\prod_{j=1}^k A_{i_j}\right]\right\|\le
> \left\|\mathbb E_{\rm wr}\left[\prod_{j=1}^k A_{i_{k-j+1}}\prod_{j=1}^k A_{i_j}\right]\right\|.\tag{9}
> $$

The [preprint, arXiv:1202.4184, p. 6](https://arxiv.org/pdf/1202.4184v1#page=6)
calls this Conjecture 3.1, display (3.2). We write $m=k$. For a word
$i_1,\ldots,i_m$ put $P=A_{i_m}\cdots A_{i_1}$. Reversal permutes each
sample space, so for real PSD inputs the displayed means equal

$$
D=\mathbb E_{\rm wo}(P^\top P),\qquad R=\mathbb E_{\rm wr}(P^\top P).
$$

The draws are uniform over ordered words of distinct labels for $D$ and
over all words for $R$. Equal matrices may carry different labels. With
$(n)_m=n!/(n-m)!$, define

$$
q=\frac{(n)_m}{n^m},\qquad
C=C(m,n)=\sup_{d,A_1,\ldots,A_n}\frac{\|D\|}{\|R\|}.
$$

We allow every finite dimension and real PSD family. The norm is the
Euclidean operator norm. A zero denominator contributes zero. For example,
$\|R\|=\max_{\|x\|=1}\mathbb E_{\rm wr}\|Px\|^2$ in positive dimension.
The same input must serve every word. For $2\le m\le n$, (9) in this
setting asks whether $C=1$. Lengths zero and one give equality directly.

## Results

One absolute $K>0$ works for every $2\le m\le n$ in both bounds.

$$
0\le 1-\frac{C-1}{1/q-1}=\frac{1-qC}{1-q}
\le K\left(n^{-1/2}+\frac mn\right),
$$

$$
0\le-\log(qC)\le K\min\left\{n^{1/3},\sqrt{\frac{n}{n-m+1}}\right\}.
$$

The relative estimate resolves the size of the excess even when collisions
are rare. For $m=o(n)$, $C-1\sim1/q-1$. For fixed $m\ge2$ this is
$\binom m2/n$, so even two draws eventually violate (9). The logarithmic
bound keeps $C$ within a constant factor of $1/q$ whenever $m/n$ stays
bounded away from one. At $m=n$, Stirling's formula gives
$\log C=n+O(n^{1/3})$. These consequences leave open the exact finite
suprema, attainment, the smallest failing label count and optimal error exponents.

[Challenge.lean](Challenge.lean) states the targets in namespace `Gram`.
[Solution.lean](Solution.lean) proves them. See the [informal proof](informal-proof.md)
for the constructions and the [target list](comparator.json) for the comparator.

| Declaration | Claim |
|---|---|
| `universal_bound` | $q\Vert D\Vert \le\Vert R\Vert $ for every real family and $m\le n$, even without positivity of the inputs. |
| `C_range` | $1\le C\le 1/q$ for $2\le m\le n$. |
| `conjecture9_counterexample` | Six real PSD $16\times16$ matrices at length six have $\Vert R\Vert >0$ and $\Vert D\Vert >1.000080\Vert R\Vert $. |
| `C_six_six` | $C(6,6)>1.000080$. [Six.ratio](Gram/Results.lean) gives the witness ratio exactly. |
| `C_nonzero` | For $2\le m\le n$ removing the identically zero family leaves $C$ unchanged. Individual matrices may vanish. |
| `sharp_rates` | Both estimates above, with the same $K$ chosen before $m,n$. |

## What was known

* **Recht–Ré** (§§3.1–3.2, pp. 11.6–11.7, and Appendix B, p. 11.15) give positive cases for two
  inputs and for commuting matrices. Theorem 4 (p. 11.9) averages over a random
  model with symmetric i.i.d. entries in the factors of the PSD inputs.
* [Albar–Junge–Zhao (2018)](https://arxiv.org/abs/1803.02435), pp. 2–3, (1.5)–(1.8),
  ask for the norm constant $C_3$ for general operators and distinguish the
  order constant $C_4$. Theorem 1.1 refutes the order comparison at length
  three. A negative direction for a difference does not determine the two
  largest eigenvalues. For self-adjoint inputs with $\sum A_i^2/n=I$,
  $R=I$ and Theorem 2.9 (p. 7) bounds $\|D-I\|$ by
  $(1+\max_i\|A_i^2\|)m(m-1)/(2n)$. Their Theorem 1.3 treats random
  operators. In general $\|\sum A_i^*A_i/n\|^m$ in (1.4) differs from $\|R\|$.
* [De Sa, *Random Reshuffling is Not Always Better* (2020), §2.2, p. 4](https://papers.nips.cc/paper_files/paper/2020/file/42299f06ee419aa5d9d07798b56779e2-Paper.pdf#page=4)
  disproved (9) at $m=n=10$ with real PSD matrices, $R=I$ and an
  eigenvalue of $D$ about $1.183$. Our certificate uses fewer labels and
  steps. Its ratio is about $1.0000802934$. The proof does not use De Sa's
  example. His six-label result in §2.3 (p. 5) concerns Duchi's variant.
* [Anonymous, *Which Sampling Scheme Is Better?*, Theorem 5.1, p. 6](https://doi.org/10.5281/zenodo.22037371)
  reports that sampling without replacement gives a strictly smaller Gram
  operator on the active simplex space despite a larger mean-operator norm
  for specified rational parameters at $(n,m)=(5,5),(6,6),(7,6)$.
  In that paper's family (9), the six-step Gram comparison holds for every
  $n\ge6$ and $0<\rho\le1$.
* [I-Wei Tseng](https://doi.org/10.5281/zenodo.25174163) (abstract, item iv) reports that for
  three planar Kaczmarz rows, one reshuffled epoch gives no larger expected
  squared error than three i.i.d. steps.

### Nearby questions

Display (8) compares $\|\mathbb EP\|$. [Zhang](https://doi.org/10.13001/1081-3810.3555) (p. 283)
proved the length-three case for positive definite matrices when $3\mid n$.
Continuity extends it to PSD matrices.
[Lai–Lim](https://proceedings.mlr.press/v119/lai20a/lai20a.pdf) (PDF pp. 3–4, 6–7)
proved the cases of lengths two and three and refuted (8) at $(5,5)$.
[JD Jones](https://github.com/JD-Jones-ASES/rr-exact/blob/141bddb9f263aa99c0c6a8be4af469389d2afca2/README.md#L1-L36)
formalized exact five-label violations of (8) in real dimension three
and complex dimension two.
[Albar–Junge–Zhao (2017)](https://arxiv.org/abs/1703.00546),
[Zhong](https://arxiv.org/abs/2610.04874) and
[Zhao](https://arxiv.org/abs/2610.00155) (also [on Zhang](https://arxiv.org/abs/2612.13728))
study ordered-product bounds and related estimates (p. 1 of each paper).

Duchi's variant averages $\mathbb E\|P\|$, allowing the maximizing input
to vary with the word. [Israel–Krahmer–Ward](https://arxiv.org/abs/1411.0333)
treat lengths through three (pp. 2–3, Theorem 1.4). For this statistic,
[Zehua Liu](https://arxiv.org/abs/2611.07649) (pp. 5–8, Theorems 5.1–5.3 and 6.1,
Corollaries 5.4 and 6.3) proves that the expected norm with
replacement divided by the expected norm without replacement is at least
$q$ whenever the denominator is positive.
His path examples give a uniform bound, a fixed-length expansion for
$m\ge4$ and exact violations for $m=6$ and every $n\ge11$.
At $m=n$ the infimum over all dimensions lies between $q$ and
$q\exp(4\sqrt{n-1})$, giving $\exp(-n+O(\sqrt n))$.
[Zixuan He](https://doi.org/10.5281/zenodo.25143024) (abstract) studies the critical
prefactor for Liu's paths. Both take the norm before averaging.
Our $C$ compares norms of expected Gram matrices.

[Yun–Sra–Jadbabaie](https://arxiv.org/abs/2103.07079)
and [Xingtu Liu](https://arxiv.org/abs/2612.12053) study shuffle and
step-size comparisons for expected update operators (p. 1 of each paper).
[Peng](https://arxiv.org/abs/2607.22620) (pp. 1–2, Theorems 2–3) refutes the single-shuffle
versus reshuffling inequality even arbitrarily close to the identity
and proves the reshuffling versus gradient-descent inequality under
an explicit spectral condition.

## Checking the proofs

The shared verification scripts are in the [repository root](../).

Use the [pinned compiler version](lean-toolchain) and
[dependency manifest](lake-manifest.json). From this directory run

```sh
lake exe cache get
lake build
```

The statement placeholders in `Challenge.lean` are intentional. Check the
system requirements in the
[verification script](https://github.com/PalomarRegistry/PalomarTemplate/blob/b7fd7be8b931a8b27cf294e555907c05df46d7bc/scripts/verify-comparator.sh).
To compare the proofs with the statements, copy the script into `scripts/verify-comparator.sh` here and run

```sh
bash scripts/verify-comparator.sh
```

The script compares the statements and replays the proofs in three kernels. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The optional [generator](reproduction/generate.py) is **outside the trusted
proof**. The kernel checks the integer identities. Use an interpreter version of 3.10 or later
with the packages imported at the top of the file. To regenerate in isolation, run

```sh
scratch=$(mktemp -d)
mkdir "$scratch/Gram"
cp reproduction/generate.py "$scratch/"
python3 "$scratch/generate.py"
for file in Data Sums; do
  diff -u "$scratch/Gram/$file.lean" "Gram/$file.lean"
done
```

Only the headers should differ. The packaged files add `module`, make
the import public and open an `@[expose] public section`.

## Credit

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.
