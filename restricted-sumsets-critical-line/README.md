# Restricted sumsets near the critical line

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.

For a fixed positive degree bound, the largest possible number of missing residues when the two sizes total at least the prime is **of logarithmic order**. Below that total, we determine the **exact maximum loss at or above a sufficient logarithmic cutoff**. The transition from logarithmic to bounded loss remains open.

## The questions

Boyan Duan, Minghui Ouyang and Zheng Wang, [Restricted Sumsets with Bounded-Degree Relations Near the Critical Line](https://ouyangminghui.me/papers/restricted-sumsets-ii.pdf), [p. 1](https://ouyangminghui.me/papers/restricted-sumsets-ii.pdf#page=1), for nonempty subsets of the prime field:

> In this paper, we study restrictions given by a binary relation $R ⊆ A × B$. Define $A +_R B := \{a + b : a ∈ A, b ∈ B, (a, b) ∉ R\}$, where $R$ consists of the forbidden pairs. We write $Δ(R)$ for the maximum degree of the bipartite graph associated with $R$, taking the maximum over both vertex classes. A relation $R$ is a matching if $Δ(R) ≤ 1$. We focus on relations satisfying $Δ(R) ≤ Δ$, where $Δ ≥ 1$ is a fixed integer.

[Page 11](https://ouyangminghui.me/papers/restricted-sumsets-ii.pdf#page=11):

> For a fixed positive integer $Δ$, let
>
> $$M_Δ(p) := \max\left\{ |\mathbb F_p \setminus (A +_R B)| : \begin{array}{l} A,B ⊆ \mathbb F_p \text{ nonempty}, R ⊆ A × B, \\ |A|+|B| ≥ p, Δ(R) ≤ Δ \end{array} \right\}.$$
>
> The results of this paper give $\log p \ll_Δ M_Δ(p) \ll_Δ p^{1/3}.$
>
> **Question 4.1.** What is the correct order of $M_Δ(p)$?

Also on p. 11:

> To study this transition, for $0 ≤ h ≤ p − 2$ define the maximum loss relative to the Cauchy–Davenport bound by
>
> $$L_Δ(p,h) := \max\left\{ (|A|+|B|−1)−|A+_R B| : \begin{array}{l} A,B ⊆ \mathbb F_p \text{ nonempty}, R ⊆ A × B, \\ |A|+|B|=p−h, Δ(R) ≤ Δ \end{array} \right\}.$$

[Page 12](https://ouyangminghui.me/papers/restricted-sumsets-ii.pdf#page=12):

> **Question 4.2.** How does $L_Δ(p,h)$ behave as $h$ grows from a fixed value to a positive proportion of $p$? In particular, how large must $h$ be for this loss to be bounded independently of $p$?

## Answers

Write $r=Δ$. Each prime threshold below may depend on $r$ and works simultaneously for the indicated sizes and gaps.

* **Question 4.1, fully answered.** For each fixed $r≥1$ and all sufficiently large primes, `Dow.critical_order` proves
  $$\frac{r}{2\ln 18}\ln p ≤ M_r(p) ≤ \frac{269r}{\ln 2}\ln p.$$
  The upper bound counts all missing residues, even those absent before deletion. The lower construction works at equality.
* **Question 4.2, upper range.** Put $n=p-h$, $g=⌈\log_2 p⌉$ and $C_r=10^{12}(r+1)^2+8r^2+8200$. For all sufficiently large primes, `Dow.question42_exact` proves the following maximum whenever $h≤p-2$ and
  $$h ≥ C_r + \begin{cases}\log_2 p+\tfrac12\log_2 g & r=1,\\ (4r-1)\log_2 p & r≥2.\end{cases}$$

| Total size | Maximum loss |
|---|---:|
| $2≤n≤2r$ | $n-1$ |
| $n=2r+1$ | $2r-1$ |
| $n≥2r+2$ | $2r$ |

The maximum is over signed losses and is attained. The supporting bounds give logarithmic order throughout $0≤h≤c\ln p$ for every fixed $0<c<r/\ln 9$, with the constants and prime threshold allowed to depend on $c$ as well. The loss is at most logarithmic uniformly in $h$. Neither the behavior in the intervening window, a sharp cutoff constant, nor monotonicity is settled here.

## Prior work and scope

The [manuscript](https://ouyangminghui.me/papers/restricted-sumsets-ii.pdf) is undated. Its PDF creation timestamp is 25 September 2026 at 17:38:07 UTC. [Ouyang’s publication list](https://ouyangminghui.me/) lists it as submitted without a submission date.

On p. 2, Theorem 1.1(i) gives $M_Δ(p) ≪_Δ p^{1/3}$. Theorem 1.2 gives **exactly** $Δ(m+1)$ missing sums at total size $p+K$ for primes $p>3$ and positive integers $K,Δ,m$ with
$$\lfloor p/3^m\rfloor +1-(Δ-2/3)3^m ≥ K.$$

**The logarithmic lower order is prior work.** Corollary 1.3 (p. 2) already gives $M_r(p) ≥ r\ln p/\ln 9-O_r(1)$ at equality, with a larger leading coefficient than the lower inequality above. Page 11 states a fixed-gap consequence. For any $0≤h≤p-2$, deleting $h$ elements while keeping both sets nonempty preserves all missing residues. Subtracting $h+1$ from the missing count gives
$$L_r(p,h) ≥ r\ln p/\ln 9-h-1-O_r(1).$$
We adapt this construction. On p. 9, Duan, Ouyang and Wang trace their periodic method to [Ouyang’s Section 4](https://arxiv.org/pdf/2503.09121v3#page=9). Their Theorem 1.1(ii) bounds the missing count below the line by $O_r(h+1+p^{1/3}(h+1)^{1/3})$.

### Diagonal restrictions and proportional gaps

* The [Erdős–Heilbronn conjecture](https://web.math.princeton.edu/~nalon/PDFS/annr3.pdf#page=1) concerns sums of two distinct elements of one set. [Dias da Silva and Hamidoune](https://doi.org/10.1112/blms/26.2.140) proved it in 1994. Alon, Nathanson and Ruzsa treated [unequal cardinalities in 1995](https://web.math.princeton.edu/~nalon/PDFS/annr3.pdf#page=3) and gave a [general polynomial restriction theorem in 1996](https://web.math.princeton.edu/~nalon/PDFS/anrf3.pdf#page=2).
* [Bollobás, Leader and Tiba, Theorem 9](https://arxiv.org/pdf/2204.07559v2#page=5), give loss at most $2r$ for $A=B$ with $|A|<(1-ε)p/2$ and $|A|$ sufficiently large in terms of $ε,r$, with only a row bound. In the single-author [precursor](https://doi.org/10.1112/mtk.70045) (2025), [Ouyang, Theorem 1.7](https://arxiv.org/pdf/2503.09121v3#page=3), gives the same bound for arbitrary summands with two-sided caps when $h≥εp$ and either $p$ is sufficiently large or $|A|≥β(ε)r$.
* Duan, Ouyang and Wang (pp. 1–2, 12) report a one-sided bound and examples with $Ω(\log p/\log\log p)$ missing sums at fixed gap from Huicochea’s unpublished 2026 manuscript.

### Strict surplus and matching constructions

* For $s=|A|+|B|-p>0$, [Lev, Theorems 2–3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r4/pdf#page=5), bounds the missing count by $|R|/s$ for arbitrary relations and by $\sqrt p+1/2$ for matchings. Lev records the Sidon property on p. 8. Under strict surplus in finite abelian groups, [Grynkiewicz and Runze Wang, Theorem 3.2](https://arxiv.org/pdf/2601.17922#page=25), bound the number of missing sums for matchings by $(4\sqrt{3\min(|A|,|B|)}-1)/3$. A partial matching extends to an injection from the smaller set.
* [Ouyang, Theorem 1.11(ii)–(iii)](https://arxiv.org/pdf/2503.09121v3#page=4), gives matchings with three missing residues at positive proportional surplus. Section 5 asks about unbounded avoidance under strict surplus.
* The [strict-surplus matching result](https://github.com/FlareZ123/sniper/blob/d78601d373c02b326de86e175e10f59acfecbb53/problems/ouyang-unbounded-avoiding-set/README.md#L45-L49) gives logarithmic order in prime fields. In any finite abelian group $G$, when $|A|+|B|>|G|$, distinct subsets of the $k$ missing sums of the same size have distinct sums. Thus $\binom{k}{\lfloor k/2\rfloor}≤|G|$, giving $k≤\log_2 p+\tfrac12\log_2\log_2 p+O(1)$ in prime order. The same report gives a cube-root bound for arbitrary fixed degree caps under strict surplus. We extend the matching transport argument to positive gaps.
* [A separate ternary construction](https://github.com/n1stal/conjecture-lab/tree/d727033b29d0ef82b321ff59592e17416562b6ec/PalomarPackages/OuyangAvoidance) also gives a logarithmic lower bound for matchings. [García-Marco and Knauer, Theorem 2.1](https://arxiv.org/pdf/2009.00554v3#page=3) (2022), use ternary digit classes modulo $3^d$ to construct an induced matching on $3^d+1$ vertices in a dihedral Cayley graph. Passing to arbitrary large primes requires a separate step. An [independent listing, item 622](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/173f24a763d1f5c3aa609928e01471b975716164/README.md#L730), announces a growing number of missing sums under matching deletion.

### Related bounds

* [Finite-group bounds](https://github.com/cslib-community/cslib-frontier/pull/16014) include equality and arbitrary degrees for represented losses, with a cube-root alternative and a logarithmic estimate depending on an annihilating exponent. A [positive-gap stability result](https://github.com/cslib-community/cslib-frontier/pull/16083) also depends on this exponent, which is at least $p$ in the prime field.
* The [fixed-count study](https://github.com/xiao-qiu-qiu/restricted-sumsets-three-lean) optimizes summand density for a prescribed number of missing sums under matching deletion and classifies missing sets with a repeated difference at $|A|+|B|=p$.
* For arbitrary maps $B→A$, [Lev, Theorem 5](https://arxiv.org/pdf/0912.0721#page=6), gives loss at most two when $|A|<p/2$ and $|B|<\sqrt{|A|}+1$. For $1≤|B|≤|A|$, [Yucel](https://github.com/TNYCL/math/blob/main/preprints/Function-restricted-sumsets-in-prime-fields-December-13-2026/paper.pdf) proves this bound for one forbidden partner per $b$ when $|B|≤h$. [Ramanan](https://github.com/Govindest/ouyang-restricted-sumsets) reports it for $|B|≤h+5$ for sufficiently large primes. These results cover some matching cases and leave larger balanced summands untreated.

**Scope.** The contribution to Question 4.1 is the logarithmic upper bound for every fixed positive degree, including equality. For Question 4.2 we extend the $2r$ bound to the stated sufficient logarithmic gap and determine the maximum there and above, including small totals. The window between the small-gap range and this cutoff remains open, as do the sharp threshold and monotonicity.

## File provenance

| Files | Origin and changes | License |
| --- | --- | --- |
| `Challenge.lean`, `Solution.lean`, `Dow/` | This project's statements and proofs. The lower bound adapts the ternary construction of Duan, Ouyang and Wang. The matching argument extends the [strict-surplus transport method](https://github.com/FlareZ123/sniper/blob/d78601d373c02b326de86e175e10f59acfecbb53/problems/ouyang-unbounded-avoiding-set/README.md#L45-L49). Neither adaptation copies an external Lean proof. | Apache-2.0 |
| Project configuration | Adapted from [wispiANt/lean-proofs](https://github.com/wispiANt/lean-proofs/tree/28303139dde487a23077fb413623fc469acd1012), including the dependency manifest from `alspach-cycle-decomposition`. | Apache-2.0 |
| Imported library | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) supplies, among other results, the prime-field Cauchy–Davenport theorem. | Apache-2.0 |

## Checking

Build the default targets from this directory using the pinned versions. Compare the two theorem names in `comparator.json` in the challenge and solution modules. The challenge contains two deliberate proof holes. The solution and its support modules contain none. Inspect the axiom dependencies of both solution theorems against the three permitted axioms in the configuration. The mathematical argument is in [informal-proof.md](informal-proof.md).

[Repository root](../)
