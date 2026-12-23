# Harmonic inner radius and sharp dilatation growth

For the open unit disk $D$, two results are proved in [Solution.lean](Solution.lean).

* `Harmonic.one_thousandth_le_harmonicInnerRadius` gives $1/1000\le\sigma_H(D)$. The proof in [`radius_of_boundaryEstimate`](Harmonic/Radius.lean#L36-L73) shows that every locally injective harmonic map on $D$ with Schwarzian norm **at most** $1/1000$ is injective. Both orientations are included.
* `Harmonic.sharp_asymptotic` gives $R(L)/(9L/2)^{1/4}\to1$ as $L\downarrow0$.

[Challenge.lean](Challenge.lean) states the two questions with their definitions. [The proof guide](informal-proof.md) connects the argument to the declarations.

## Questions

Iason Efraimidis and Rodrigo Hernández, [arXiv:2604.00269v2, 21 July 2026, §4, p. 5](https://arxiv.org/pdf/2604.00269v2#page=5)

> The fact that $\sigma_H(\mathbb D)>0$, namely, that there exists some $c>0$ such that $\|S_f\|\le c$ implies that $f$ is injective, raises the pressing question of finding an explicit positive lower bound for $\sigma_H(\mathbb D)$.

Iason Efraimidis, Rodrigo Hernández and María J. Martín, [arXiv:2105.07492v1, 16 May 2021, §3.2, p. 8](https://arxiv.org/pdf/2105.07492v1#page=8), on $R_t\to0$

> The exact asymptotics of this convergence are not known, although in [8, §5.1] it was shown that $R_t>\sqrt[4]{2t/3}$, for $t\in(0,3/2)$.

The [2021 paper, p. 3](https://arxiv.org/pdf/2105.07492v1#page=3) also asks for a positive lower bound on the optimal univalence constant. These results do not settle either conjecture in §3 of the 2026 paper. One asserts $\sigma_H(\mathbb D)=3/2$. The other asserts that a harmonic mapping in the disk with $\|S_f\|\le3/2$ admits a homeomorphic extension to the Riemann sphere.

## Quantities and scope

By `Disk.radius_eq`, the radius `Disk.radius` equals PaperLib's `Complex.harmonicInnerRadius`, the supremum of all nonnegative thresholds guaranteeing injectivity under the stated hypotheses. The disk norm is $\sup_{z\in D}(1-|z|^2)^2|S_f(z)|$.

For $R$, take analytic pairs $h,g$ with $h(0)=g(0)=0$, $h'(0)=1$, $h'\ne0$ throughout $D$ and $|w|<1$ for $w=g'/h'$. For $f=h+\bar g$ impose $\|S_f\|\le L$. Write $\mathcal F_L$ for these pairs. Then `Disk.R`, identified with `Harmonic.R` in [Harmonic/Example.lean](Harmonic/Example.lean) by `Disk.R_eq`, takes the single supremum over pairs and points

$$R(L)=\sup_{(h,g)\in\mathcal F_L,\ z\in D}\frac{(1-|z|^2)|w'(z)|}{1-|w(z)|^2}.$$

The definition imposes no condition $g'(0)=0$ and makes no assumption of attainment. The family is nonempty for $L\ge0$ and Schwarz–Pick bounds the speeds by one.

## Prior work

Hernández and Martín introduced the [planar harmonic Schwarzian](https://arxiv.org/pdf/1210.2330v1). Their [univalence paper, Lemma 1 and Theorem 1](https://arxiv.org/pdf/1410.5252v1#page=4) proves qualitative decay of $R(L)$ and univalence for sufficiently small norm. Its equation (3) relates analytic Schwarzian control to the dilatation speed. Here a uniform quartic estimate gives explicit control.

Chuaqui, Hernández and Martín use $z+\tfrac12 r\bar z^2$ in [arXiv:1405.5106v1, §5.1, p. 14](https://arxiv.org/pdf/1405.5106v1#page=14). Equation (19) there gives a square-root lower bound. The 2021 paper quoted above attributes a fourth-root bound to §5.1 of their published article. We could not verify that passage in the journal edition. Our [calculation](Harmonic/Example.lean#L22) gives a factor $r^4$ where (18) of the preprint prints $r^2$. The family yields the lower half of the equivalent. The upper half requires control of all admissible pairs.

The [abstract of Ali, Kanas and Pandit](https://doi.org/10.1515/ms-2026-0595) announces a norm relation, bounds for two special types of dilatation and an application. The full statements were unavailable, so overlap with these results is unknown.

The quantitative threshold and matching leading constant are the subjects here. The uniform quartic estimate `Good.global_quartic`, stable analytic univalence `Good.stable`, `order_at_max` and `sharp_lower` support the argument. Neither question asks for the specific global coefficient or a separate stability theorem.

## Attribution

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Seven Tau Ceti files regained their original attribution comments. The attribution table now lists only the six remaining modified files. The statements, proofs and build settings stayed the same. Separation relied on instructions. Both reviewers compared the proofs with the sources and proof guide and inspected existing verification logs. Development checks were separate. No human review is claimed.

Novelty is unknown.

Google DeepMind's [formalization of 2604.00269](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2604.00269) supplies the dependency revisions. It proves a disk upper bound of $3/2$, a conditional implication between the conjectures and a univalence criterion with an extra pointwise hypothesis. PaperLib supplies harmonic calculus, the inner radius, harmonic decomposition, Lewy's theorem and Nehari's criterion. PaperLib also proves a lower bound of $3/2$ assuming the extension conjecture and computes the Schwarzian of the quadratic example at $r=1/2$. Tau Ceti supplies Schwarzian calculus, disk automorphisms, Schwarz–Pick and Montel compactness. We also thank the Mathlib contributors. See [source attribution](ATTRIBUTION.md) for revisions, local changes and licenses.

| Local path | Upstream and license | Use and changes |
| --- | --- | --- |
| [vendor/PaperLib](vendor/PaperLib) | [Google DeepMind](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib), [Apache 2.0](vendor/PaperLib/LICENSE) | 32 modules including `Complex.harmonicInnerRadius`. Four changes cover private names, exposed definitions and the centered covering lemma. Challenge and Solution adapt the definitions to the disk. |
| [vendor/TauCeti](vendor/TauCeti) | [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti), [Apache 2.0](vendor/TauCeti/LICENSE) | 579 modules including `TauCeti.schwarzian`. Two files give private names to anonymous examples. Upstream attribution is preserved. |
| [Harmonic](Harmonic), [Solution.lean](Solution.lean) | This project, [Apache 2.0](LICENSE) | Proofs, definitions and comparison with the library formulas. |

## Verify

Use Lean 4.36.0 and Mathlib [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run from the [repository root](https://github.com/wispiANt/lean-proofs) with Lean, Ruby, Python with PyYAML and bubblewrap installed.

```sh
F=harmonic-inner-radius
ruby scripts/validate-formalization.rb "$F/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$F" && lake exe cache get)
scripts/check-challenge.sh "$F"
(cd "$F" && lake build)
python3 -I scripts/axiom-probe.py "$F"
scripts/verify-comparator.sh "$F"
```

The two deliberate placeholders in Challenge specify the targets. The solution supplies both proofs.
