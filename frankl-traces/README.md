# Frankl's bound for antichains of bounded VC dimension

For natural numbers $n\ge 2d$, let $F$ be a family of subsets of an $n$-element set. Assume no two distinct members are comparable by inclusion. A set $S$ is shattered if every subset of $S$ occurs as $S\cap A$ for some $A\in F$. Assume no set of size $d+1$ is shattered.

* `Frankl.frankl` proves $|F|\le\binom nd$.
* `Frankl.weighted` proves $\sum_{A\in F}\max(n-d,|A|,n-|A|)\le(n-d)\binom nd$.

The full layer of $d$-sets attains both bounds. The [proof](informal-proof.md) uses rational polynomial interpolation, followed by coefficient extraction and a dimension count. [Solution.lean](Solution.lean) proves both theorems. [Challenge.lean](Challenge.lean) independently states them with two placeholders for Comparator.

## Sources and scope

Peter Frankl posed the [1989 question](https://doi.org/10.1007/BF01788682) according to [Frankl and Wang, Conjecture 4.8, p. 13](https://arxiv.org/pdf/2301.05830v1#page=13) and [Ge, Wang, Xu and Zhang, Conjecture 1.1, p. 1](https://arxiv.org/pdf/2611.06860v1#page=1). The first formulation includes $d=0$. The second assumes $d\ge1$. A $(d+1)$-set is shattered exactly when its trace has $2^{d+1}$ distinct members. Both sources credit Frankl with $d\le2$ and [Anstee and Sali](https://doi.org/10.1016/S0012-365X%2896%2900137-9) with $d=3$. We verified the publication records for those earlier papers and rely on the restatements for their contents.

The question asks for the cardinality bound. The weighted estimate is a strengthening used in its proof. At $n=0$ the cardinality bound follows directly from the one-element power set. We give a sharp example without classifying all equality cases. Mathematical and formal priority are unknown.

### Partial results

* Ge, Wang, Xu and Zhang, Theorem 1.2, prove the cardinality bound and classify equality for each fixed $d\ge3$ and sufficiently large $n$. [Hegedűs and Rónyai, Corollary 1.3](https://arxiv.org/pdf/1702.00569v1), cover a level of a positive integer weighted sum for $n\ge2d+2$.
* [Bai, v2, Theorems 1.2–1.4, pp. 3–4](https://doi.org/10.5281/zenodo.25558364), gives the bound for $d\le6$, for $n\le 2d+2$, for $n\ge\binom d2+8$, and for $d\ge2$ with $n\ge2d\log_2 d$, with a further asymptotic improvement. Bai's truncated LYM inequality also implies the weighted bound when $d\le5$ or when at most one member size lies strictly between $d$ and $n-d$. Indeed, put $r=r(A)=\min(d,|A|,n-|A|)$. For $n>0$, $(n-r)\binom nr=n\binom{n-1}r\le(n-d)\binom nd$, by monotonicity up to the middle layer. Divide by $\binom nr$ and sum over $A$. Bai bounds $\sum_{A\in F}1/\binom n{r(A)}$ by one. At $n=0$ every weight vanishes.
* For families of $(d+1)$-sets, [Ge, Xu, Yip, Zhang and Zhao, Theorems 1.3–1.4](https://arxiv.org/pdf/2412.11901v2#page=2), recall the Frankl–Pach bound and prove a strict improvement for $d\ge2$ and $n\ge2d+2$.
* [Zhao and Ge, Conjectures 4.1–4.2 and Proposition 4.3, p. 7](https://arxiv.org/pdf/2611.24505v1#page=7), restate Frankl's question for $d\ge1$ in 4.2 and show that 4.1 implies it. For nonempty antichains of VC dimension at most $d\ge1$ with minimum member size at least $d+1$, 4.1 asks for a bound by the number of $d$-sets contained in some member, together with equality cases. Their Theorems 1.2 and 4.4 treat uniform families and the cases $d=1,2$, respectively. The general shadow question remains separate.

### Related Lean proofs

Google DeepMind's [PaperLib](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Combinatorics/SetFamily/FranklPach.lean#L632) proves the $(d+1)$-uniform bound. Its [project for arXiv:2412.11901](https://github.com/google-deepmind/formal-papers-2024/tree/fa87d36320a2618e0579d4e98164f5dd451ec118/arxiv/2412.11901/Papers/arxiv_2412_11901) includes a shadow comparison and a strict bound starting at $d=1$ for $n\ge2d+2$. Bai reports Lean proofs in §20, Table 4 of v2. We checked the table but could not verify the separate Lean archive. [Metadata](formalization.yaml) lists the corresponding declarations. Neither project supplies code for this proof.

## Verify

Lean 4.37.1 and [Mathlib at 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) are pinned. From the [repository root](https://github.com/wispiANt/lean-proofs), use Linux with Elan, bubblewrap, Python with PyYAML, and Ruby.

```sh
(cd frankl-traces && lake exe cache get)
scripts/check-challenge.sh frankl-traces
(cd frankl-traces && lake build)
python3 -I scripts/axiom-probe.py frankl-traces
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb frankl-traces/formalization.yaml
scripts/verify-comparator.sh frankl-traces
```

## Provenance

| Files | Source and licence |
|---|---|
| Solution.lean, Challenge.lean, documentation and metadata | Written for this project, Apache-2.0. No vendored proof code. |
| lakefile.toml, comparator.json, lean-toolchain | Project configuration following [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6), with the dependencies and targets above. |
| lake-manifest.json | Generated by Lake from the project configuration. Mathlib is an external Apache-2.0 dependency. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
