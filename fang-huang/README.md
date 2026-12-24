# Concave Hamming costs at densities one half and one quarter

[Fang and Huang, Question 3.2](https://arxiv.org/pdf/2610.40486v1#page=7) asks about four sizes of families in the binary cube. [Solution.lean](Solution.lean) proves the two largest sizes in `FangHuang.firstTwo`.

For $k=1,2$ and $n\ge k$, let $a_0,\ldots,a_n$ be nonnegative reals with nonnegative, nonincreasing successive differences. Among families of $2^{n-k}$ vertices, every subcube fixing any $k$ coordinates to arbitrary bits minimizes
$$\sum_{x\in F}\sum_{y\in F}a_{d_H(x,y)}.$$
The sum counts ordered pairs and includes the diagonal. Ties are allowed. The two larger codimensions remain outside the proved result. The challenge records the intermediate and full questions alongside the proved target. Only `firstTwo` is submitted to Comparator. The other two challenge declarations, `firstThree` and `question32`, have no solution here.

## Prior mathematics

Write $B_r(F)$ for the number of ordered pairs at distance at most $r$. At equal sizes,
$$W(F)-W(C)=\sum_{r=0}^{n-1}(a_{r+1}-a_r)(B_r(C)-B_r(F)).$$
Indeed, each increment contributes once for every pair farther apart than $r$.

* At **one half**, Kahn, Kalai and Linial's bound maximizes every $B_r$ on a subcube. See [Rashtchian and Raynaud, (3)](https://arxiv.org/pdf/1909.10435). This gives the entire half-size result even without concavity.
* At **one quarter**, [Lei Yu, pp. 8–9](https://arxiv.org/pdf/2002.03296v2#page=8) gives this comparison for $r\le n/2-1$. Thus it covers $a_i=\min(i,t)$ through $t=\lfloor n/2\rfloor$. Fu, Wei and Yeung's average-distance bound covers linear cost at both sizes, as recalled by [Yu and Tan](https://arxiv.org/pdf/1910.09416v1).
* Constants and nonnegative combinations of the covered costs follow by linearity. In general, the drop in slope at $t$ gives the coefficient of $\min(i,t)$, taking the slope after $n$ to be zero. The [discussion of Question 3.2](https://github.com/the-omega-institute/trureturing/issues/24215#issuecomment-6524163276) gives this reduction and the equivalent cumulative pair counts. The restricted radius comparison and linear bound alone leave intermediate caps to address.

## Proof and formal work

See the [proof](informal-proof.md) and [metadata](formalization.yaml). Yijia Fang and Hao Huang posed the question. Google DeepMind's [statement](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2610.40486/Papers/arxiv_2610_40486/ConcludingRemarks.lean#L553-L558) uses a dimension predicate. Here the coordinates are explicit. That project also proves the constant case, the linear case at one eighth and a conditional linear result at one sixteenth. PaperLib provides related Walsh identities. Maxwell Koegler's linear-distance result concerns density one sixteenth. The metadata pins these formalizations.

| Files | Provenance | License |
|---|---|---|
| Challenge.lean, Solution.lean, FangHuang.lean and FangHuang/*.lean | Project statements and proofs. No vendored code. | Apache-2.0 |
| lean-toolchain, lakefile.toml, lake-manifest.json, comparator.json and .gitignore | Project configuration. Lake setup and manifest adapted from the repository's knesergrundy package. | Apache-2.0 |
| LICENSE | Repository license text. | Apache-2.0 |
| Lake dependency | [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | Apache-2.0 |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the statement and proof of the two-density result.

No human mathematical review is claimed.

## Verify

Use Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run `lake exe cache get` and `lake build` here. In the [repository root](https://github.com/wispiANt/lean-proofs), with this folder installed, run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py fang-huang
bash scripts/verify-comparator.sh fang-huang
```
