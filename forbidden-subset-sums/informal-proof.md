# Proof of the quarter-limit

Let \(F(M,n)\) be the maximum cardinality of an \(A\subseteq[1,M]\cap\mathbb Z\) for which no nonempty subset of \(A\) sums to \(n\). The [Zenodo follow-up](https://doi.org/10.5281/zenodo.24368074) to [Matijasevick, Problem 9.1](https://arxiv.org/abs/2611.17205) proves that \(F(\lfloor 2n/3\rfloor,n)/n\to 1/4\) along \(n\equiv6\pmod{12}\). This note describes that proof and how the Lean development proves its remaining conditional input.

## 1. Lev’s growth bound

Write \(jB\) for the set of sums of exactly \(j\) members of \(B\), allowing repetition. Suppose \(B\subseteq[0,L]\cap\mathbb Z\), \(L>0\), \(0,L\in B\), and \(\gcd(B)=1\). Lev’s bound, [Theorem 1](https://doi.org/10.1006/jnth.1996.0065), is

\[
|jB|-|(j-1)B|\;\ge\;\min\{L,\,j(|B|-2)+1\},\qquad j\ge2.
\]

The follow-up’s Lean supplement assumes this inequality as `LevGrowthInput`. In this package, `Kneser.lean` proves finite Kneser following [DeVos](https://arxiv.org/abs/1303.3539), by strong induction on \(|X+Y|+|X|\). Quotienting by the stabilizer removes the periodic case and multiplies cardinalities back by the subgroup order. In the aperiodic case the proof uses the intersection–union transform and bounds the coset sizes in its minimum-period case. Iterating the aperiodic bound in the quotient by the stabilizer of \(jS\) gives repeated Kneser:

\[
|jS|\ge j|S+H|-(j-1)|H|,\qquad H=\operatorname{Stab}(jS).
\]

Here is how `LevLean.lean` uses it. Reduce modulo \(L\), set \(S=B\bmod L\), \(P=(j-1)S\), \(T=jS\), and \(D=jB\setminus(j-1)B\). The two endpoints of \(B\) are the only distinct pair identified by reduction, so \(|S|=|B|-1\). Every residue of \(T\) has a representative in \(D\): if it is in \(P\), add \(L\) to its largest representative in \((j-1)B\); otherwise every representative in \(jB\) is already new. Thus if \(T\) is the whole residue group, \(|D|\ge L\).

Otherwise let \(H=\operatorname{Stab}(T)\), \(h=|H|\) and \(\delta=|S+H|-|S|\). Some coset \(Q\subseteq T\) misses \(P\). Indeed if \(P+H=T\), then \(S+T=T\), which would make \(T\) the whole group since \(S\) generates it. Pick a representation of one member of \(Q\) as a sum of \(j\) elements of \(S\). Each of the corresponding input cosets meets \(S\) at least \(h-\delta\) times and has at least that many lifts in \(B\). Their integer sumset is supported over \(Q\), hence lies in \(D\). Since finite nonempty integer sets satisfy \(|U+V|\ge |U|+|V|-1\), at least \(j(h-\delta)-j+1\) new integers lie over \(Q\). At least \(|T|-h\) more lie outside \(Q\), by the residue representative argument. Repeated Kneser gives

\[
|D|\ge |T|-h+j(h-\delta)-j+1\ge j|S|-j+1=j(|B|-2)+1.
\]

`Solution.lean` connects the finite Kneser theorem to this lifting argument. No growth assumption survives in the limit theorem.

## 2. The inverse argument at density above one quarter

Fix \(\varepsilon>0\). For large \(T\), a set \(A\subseteq[1,E]\) with \(|A|\ge E/4+\varepsilon T\) and \(3E\le6T\) must represent \(6T\) as a sum of a nonempty subset. This is the \(s=6,q=4\) case of the follow-up’s inverse argument.

1. **Find a good core.** For any fixed bound \(H\) on the number of summands, Roth’s theorem lets us discard a set of size \(o(E)\) so each remaining element is the midpoint of at least \(H\) pairs of distinct elements of \(A\). Lean obtains the loss bound by finding a large independent subset of the 3-term-progression hypergraph on the bad midpoints. This subset is progression-free, so its size is bounded by the Roth number. The resulting core \(G\) retains at least \(E/4+\varepsilon T/2\) elements. These estimates apply uniformly here: in a feasible dense input \(E\) is at least a fixed positive multiple of \(T\).
2. **Normalize.** The gcd \(d\) of \(G\) is at most \(3\), since only \(\lfloor E/d\rfloor\) positive multiples of \(d\) lie in the interval. Thus \(d\mid6\). With \(B=\{0\}\cup(G/d)\) and \(L=\max(G)/d\), the target \(y=6T/d\) is at least \(3L\) and at most \(KL\) for a constant \(K\) depending only on \(\varepsilon\). The density margin gives \(|B|\ge L/4+2\) for large \(T\).
3. **Cover an interval.** Lev’s bound at \(j=2,3\) gives \(|3B|\ge 3L/2+4\) for \(L\ge4\). The set \(C=3B\) has endpoints \(0,D\), where \(D=3L\), and satisfies \(D\le2|C|-4\). The dense covering lemma gives \([\gamma,hD-\gamma]\subseteq hC\) for \(h\ge2\), where \(\gamma=2D+2-2|C|\le D-2\). It counts holes to cover the central interval in \(2C\); for the rest it uses more than half the residues modulo \(D\) and pads with zeros and copies of \(D\). Taking \(h=\lceil K\rceil+1\) covers \(y\). This replaces the factor \(4\) from the doubling argument by \(3\).
4. **Make the summands distinct.** Flatten the representation into at most \(H=3h\) terms of \(B\), delete zeros, and rescale by \(d\). If \(g\in G\) occurs twice, replace two copies with a fresh pair \(u,v\in A\) with \(u+v=2g\). Pairs with this midpoint are disjoint, so fewer than \(H\) occupied values cannot block all \(H\) choices. Each replacement strictly increases the number of distinct values, and only a core element can still be repeated. The resulting subset is nonempty because its sum is \(6T>0\).

`EStarRothCore.lean` and `EStarDistinct.lean` prove the good-core and replacement steps, with the hypergraph argument reused from `UpstreamGoodCore.lean`. `EStarBasisFromLev.lean` builds the interval using `UpstreamDenseCovering.lean`. The normalization and the inverse argument are assembled in `EStarTransfer.lean`, `EStarFiniteMain.lean`, and `EStarConditionalMain.lean`.

## 3. Squeeze on the whole congruence class

Write \(n=6T\) with \(T\) odd; then \(\lfloor 2n/3\rfloor=4T\). The high part \([2T,4T]\) contains \(T\) complementary pairs summing to \(6T\) and the singleton \(3T\), so any avoiding set takes at most \(T+1\) high elements. Its low part lies in \([1,2T-1]\), where the inverse theorem applies because \(3(2T-1)\le6T\). For every fixed \(\varepsilon>0\) and all large \(T\), the low part has fewer than \((2T-1)/4+\varepsilon T\) elements. Division by \(6T\) gives the upper limit \(1/4\) as \(\varepsilon\) tends to zero.

For the lower bound, take all multiples of four in \([1,4T]\), together with the odd numbers in \([3T,4T]\). Two distinct odd summands already exceed \(6T\); exactly one gives an odd sum. With no odd summands the sum is divisible by four, unlike \(6T\) for odd \(T\). The construction has \(T+(T+1)/2\) elements, giving the matching lower limit.

`EStarQuarterLimit.lean` formalizes the high-part bound and this construction. `EStarQuarterLimitEnd.lean` proves the squeeze and transfers from \(n=12k+6\) to the filter restricted to **all** \(n\equiv6\pmod{12}\), which it also proves is nontrivial. `Solution.lean` proves the filter limit without hypotheses.
