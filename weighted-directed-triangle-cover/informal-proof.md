# Weighted directed-triangle covering: the 7/4 bound

**Theorem.** Let $D=(V,E)$ be a finite loopless directed multigraph with nonnegative real arc weights $w_e$. Let $\tau_w$ be the minimum weight of an arc set meeting every directed triangle, and let $\nu_w^*$ be the maximum value of a fractional packing of directed triangles with capacities $w_e$. Then

$$
\tau_w\le \frac74\,\nu_w^*.
$$

A directed triangle is a directed 3-cycle, counted once by its set of three arcs. Parallel and opposite arcs are allowed. The weight of an arc set is the sum of the weights of its arcs. The theorem includes attainment of both optima.

## Fractional packing and covering

Write $\mathcal T$ for the directed triangles. A fractional packing assigns $x_T\ge 0$ to each $T\in\mathcal T$, subject to the arc loads $\ell_e=\sum_{T\ni e}x_T\le w_e$, and maximizes $\sum_T x_T$. Its dual is the fractional cover program: minimize $\sum_e w_e y_e$ subject to $y_e\ge 0$ and $\sum_{e\in T}y_e\ge 1$ for every $T$. The packing is feasible and bounded: each $x_T$ is bounded by the capacity of any of its three arcs. The cover is feasible by taking $y_e=1$. Finite linear-programming duality gives attained optima of equal value. We can cap an optimal $y$ at $1$ without increasing its cost or making any triangle infeasible, so take $0\le y_e\le 1$.

Complementary slackness for an optimal pair $(x,y)$ gives

$$
y_e>0\ \Rightarrow\ \ell_e=w_e,\qquad
x_T>0\ \Rightarrow\ \sum_{e\in T} y_e=1.
$$

Indeed, the duality gap is the sum of the nonnegative terms $y_e(w_e-\ell_e)$ over arcs and $x_T(\sum_{e\in T} y_e-1)$ over triangles. We round $y$ and use these equalities to account for the cost.

## Bipartition rounding

Set $N=177$ and use the scaled cover coordinates $z_e=Ny_e$, so the sum on every directed triangle is at least $N$. A strategy is an integer triple $(k,t,d)$ with

$$
0\le k\le t\le d\le N,\qquad 3k\le N,\qquad 2k+d\le N,\qquad k+t+d\le N.
$$

Fix any linear order of the vertices. Independently place each vertex in $L$ or $R$ with probability $1/2$. Order $L$ by the fixed order and $R$ by its reverse, placing all of $L$ before $R$. Keep or delete each arc according to the following table. The zero case takes precedence, even if a threshold is zero.

| Class | Scaled coordinate | Keep the arc when | Deletion probability |
|---|---|---|---:|
| K | $z=0$ or $0<z<k$ | Always | $0$ |
| O | $z>0$, $k\le z<t$ | It points forward in the resulting order | $1/2$ |
| B | $z>0$, $t\le z<d$ | It points from $L$ to $R$ | $3/4$ |
| D | $z>0$, $d\le z$ | Never | $1$ |

**Every draw gives a cover.** A surviving directed triangle would have no D-arc and at least one K-arc, since all kept O- and B-arcs point forward. It would have at most one B-arc: any two arcs of a directed triangle meet head to tail, whereas two $L\to R$ arcs cannot. Ignoring order, the remaining class patterns are KKK, KKO, KKB, KOO, and KOB. Their scaled sums are bounded above by $3k$, $2k+t$, $2k+d$, $k+2t$, and $k+t+d$, respectively, each at most $N$. The bounds are strict where there is an O- or B-arc. In KKK the bound is strict if $k>0$, and the sum is zero if $k=0$. In all cases the sum is less than $N$, a contradiction. Thus the deleted arcs meet every directed triangle.

**The probabilities are exact.** For a fixed arc the endpoints are distinct, so their four colour pairs are equally likely. One cross-cut pair points from $L$ to $R$. Of the two same-side pairs exactly one is forward, because the side orders are reverses. Thus precisely two pairs keep an O-arc and one keeps a B-arc. There is no need for independence between different arcs' deletion events.

## An exact threshold mixture

Draw a strategy from the table below before drawing the bipartition. Each entry is $(k,t,d,m)$, meaning probability $m/10944$. Let $p(z)$ be the resulting deletion probability at scaled coordinate $z$. In particular, $p(0)=0$ and $p(z)\le 1$.

```text
 0 79  98  60      0 83  94 332      0 84  93 126
 0 88  89  70      2 85  90 210      3 78  96 210
 4 76  97 210      5 84  88  70      5 85  87 140
 6 73  98 140      6 76  95  70      7 80  90 210
 8 71  98 210      9 71  97 140      9 73  95  70
10 75  92 210     11 70  96 208     11 83  83   2
12 74  91 210     13 71  93  70     13 80  84 140
14 68  95 210     15 69  93  84     15 80  82  93
15 81  81  33     16 72  89 210     17 72  88 210
18 67  92 210     19 64  94  89     19 77  81 121
20 66  91 210     21 69  87 191     21 77  79  19
22 73  82 210     23 68  86 210     24 65  88  70
24 76  77 140     25 74  78 210     26 65  86 210
27 66  84  98     27 75  75 105     28 70  79 217
29 66  82 117     29 67  81  93     30 47 100 210
31 46 100 210     32 43 102 210     33 43 101  56
33 45  99 154     34 41 102 210     35 39 103  54
35 43  99 156     36 40 101 210     37 37 103 127
38 38 101 153     39 39  99 122     40 40  97  70
41 41  95  70     42 42  93 139     44 44  89 140
45 45  87  89     46 46  85  70     47 47  83  70
48 48  81 140     49 49  79 101     49 64  64  58
50 50  77 140     51 63  63 210     52 61  64 210
53 62  62 210     54 54  69 140     55 55  67 117
55 61  61  35     56 56  65 140     57 60  60 210
58 58  61 140     59 59  59 105
```

For $z>0$ let $j=\lfloor z\rfloor$. Integer thresholds make $43776p(z)=A(j)$, where $43776=4\cdot10944$ and

$$
A(j)=\sum_{(k,t,d,m)} m\big(2\mathbf 1_{j\ge k}+\mathbf 1_{j\ge t}+\mathbf 1_{j\ge d}\big).
$$

Here $A(0)$ encodes the interval $0<z<1$, not the protected value $p(0)$. The checks on the table use only integers. In the pseudocode, a bracketed comparison in the sum is 1 when true and 0 otherwise.

```text
assert number of entries == 77
for (k,t,d,m) in the table:
    assert m > 0 and 0 <= k <= t <= d <= 177
    assert 3*k <= 177 and 2*k+d <= 177 and k+t+d <= 177
assert sum(m for each entry) == 10944
A(j) = sum(m * (2*[j >= k] + [j >= t] + [j >= d]) for each entry)
assert A(0) == 1176
for j = 1,...,102:
    assert A(j) <= 420*j + 756
```

The same affine inequality holds for $j\ge 103$, because $A(j)\le43776\le420j+756$. Define the effective index $J(z)=\lfloor z\rfloor$ except that $0<z<1$ gets index $1$. Then $43776p(z)\le420J(z)+756$ for every $z\ge0$: at zero use $p(0)=0$, and on $(0,1)$ use $1176=420+756$.

**Tight triangles.** Suppose $a,b,c\ge0$ and $a+b+c=177$. If none of the coordinates lies in $(0,1)$, the three effective indices sum to at most 177 by flooring. If exactly one lies there, the original floor sum is strictly less than 177, hence at most 176. Increasing that one index by 1 still gives a sum at most 177. In either case the affine bound gives

$$
p(a)+p(b)+p(c)\le \frac{420\cdot177+3\cdot756}{43776}=\frac74.
$$

If at least two coordinates lie in $(0,1)$, use $2\cdot1176/43776+1<7/4$ instead. This proves the required bound without enumerating triples.

## Charging the expected cover cost

Let $F$ be the set of deleted arcs in the mixed rounding. Since $p(0)=0$, the identity $p(z_e)w_e=p(z_e)\ell_e$ holds for every arc: if $y_e=0$, both sides vanish, and otherwise complementary slackness gives $w_e=\ell_e$. Therefore

$$
\begin{aligned}
\mathbb E[w(F)]
 &=\sum_e p(z_e)w_e
 =\sum_e p(z_e)\ell_e\\
 &=\sum_{T\in\mathcal T} x_T\sum_{e\in T}p(z_e)
 \le \frac74\sum_{T\in\mathcal T}x_T
 =\frac74\nu_w^*.
\end{aligned}
$$

Only triangles with $x_T>0$ contribute, and their scaled coordinates sum to 177 by complementary slackness. Every draw is a cover, so a minimum cover costs no more than the mean. Such a cover exists because the family of covers is finite and includes $E$. This also covers the case of no directed triangles, where the empty set and the empty packing both have value zero.

## Prior work and scope

Cooper–Grzesik–Kabela–Král', [*Packing and covering directed triangles asymptotically*](https://arxiv.org/abs/1909.07120), Eur. J. Combin. **101** (2022), 103462, Theorem 2, prove $\tau_w\le(9/5)\nu_w^*$ in the same setting. Their §3, Lemma 4, takes a bipartition and thresholds $\gamma\le\beta\le\alpha$ with sum 1. Below the heavy cutoff $\alpha$, the cut rule deletes same-side arcs above $\gamma$ and arcs in one cross-cut direction above $\beta$. For a fair random bipartition these bands give the same individual deletion probabilities away from ties: $0$, $1/2$, and $3/4$. CGKK's proof of Theorem 2 uses Lemma 3 to remove arcs with $c(e)\ge 5/9$ inductively before applying Lemma 4 with $\alpha=5/9$ and a mixture of three $(\beta,\gamma)$ pairs. Here, deletion at or above the upper threshold is part of each draw. The proof here reuses this threshold idea and the reduction to tight triangles. It uses different tie conventions and a different middle-band rule: the published rule keeps both cross-cut directions in that band, while ours keeps forward arcs in the chosen order. The numerical improvement comes from the richer threshold mixture, not from a better middle-band probability. As of 2026-12-07, we found no published result or preprint with a smaller constant for this inequality over all nonnegatively arc-weighted directed multigraphs; this is not a claim of priority.

The Lean proof certifies **7/4**. `Tuza/Rounding.lean` proves cover validity and the exact marginals; `Tuza/Mixture.lean` checks the integer certificate with kernel computation. `Tuza/LP.lean` establishes the attained dual pair and the cost identity, and `Tuza/Proof.lean` combines these steps.
