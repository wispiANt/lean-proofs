# Sharp rates for the Recht–Ré comparison of expected Gram matrices

## 1. The two sums

Take $n$ real square matrices of the same finite size. For a word
$i_1,\ldots,i_m$ let $P=A_{i_m}\cdots A_{i_1}$. Write $S$ for the sum
of $P^\top P$ over all words and $F$ for its sum over words with distinct
labels. Both recursions start at the identity. For each possible initial
letter $i$, sandwich the suffix sum between $A_i^\top$ and $A_i$, deleting
$i$ from the available labels only in the distinct recursion. This gives
[the formal definitions](Challenge.lean).

Put $R=S/n^m$, $D=F/(n)_m$, $q=(n)_m/n^m$, where $(n)_m=n!/(n-m)!$.
Every discarded Gram is positive semidefinite (PSD), so
$0\preceq qD\preceq R$ for $m\le n$. Maximizing the quadratic forms
on unit vectors proves `universal_bound`. Dimension zero is trivial.

From now on $2\le m\le n$, so $0<q<1$. Take the supremum $C$ of
$\|D\|/\|R\|$ over all real PSD families in all finite dimensions,
with zero assigned to a ratio with zero denominator. The scalar family
of ones gives one. Hence $1\le C\le1/q$ (`C_range`). The zero family
contributes zero and can be dropped (`C_nonzero`). Indeed a nonzero
PSD input has a positive eigenvalue, so its constant word contributes a
nonzero Gram. In particular every PSD example satisfies

$$
\|F\|\le qC\|S\|,\qquad q\|D\|\le qC\|R\|.
\tag{1}
$$

To make $qC$ close to one we will preserve a large part of the energy
of one input under distinct draws while bounding the full sum on **every**
input. Section 2 is a separate finite example.

## 2. Six labels in dimension 16

Here is a compact specification of the integer data in
[Data](Gram/Data.lean). All operations up to the final change of metric
can be done over the rationals. Use blocks of sizes $1,5,10$. In the
last block order the pairs $i<j$ of five indices lexicographically.
Let $E$ have columns $e_j-e_i$, $M=I+EE^\top$ and

$$
H=\operatorname{diag}(25,5M,6(6I-E^\top E)).
$$

This is positive definite since $EE^\top=5I-\mathbf1\mathbf1^\top$.
For each of the five basis vectors $v$ and the sixth vector $-\mathbf1$,
put $u=Mv$, $J=vu^\top$, $X=L(v)$, $K=L(u)^\top$, where row $ij$ of
$L(v)$ is $(v_i e_j-v_j e_i)^\top$. Take
$(a,b,c,d,g)=(54,36,51,46,3672)$. Form $B_v$ by adding the following
three blocks, padding each by zeros outside its indicated coordinates.

* On levels 0 and 1 use the outer product
  $\binom a{bv}\binom{5a}{bu}^{\!\top}$.
* On levels 1 and 2 use
  $\begin{pmatrix}c^2(5I-J)&cdK\\5cdX&d^2XK\end{pmatrix}$.
* On level 2 use $g(5I-XK)$.

Orthogonalize the standard basis in order for $H$. For each column subtract
its projections on the completed columns, then multiply by the least common
multiple of its denominators. Call the resulting matrix $V$. The diagonal
of $W=V^\top HV$ is

$$
(25,25,600,360,180,60,24,360,180,60,540,4320,1440,288,864,108).
$$

Let $B_i'$ be $W^{-1}V^\top HB_vV$ multiplied by the common least
denominator across all six matrices. The inputs are
$A_i=W^{1/2}B_i'W^{-1/2}$. The common scalar cancels from the ratio.

For reproducibility, here is exact pseudocode for the finite arithmetic.
Indices start at zero. Each division in the elimination is rational.
The pivot subtraction expresses the original weighted matrix as a sum
of PSD rank-one terms, including when some pivots vanish.

```text
for B in the six B':
    T = W B
    assert T = transpose(T)
    for j = 0,...,15:
        p = T[j,j]
        assert p >= 0
        if p = 0: assert row j is zero
        else:
            x = column j of T
            T = T - x transpose(x) / p
    assert T = 0

U = I
repeat 6 times: U = sum over i of B'[i] U B'[i]
Vsum[empty] = I
for each nonempty subset L in increasing order of size:
    Vsum[L] = sum over i in L of B'[i] Vsum[L minus {i}] B'[i]
Y = Vsum[all six labels]
for T in [U,Y]:
    assert all off-diagonal entries vanish
    assert 0 <= T[j,j] <= T[0,0] for every j
```

The two leading entries, in order, are

```text
68530988858170829677833401713638526256341273233892143267840000000000000000000
1057661905026731395504497844819080064322539693498607484272640000000000000000
```

Indeed [Check](Gram/Check.lean) and [Sums](Gram/Sums.lean) check the
weighted factorizations and the six full and 63 subset updates. Congruence
by $W^{-1/2}$ takes $WB_i'$ to the PSD matrix $A_i$. Consequently all
sandwich products for the real sums arise by the same similarity by
$W^{1/2}$, which fixes the two final diagonals
([Real](Gram/Real.lean), [Six](Gram/Six.lean)). Thus $\|R\|=U_{00}/46656>0$
and $\|D\|=Y_{00}/720$. Dividing gives

$$
\frac{39682070667293543778078255335636665771941}
{39678884713885993857129435422429775520000}>1.000080.
$$

This proves `conjecture9_counterexample` and, by taking the supremum,
`C_six_six`.

## 3. A centered construction on strings

We now prove the uniform estimates. Use an orthonormal basis indexed by
strings without repetitions from $n$ letters, rooted at the empty string.
The children of $w$ are $jw$ for unused letters $j$. Only parents of
depth $k<m$ are active. At such a parent put $r=n-k$. Choose a positive
edge weight $b_k$ and write $G_j=\prod_{k<j}b_k$. Define

$$
c_r=\begin{cases}1+1/r&r>1,\\4&r=1,\end{cases}
\quad s=\frac{nb_k}{rc_r},\qquad
\alpha^2=\sqrt s\,r^{-1/4},\quad \beta^2=\sqrt s\,r^{1/4}.
$$

On the unused letters let $L=(I-\mathbf1\mathbf1^\top/r)/\sqrt{1-1/r}$
if $r>1$, and $L=[1]$ otherwise. For each unused $i$ set

$$
v_{wi}=\alpha e_w+\beta\sum_j L_{ij}e_{jw}.
$$

Take $A_i$ to be the sum of $v_{wi}v_{wi}^\top$ over these parents.
This is PSD. See [Strings](Gram/Strings.lean) and
[Construction](Gram/Construction.lean).

**Distinct lower bound.** Start at the root. Each multiplication can
increase depth by at most one. On a distinct word the coordinate obtained
by prepending the actual letter at every step has a unique parent at every
depth. Its amplitude is the product of the corresponding $\alpha\beta L_{ii}$.
Keeping its square and summing over the $r$ choices gives a factor
$r s L_{ii}^2$ per step. Dividing by $n$ gives at least
$b_k(r/(r+1))^3$ since for $r\ge2$,
$(r-1)/(r+1)\ge(r/(r+1))^3$, and for $r=1$ the factor is $b_k/4$.
Thus [Paths](Gram/Paths.lean) gives the telescoping estimate

$$
q\|D\|\ge G_m\left(\frac{n-m+1}{n+1}\right)^3.
\tag{2}
$$

**Full upper bound.** Let $f,g$ be nonnegative weights on levels $k,k+1$.
For fixed $i$ each output coordinate can receive a term from its parent
and one from its own block. Bound the square by twice the sum of squares
when both are possible. The child $iw$ cannot itself be a parent for $i$,
so its charge is only one. Each row of $L$ has squared norm one, and the
off-diagonal squared mass is $1/r$ for $r>1$. Thus the charged squared
length of $v_{wi}$ is at most
$B=2f\alpha^2+(1+1/r)g\beta^2$.

For input value $x$ at $w$ and vector $y$ on its children, the block's
charge summed over $i$ is bounded by

$$
B\|\alpha x\mathbf1+\beta Ly\|^2
\le nb_k\left[(2f/\sqrt r+g)x^2+
(4f/r+2g/\sqrt r)\|y\|^2\right].
\tag{3}
$$

Indeed for $r>1$ the cross term vanishes and
$\|Ly\|^2\le r\|y\|^2/(r-1)\le2\|y\|^2$. For $r=1$ double both
squares. Substitution of $\alpha,\beta,c_r$ gives (3) in both cases.
This is the calculation in [Block](Gram/Block.lean) and
[Overlap](Gram/Overlap.lean).

Put $d_k=b_k/\sqrt{n-k}$ on active levels, $d_{-1}=d_m=0$,
$t_k=2(d_k+d_{k-1})$, $v_k=4d_{k-1}^2$. On levels $0,\ldots,m$ define

$$
(Tf)_k=b_k f_{k+1}+t_k f_k+(v_k/b_{k-1})f_{k-1},
$$

omitting missing terms. Summing (3) and dividing by $n$ gives exactly
this upper bound on input weights, since each child has one parent.
In matrix terms the map $X\mapsto\sum_i A_i^\top X A_i/n$ sends the
diagonal level weights $f$ below the diagonal weights $Tf$ in PSD order.
It preserves that order. Deeper coordinates vanish after one step, so
iteration from the identity gives
$\|R\|\le\max_i\sum_j(T^m)_{ij}$
([Norm](Gram/Norm.lean)).

## 4. Bounding the rows of the transfer matrix

Use an integer $h\ge1024$ with $h\ge\sqrt n-\sqrt{n-m}$. Set
$b_k=\sqrt{n-k}/32$ when $k<h$ or $k\ge m-h$, and $b_k=1$ elsewhere.
An edge in both regions is counted just once. Then $d_k\le1/32$,
since an interior edge has $n-k>h$. Also

$$
\sum_{k<m}d_k\le 2h/32+2(\sqrt n-\sqrt{n-m})\le3h
$$

by $1/\sqrt r\le2(\sqrt r-\sqrt{r-1})$. Consequently
$c_k'=t_k+2v_k\le1/2$ even at $k=m$, and
$\sum_{k<m}c_k'\le26h$ by $8d_k^2\le d_k/4$.

For $0<z\le1$ let $Y(z)$ have up, stay and down entries
$1,zt_k,z^2v_k$, again dropping missing terms. Put
$w_k=\prod_{a<k}(1-zc_a')$. Then $Y(z)w\le w$ because
$w_{k-1}\le2w_k$ and the up term, when present, is
$(1-zc_k')w_k$. Since $1-x\ge e^{-2x}$ for $0\le x\le1/2$,
$e^{-52zh}\le w_k\le1$. Thus every row sum of $Y(z)^m$ is at most
$e^{52zh}$.

A path from $i$ to $j$ in $m$ steps has lag $\ell=m+i-j$, counting
one per stay and two per down step. Multiplication along the path gives
[the two identities](Gram/Transfer.lean)

$$
(Y(z)^m)_{ij}=z^\ell(Y(1)^m)_{ij},\qquad
\frac{(T^m)_{ij}}{G_m}
=(Y(1)^m)_{ij}\frac{G_j}{G_iG_m}.
\tag{4}
$$

The last fraction is the reciprocal product on the prefix $[0,i)$ and
suffix $[j,m)$, with multiplicity. Write $s_0=n-m+1$. Among those edges
let $p_1,p_2$ count the chosen boundary edges in the two intervals.
Then $p=p_1+p_2\ge\min(h,\ell)$ since the counts are at least
$\min(h,i)$ and $\min(h,m-j)$. Within each interval the chosen values
of $n-k$ are distinct positive integers at least $s_0$. Hence

$$
\frac{G_j}{G_iG_m}\le
\min\left\{(32/\sqrt{s_0})^p,\,
\frac{32^p}{\sqrt{p_1!p_2!}}\right\}
\le e^{(32/z)^2}z^p.
$$

The final bound uses $x^a/a!\le e^x$ twice with $x=(32/z)^2$.
This factorial estimate handles even the last edge at $m=n$.

Let $M_h$ be the largest row sum of $T^m$ divided by $G_m$.
For $\ell<h$ use the last estimate with $z$ and (4). For $\ell\ge h$
use it with $z_0=e^{-52}$, so $z_0^h$ cancels the untilted row bound.
This gives the estimate from [Factorial](Gram/Factorial.lean) and
[Unsigned](Gram/Unsigned.lean).

$$
M_h\le a(z)e^{52zh}+\exp((32e^{52})^2),\qquad
a(z)=e^{(32/z)^2}.
\tag{5}
$$

Whenever $32/\sqrt{s_0}\le z$, the geometric bound allows $a(z)=1$.
Equations (1) and (2) now give

$$
qC\ge \left(\frac{s_0}{n+1}\right)^3/M_h.
\tag{6}
$$

### The logarithmic rate

Take $\sqrt n\ge1024$ and $h=\lceil\sqrt n\rceil$. In (5),
$z=n^{-1/6}$ gives $\log M_h\le O(n^{1/3})$ since $h\le2\sqrt n$.
For $s_0\ge1024$, $z=32/\sqrt{s_0}$ gives
$\log M_h\le O(\sqrt{n/s_0})$ using $a(z)=1$. If $s_0<1024$,
$n^{1/3}\le32\sqrt{n/s_0}$, so the former bound suffices for both.
The implicit constants are absolute because both rates are at least one.
The term $3\log((n+1)/s_0)$ from (6) obeys both bounds as well,
by $\log x\le x$ applied to the cube root or square root of the ratio.
For $\sqrt n<1024$ use $qC\ge q\ge n^{-m}$ on this bounded range.
This proves the estimate in [B](Gram/B.lean).

$$
0\le-\log(qC)\le K_B\min\{n^{1/3},\sqrt{n/(n-m+1)}\}.
\tag{B}
$$

### A smaller absolute gap for intermediate lengths

If $2m\le n$ and $\sqrt n\ge64e^{52}$, use
$h=\lceil m/\sqrt n\rceil+1024$, which meets the width requirement by
rationalizing the difference of square roots. Take $z=64/\sqrt n$.
Here $32/\sqrt{s_0}\le z$. For lag at least $h$ keep the geometric
bound $z^h$ and sum against $Y(1)^m$. This replaces the constant tail by
$(ze^{52})^h\le ze^{52}$. Thus $M_h\le e^{52zh}+ze^{52}$.
Since $1/(e^x+y)\ge e^{-x}-y\ge1-x-y$ for $x,y\ge0$, (6) gives

$$
1-qC\le 3m/(n+1)+52zh+ze^{52}
\le K_0(n^{-1/2}+m/n).
\tag{7}
$$

This [middle estimate](Gram/Middle.lean) suffices when the collision
probability $1-q$ is bounded below. To divide by a vanishing collision
probability we need a finer comparison.

## 5. Opposite signs for rare collisions

Let $N=\lfloor n/2\rfloor$ and assume $262144m^2\le N$. On the same
tree with $N$ letters use two labels $(i,\pm)$ per letter and pad with
one zero matrix if needed. Put $H=\sqrt N/64$ and for $0\le k<m$ set

$$
a_k=\begin{cases}1/8&k=m-1,\\1/(8m)&\text{otherwise},\end{cases}
\qquad
u_k=\begin{cases}64&k=0,\\H&k=m-1,\\1&\text{otherwise}.\end{cases}
$$

For each label sum the outer squares of
$a_k^{1/4}e_w\pm\sqrt{u_k}\,a_k^{-1/4}e_{iw}$ over active parents
with $i$ unused. These PSD blocks for a fixed label have disjoint supports.
Summing over signs cancels the cross terms. Define

$$
O_k(f)=a_k f_k+u_k f_{k+1},\quad
I_k(f)=u_k f_k+(u_k^2/a_k)f_{k+1},\quad p_k=1-k/N.
$$

Normalize **both sums** at length $l$ by $(2N)^l$. Starting from
$r_0(k)=d_0(k)=1$, use the scalar recursions

$$
\begin{aligned}
r_{l+1}(k)&=p_k O_k(r_l)+I_{k-1}(r_l)/N,\\
d_{l+1}(k)&=p_{m-l-1}O_k(d_l)\qquad(k+l+1\le m).
\end{aligned}
$$

Omit the incoming term at zero and the outgoing term at $m$. We can
ignore depths above $m$ after one application. The full sum has normalized
norm at most $\max_k r_m(k)$ by [PairMean](Gram/PairMean.lean).
Indeed squaring the two coordinates of each block and averaging signs
gives $O$ at the parent and $I$ at its child. Each parent has $N-k$
choices and each child one incoming edge.

The normalized distinct norm is at least $d_m(0)$. Restrict to words
whose underlying letters are all different, retaining **both** signs.
With $l+1$ draws remaining the pool has $N-m+l+1$ letters, all unused
in the current string. Delete the chosen letter even on a stay. Both
signs then have the same available suffixes, so their cross terms cancel
in the suffix quadratic form. This proves the lower recursion by induction
([Fresh](Gram/Fresh.lean)). Keeping only up steps shows

$$
d_m(0)\ge64H\prod_{k<m}(1-k/N)\ge64H(1-m^2/N)\ge32H.
\tag{8}
$$

**Control away from the root.** Set $W_0=64$, $W_m=1/(2H)$ and
$W_k=1$ in between. Write $c=1+1/(2m)$. The full update sends $W$
below $cW$. Indeed for $k<m$ the outgoing term is at most
$(1+1/(4m))W_k$ since the last row sends $1/8+1/2$ and all earlier
rows send $1+1/(8m)$ relative to their weight. The incoming term is at
most $40000(m/N)W_k\le W_k/(4m)$ using $u_{k-1}\le64$,
$W_{k-1}\le64$ and $a_{k-1}^{-1}=8m$. At $k=m$ the incoming term is
$5H/N\le W_m$.

For $l\le m$, $c^l\le1+l/m$ by induction. The initial vector is
bounded by $2HW$, and by $W$ wherever the last level cannot be reached
within the available steps. Positivity and propagation by at most one
level per step therefore give [Rare](Gram/Rare.lean)'s bounds

$$
r_m(k)\le4H\quad(k>0),\qquad
r_l(k)\le2W_k\quad(k+l<m).
$$

**Comparison at the root.** Let $\epsilon=100000m/N$. We claim
for $k+l\le m$ that

$$
r_l(k)\le d_l(k)+\epsilon l(1+l/m)W_k.
\tag{9a}
$$

The claim starts with equality. At the next step the difference consists
of $p_{m-l-1}O_k(r_l-d_l)$ and two errors.

* The incoming term is at most $80000(m/N)W_k$, since both contributing
  depths obey the short bound $r_l\le2W$.
* The other error is $(p_k-p_{m-l-1})O_k(r_l)$. At $k+l+1=m$
  it vanishes exactly. With strict inequality both outgoing depths obey
  the short bound, so this term is at most $4(m/N)W_k$.

The errors sum to at most $\epsilon W_k$. The propagated coefficient
grows by at most $c$, with $c(1+l/m)\le1+(l+1)/m$ for $l<m$.
This proves (9a). Together with (8) and the nonroot bound it yields

$$
\max_k r_m(k)\le d_m(0)+12800000m^2/N.
$$

Now (1) sandwiches $d_m(0)$ below $qC\max_k r_m(k)$.
Using $qC\le1$ and $d_m(0)\ge\sqrt N/2$ gives the following normalized bound from
[Short](Gram/Short.lean) and [A](Gram/A.lean).

$$
1-qC\le25600000m^2/N^{3/2}.
\tag{10}
$$

## 6. Combining the ranges

Write $P=m(m-1)/(2n)$. The product $q=\prod_{k<m}(1-k/n)$ satisfies
$P/(1+P)\le1-q\le P$. For the lower bound expand the reciprocal product
using $(1-x)^{-1}\ge1+x$. The upper bound follows by induction on the
product. In particular $P\ge m^2/(4n)$.

Since $1\le C\le1/q$, the quantity $\delta=(1-qC)/(1-q)$ lies in $[0,1]$.
If $n\le6m$ or $\sqrt n<64e^{52}$ this already bounds $\delta$ by an
absolute multiple of $n^{-1/2}+m/n$. Otherwise split as in [A](Gram/A.lean).

* If $262144m^2\le N$, then $P\le1$ and $1-q\ge m^2/(8n)$.
  Divide (10) by this bound and use $N\ge n/3$ to get
  $\delta=O(n^{-1/2})$.
* Otherwise $m^2/n>1/(3\cdot262144)$, so $P/(1+P)$ is bounded below
  by an absolute positive constant. Divide (7) by that constant.

Consequently, for some absolute $K_A>0$,

$$
0\le1-\frac{C-1}{1/q-1}=\delta\le K_A(n^{-1/2}+m/n).
\tag{A}
$$

Choosing $K=\max(K_A,K_B)$ before choosing $m,n$ proves both (A) and
(B) simultaneously, as required by `sharp_rates` in
[Results](Gram/Results.lean).
