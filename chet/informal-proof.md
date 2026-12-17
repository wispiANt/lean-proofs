# Nonnegativity of Mehta’s Chet matrices

Let $m=n-1\ge1$. The indexing convention is that of [Construction 4.27](https://arxiv.org/pdf/2301.08181v1), printed pp. 79–80, with $c_j$ under the sum over $j$. Write $h_0=r$, $h_i=c_{i-1}$ for $1\le i<m$. For $i<m$ put $h_j$ in column $i+1-j$ for $0\le j\le i$, and put $b_i=1-\sum_{j=0}^i h_j$ in column zero. Row $m$ has $b_{m-j}$ in columns $j>0$ and $b_m=1-\sum_{i<m}b_i$ in column zero. All other entries vanish.

We construct positive parameters using power series and then identify them with the truncated trace recursion. In particular the proof does not assume that an arbitrary matrix with this pattern has trace one.

## The series criterion

Let $D$ multiply coefficient $k$ by $k$. With $a>0$, $r=1/a$, and $S_0=G_0=1$, seek
$$
(m-D)S=m(1-azG)/(1-z)^2,\qquad mS DG=-G DS.
$$
The first identity is needed through degree $m$, the second through $m-1$. We require $G_i<0$ for $0<i<m$.

The product rule makes $D(SG^m)$ vanish through $m-1$, hence $SG^m=1$ to that order. Take $H=r/G$ through $m-1$ and set $H_m=0$. Thus $H^m=r^m S$ through $m-1$. The factor $m-D$ annihilates any degree-$m$ discrepancy. Define $A$ by $(H-z)A=H-DH$. Its constant term is one. For every $t\ge1$,
$$
[z^t]H^tA=[z^t](H^t-H^{t-1}DH)+[z^{t-1}]H^{t-1}A.
$$
The first term is zero by the power rule. Induction gives $[z^t]H^t A=1$. Multiplying the first identity by $r^m$ and cancelling the unit $1-z/H$ gives
$$
H^m A\equiv r^m/(1-z)^2\pmod{z^{m+1}}.
$$
At degree $m$ this forces $(m+1)r^m=1$. Conversely, given this root and the equations through $m-1$, the first equation automatically holds through $m$.

Reciprocal multiplication gives $h_i=H_i>0$ for $i<m$. Set $W=z(aG-1)/(1-z)$. Through degree $m$ we have $mW=m-(1-z)(m-D)S$, so $mW_m=S_{m-1}>0$. Also $W_{i+1}-W_i=aG_i<0$ for $1\le i<m$. Hence $b_i=[z^{i+1}]HW>0$ for $i<m$. Since $H_m=0$, multiplying the first identity by $H/m$ and using the power rule gives
$$
b_m-b_{m-1}=[z^m](H-z)/(1-z)^2=[z^m]H^{m+1}\ge0.
$$
This also covers $m=1$.

## Small dimensions

For $1\le m<128$, choose the positive root of $r^m=1/(m+1)$ by continuity. Put $a=1/r$. For $1\le k<m$ the equations become
$$
(m-k)S_k=m\left(k+1-a\sum_{j<k}(k-j)G_j\right),
$$
$$
mk(-G_k)=kS_k+\sum_{0<j<k}(mj+k-j)S_{k-j}G_j.
$$
Both denominators are positive. The formalization proves existence of these sequences and both directions of coefficient extraction.

At scale $Q=2^{256}$ the checker verifies $p^m\le(m+1)Q^m<(p+1)^m$. It stores integer intervals enclosing $QS_i$ and $-QG_i$. For the first recurrence, separate the $j=0$ contribution and subtract $ak$ from the remaining positive terms. For the second, subtract the positive products involving $-G_j$. Bound each positive product by matching endpoints and each subtraction by reversing the endpoints. Divide downwards for a lower bound and take the quotient plus one for an upper bound. The check requires both lower bounds to be strictly positive before proceeding. In particular truncated natural subtraction cannot hide a negative lower endpoint. The soundness proof inducts over the computed prefix. Kernel reduction checks every integer witness, with no coefficient tests needed when $m=1$.

## Large dimensions

Let $m\ge128$, $h=1/m$ in this section. Set $U_0=0$, $S=(1-U)/(1-z)$ and $w=DU/(1-U)$. Define $L_m=0$ and solve backwards
$$
(m-i+2)L_i-(m-i-1)L_{i+1}=1/i,\qquad 1\le i<m.
$$
All these $L_i$ are positive. We shall work inside $0\le U_i\le21L_i/20$.

For $x=ih$, $Y=iL_i$ put $P(x)=(18+24x-8x^2)/100$ and $\beta(x)=(5+13x)/20$. Backward induction gives $Y\le P(x)$ because
$$
h(x+h)+(1-x-h)xP(x+h)\le(1-x+2h)(x+h)P(x).
$$
The polynomial sign check is in `Large.supersolution`. It uses $0\le h\le1/128$, $0\le x\le1$ and a square times $1-x$. Write $F=\sum_{1\le j<i} L_j$, $B=\sum_{1\le j<i}jhL_j$, $K=x+(1-x)Y$, $J=x^2/4+x(1-x)Y/2$. Summing the recurrence with weights $j$ and $j^2$ gives
$$
F+B=(1-1/i)K,\qquad B=(1-1/i)(mJ+x/2)/(m+1).
$$
Since $0\le J\le x/2$, induction in $w_i=iU_i+\sum_{1\le j<i}U_jw_{i-j}$ gives
$$
0\le w_i\le\tfrac{21}{20}(Y+\beta F-13B/20)
\le\tfrac{21}{20}(Y+\beta K-(\beta+13/20)J)\le\beta(x).
$$
For the last step the expression increases in $Y$. After substituting $P(x)$, the gap times 160000 is a sum of $x^j(1-x)^{5-j}$ with coefficients $2200,24112,37740,28516,9100,780$. In particular $w_i\le9/10$.

Take $a=1+h(1+(m-1)U_1)$. Telescoping the $L$ recurrence after multiplication by $(m-i)(m-i+1)$ gives $(m-1)L_1\le H_{m-1}-1$, where $H_j$ here is the harmonic number. Grouping terms up to 127 and bounding the remainder by $1/128$ per term gives $H_{m-1}\le6+(m-128)/128$. Thus $1<a\le21/20$.

With $G_0=1$ compute
$$
i(-G_i)=h(1-w_i+E_i),\qquad E_i=\sum_{1\le j<i}G_j(1-w_{i-j}).
$$
Inductively $-hH_{i-1}\le E_i\le0$ and $hH_{i-1}<1/10$, hence $0<-G_i\le h/i$. This is the second series equation because $DS/S=z/(1-z)-w$.

It remains to solve
$$
N_i=(1-ih+h)U_i+aG_i=(1-ih-h)U_{i+1}.
$$
At $U_i=0$, $N_i<0$. At $U_i=21L_i/20$, use $w_i\ge iU_i$, $E_i\le0$ and $a\le21/20$ to get
$N_i\ge(1-ih+h+ah)U_i-ah/i>(1-ih-h)21L_{i+1}/20$.
Starting with $U_1$ in its interval, divide by the positive next coefficient for $i<m-1$ and clamp the result to its interval. The final residual $N_{m-1}$ is continuous. A hit on a lower or upper face propagates to the same face at every later index, giving a strictly negative or positive residual respectively. The intermediate value theorem gives a zero, where no clamping was active. This solves all equations, including the last with zero right coefficient. Substituting $S_i=S_{i-1}-U_i$ and telescoping gives $mW_i=S_{i-1}+(m-i)U_i$ for $1\le i\le m$, equivalent to the first series equation.

## Identification by traces

For $C$ formed from these coefficients, let $d(s,t)$ be the sum of coordinates at least $s$ in $e_0 C^t$. For $0\le s\le t\le m$,
$$
d(s,t)=[z^{t-s}]H^t A.
$$
For $s=0$ this is the diagonal identity and row normalization. For $s>0$ and $i<m$, the tail of row $i$ is the sum of $h_j$ over $j\ge0$ with $j+s\le i+1$. The row after $t-1$ steps is supported through $t-1$, so interchanging the finite sums gives the convolution with $H$. At $t=m$ the tails are $(m+1-s)r^m$. Their differences give a uniform row. Reflection across the antidiagonal and the border definition give unit column sums, so that row is stationary.

The matrix with rows $e_0 C^t$, $0\le t\le m$, is lower triangular with diagonal $r^t$. In this basis right multiplication by $C^k$ sends row $t$ to row $\min(t+k,m)$. For $k>0$ only the last row is fixed, so the trace is one.

Let $T$ retain only $h_j,b_j$ with $j<k$, for $1\le k<m$. Expand the trace difference by telescoping $C^k-T^k$ and cycle each product to put $C-T$ first. Every product of the other $k-1$ factors vanishes above superdiagonal $k-1$ and equals $r^{k-1}$ on that diagonal. In $C-T$ the only entries that can contribute are the $h_k$ in rows $k$ through $m-1$. Thus
$$
1-\operatorname{tr}(T^k)=k(m-k)r^{k-1}h_k.
$$
The denominator is positive. These are exactly Mehta’s equations, and induction gives uniqueness on the whole prefix. The positive borders and coefficients therefore belong to the prescribed matrix, proving entrywise nonnegativity.
