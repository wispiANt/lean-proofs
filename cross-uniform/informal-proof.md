# Proof of the two-family product theorem

Write $C$ for the largest threshold model size in the [statement](README.md).
In Lean the labels are `Fin n`, so the first label has index zero.
All probabilities below are finite averages. The order comparisons use
rational weights.

## 1. Models and initial cases

Two members of $\mathcal F_j(S)$ meet in at least $2(t+j)-|S|=t$
points of $S$. Thus two copies of a largest model attain $C^2$.
The index zero gives a positive size. A block that does not fit gives
an empty supremum of value zero.

If $n+t\le 2k$, the whole layer is admissible on both sides and is
itself a model for $j=\lfloor(n-t)/2\rfloor$, by counting in a block
of size $t+2j$. Only two full layers can attain the product. If
$t=1$ and $n=2k$, only complementary sets conflict across the pair.
The sum of the sizes is therefore at most the layer size, and a star
paired with itself gives equality with equal sizes. Applied to each
model, the same sum bound shows $C$ is half the layer size. Maximizing
the product requires equal halves and every allowed partner, exactly
as stated. If $t=k$, any two cross partners must coincide, so the only
positive products come from two copies of a singleton family.

## 2. Choosing the block

In the remaining range let $d=k-t$ and $u=n+t-2k>0$. Relabeling
does not affect model size. On enlarging the block by two, the gains
use both new labels with $t+j-1$ old hits, and the losses use neither
with $t+j$ old hits. Thus for consecutive model sizes

$$
C_{j+1}-C_j=
\binom{t+2j}{t+j-1}\binom{n-t-2j-2}{d-j-1}
-\binom{t+2j}{t+j}\binom{n-t-2j-2}{d-j}.
$$

The binomial recurrence gives the sign of $(t-1)(d-j)-(u-1)(j+1)$.
Chaining these comparisons gives size $C$ at every listed index.
Choose $s=\min(d,\lfloor(t-1)(d+1)/(t+u-2)\rfloor)$, the larger
index in a tie. Write $r=d-s$, $K=t+s$, $L=u+r$, $M=K+s$ and
$N=L+r$. The adjacent comparisons give

$$
R=\frac{KL}{(s+1)(r+1)}>1,\qquad
R\le\frac{K(K-1)}{s(s+1)}\ (s>0),\qquad
R<\frac{L(L-1)}{r(r+1)}\ (r>0).
$$

Equality in the first upper bound forces a tie with $s-1$.
If $t=1$ then $s=0$, and if $u=1$ then $r=0$.

## 3. Shifts and random prefixes

Assume $0<|\mathcal A|\le|\mathcal B|$ by symmetry, since an empty
family gives a strict bound. Shift both families toward earlier labels,
replacing a later label by an absent earlier one whenever the resulting
set is new to that family. This preserves sizes and ranks. A new deficient
pair would have one moved member and an unmoved member with the old
label but without the new one. The latter's exchanged copy was already
present, contradicting the original intersection condition. Each
effective shift decreases the sum of labels, so we reach shifted families.

A shifted test stays true when a label is replaced by an absent earlier
label. A downset is closed under taking subsets. In a uniform random order
of $m$ labels let $S_j$ be the first $j$ labels, $J$ the last successful
prefix rank for a shifted downset, and $J=-1$ for no success.
Use increasing positive weights $W_{-1},\ldots,W_m$ with log-convex
$d_j=(W_j-W_{j-1})/\binom mj$. Assume for $0<j<m-h$ that

$$
j(m-h-j)(W_j-W_{j-1})\le mhW_{j-1}.
$$

For any shifted test on $a$-sets with $0\le a\le m-h$ and $h>0$,
the probability that $S_a$ passes, weighted by $W_J$, is at most the
uniform probability that an $(a+h)$-set contains a passing $a$-set.

Lean generates orders by inserting the first label in a uniform slot
of an order on the remaining labels. The downset sections excluding
and including this label have last ranks $J_0,J_1$ with
$J_1\le J_0\le J_1+1$ by down-closure and shifting. When they differ,
$J=J_0$. When they agree at $\ell-1$, the first $\ell$ slots give
$J=\ell$ and the rest give $J=\ell-1$. Hence under the tilt the
chance of insertion in the first $a$ slots is at most $(a+h)/m$.
Indeed the coefficient of $\Delta W_\ell$ in the required inequality
is $m\min(a,\ell)-(a+h)\ell$, at most $\ell(m-h-\ell)$ in the interior
and nonpositive outside. For $0<a<m-h$ equality needs $\ell=a$ and
a tight weight ratio. The including test indicator dominates the
excluding one by shifting, so this bounds the split between the two
tests. The uniform shadow splits with exactly these coefficients,
since a witness avoiding the first label can be shifted to use it.

Both child tests need the same slot-averaged weight. Put
$W'_j=W_j+(j+1)\Delta W_{j+1}/m$. Unite the including downset
section with the excluding section truncated at a random rank $B$
having $\Pr(B\ge j)=d_j/(d_j+d_{j+1})$ for $0\le j<m$.
These tails decrease by log-convexity. The new last rank is
$\max(J_1,\min(J_0,B))$. Substituting the two cases above gives
the slot-averaged weight as the expectation of the child weight
at that rank. The normalized child differences are $d_j+d_{j+1}$,
again log-convex, and the child ratio follows from the two neighboring
parent ratios. Apply induction to each truncation and average before
dividing by the weight. The endpoints use the empty prefix or full
shadow directly.

Equality for a nonconstant test forces a tight ratio at its rank.
Indeed a difference between the two section tests along an order
requires the slot bound to be tight. Without such a difference,
realizing every nested pair of prefixes gives agreement along all
inclusion edges, hence constancy by exchanges. For geometric weights
$R^J$ and $m=2v+1+h$, the required upper bound on $R$ is
$(m-v)(m-v-1)/(v(v+1))$ for $v>0$, by maximizing $j(m-h-j)$.
Only $v,v+1$ can be tight. With $v=0$ only endpoints arise.
Tightness passes to both child tests at the largest truncation,
which has positive mass. Tight child ratios require two consecutive
tight parent ratios. Only $v$ remains after one step and none after
two. Thus at rank $v+1$ a nonconstant tight test has empty excluding
section and its including section is full or requires the next
label. It requires the first label alone or both first labels.

## 4. Two orders on the layer

Let $P$ be the first $M$ labels ordered in reverse and $Q$ the last
$N$ in forward order. A $k$-set $F$ is encoded by its omissions
$P\setminus F$ and additions $F\cap Q$, of sizes $s+i,r+i$ for
some displacement $i$. The layer size and cumulative count are

$$
D_i=\binom M{s+i}\binom N{r+i},\qquad H_i=\sum_{j\le i}D_j,
$$

with counts zero for invalid binomial arguments in $D_i$. In particular
$H_0=C$. Take independent orders on the two blocks with prefixes $U_a,V_c$.
Test whether a member of $\mathcal A$ has omissions containing
$U_{(s+i)_+}$ and additions containing $V_{(r+i)_+}$. A request
larger than its block fails. The tests are nested and eventually
succeed as $i$ decreases. Let $I$ be the last success, including
tests below the support of $D_i$. A witness can be shifted from
$Q$ to $P$ while retaining both requests until displacement
$\max(i,-s,-r)$. At a genuine layer the two prefixes specify
a unique candidate set, uniformly distributed on the layer before
conditioning on success. Success is equivalent to that candidate being
in $\mathcal A$. Summation yields
$|\mathcal A|=\mathbb E H_I$.

Tilt the joint distribution by $R^I$, writing $\Pr_*$ for normalized
probability. At a genuine displacement $y$ set $i=1-y$ and
$a=(s+i)_+$, $c=(r+i)_+$. A member of $\mathcal B$ cannot have
both coordinates disjoint from a successful pair of requests.
Otherwise a minimal witness would meet it in at most
$K-y-a+r+\max(i,-s,-r)-c\le t-1$ points. The complements of
the two coordinates of a uniform set at $y$ are independent uniform
sets of sizes $K-y,L-y$.

First fix the order on $P$. As the order on $Q$ varies, either
$I<-r$ is constant, or $r+I$ is a shifted downset cutoff by nestedness.
The same holds with the roles exchanged. Apply the prefix comparison
on $Q$ with $h=u-1,v=r$ to replace its test by the uniform shadow
at size $L-y$. For each enlarged second set, the resulting test on $P$
is shifted. Average its conditional comparisons over the original
second order, using $h=t-1,v=s$ on $P$. This preserves the correct
tilted marginal at the intermediate step. Every set contains the empty
request, and when $h=0$ the corresponding block has size one.
The two enlarged sets therefore contain a successful pair with
probability at least $\Pr_*(I\ge1-y)$. Consequently the density of
$\mathcal B$ at $y$ is at most $\Pr_*(I\le-y)$, and

$$
|\mathcal B|\,\mathbb E R^I\le\mathbb E[R^I H_{-I}].
$$

## 5. Comparing the tails

Set $D=D_0$, $w=1/R$, $z=\sqrt w$, $C'=C/D$,
$\rho=(1-w)C'$ and $\kappa=1-\rho$. Write
$L_j=H_{-j}/D$, $U_j=H_j/D$ for $j\ge0$, and factor the increments as

$$
L_j-L_{j+1}=w^j P_j,\qquad
w^{j+1}(U_{j+1}-U_j)=Q_j.
$$

Both sequences start at one since $D_1=RD$. The binomial recurrence
gives decreasing successive factors below one, taken as zero after
the support ends. Define $T_j=w^jP_j-(1-w)L_j$.
Comparing successive lower-tail terms backwards from the end of support
gives $L_{j+1}\le w(P_{j+1}/P_j)L_j$ while $P_j>0$.
Thus $0<\kappa<1$, $T_j\ge\kappa w^jP_j$, and direct subtraction gives
$T_{j-1}-T_j=w^j(P_{j-1}-P_j)$.

We claim $\sqrt{Q_j}<\rho+\sqrt{\kappa T_j}$ for $j\ge1$.
If $s=0$, then $C'=1$, $w\le1/K$ and
$Q_j\le Q_1=((K-1)/(2K))((L-1)(r+1)/(L(r+2)))<(1-w)^2$,
using $K\ge2$ for the last comparison or $Q_1=0$ if $K=1$.
The other zero case is symmetric.

Otherwise, at a step with $P_{j-1}>0$, put
$c=P_j/P_{j-1}$ and $b=Q_j/Q_{j-1}$. Each ratio is a product of
two factors from $(p,k')=(s+1,K),(r+1,L)$. With $x=p/k'$ and
$v=j/p$, we have $2\le p<k'$ and $0<v\le1$. The factors are
$c_*=(1-v)/(1+xv)$ and $b_*=(1-xv)/(1+v)$. Thus $c_*\le b_*$.
Since $1+xv-\sqrt{x}(1+v)=(1-\sqrt{x})(1-v\sqrt{x})>0$,
we get $\sqrt{x}(1-c_*)<1-b_*$. Rationalizing the difference and squaring gives
$2(\sqrt{b_*}-\sqrt{c_*})^2\le v^2(1-x)$, using
$v/(1+xv)\le\sqrt v/(1+x)$ and $v/(1+v)\le1/2$.
Since $x/(1-x)\le p$ and $p\ge2$, this implies
$\sqrt x(\sqrt{b_*}-\sqrt{c_*})\le j(1-\sqrt x)$.

Expanding the difference of products now gives $z(1-c)<1-b$ and
$z(\sqrt b-\sqrt c)\le j(1-z)$, where $z=\sqrt{x_1x_2}$.
Using $jz^{j-1}(1-z)\le1-z^j$ yields
$z^j(1+\sqrt b)\le1+z\sqrt c$. Rationalize the drop in $\sqrt{T}$
and use the lower bound on $T$ to obtain

$$
\sqrt\kappa(\sqrt{T_{j-1}}-\sqrt{T_j})
\le z^{j+1}\sqrt{P_{j-1}}\frac{1-c}{1+z\sqrt c}
<\sqrt{Q_{j-1}}(1-\sqrt b).
$$

Here $P_{j-1}\le Q_{j-1}$ follows by multiplying the factor
comparisons. Hence $\sqrt{Q_j}-\sqrt{\kappa T_j}$ decreases strictly
from $\rho$ at the first step and cannot increase afterwards, even
when the lower tail vanishes.

## 6. A pointwise inequality and the product

For $0<a\le C'$ put $S=(1-w)(C')^2+\kappa a$ and
$G(E,F)=S((1-w)a+E)-aF$. At $j=0$,
$G(T_0,Q_0)=(1-w)\kappa(C'-a)^2$. For $j>0$ the identity

$$
G(T_j,Q_j)=(1-w)(C'\sqrt{T_j}-a\sqrt\kappa)^2
+a\left((\rho+\sqrt{\kappa T_j})^2-Q_j\right)
$$

makes it strictly positive by Section 5. Set
$E_j=w^j-(1-w)L_j$ and $F_j=w^j(\kappa+(1-w)U_j)$.
The pair starts at $(T_0,Q_0)$ and its next value is $w$ times
its current value plus $1-w$ times $(T_j,Q_j)$. Therefore
$G(E_j,F_j)\ge0$, with equality possible only at $a=C'$ and $j\le1$.
Also $F_j\le1$ since $Q_j\le1$.

Divide this gap by $1-w$ to get
$N_j(a)=w^j((C')^2-aU_j)-S(L_j-a)\ge0$.
For the other sign put $V_j(a)=(C')^2-aL_j-w^jS(U_j-a)$.
Expanding gives

$$
C' V_j(a)=aN_j(C')+
C'(C'-a)\left(C'(1-F_j)+w^j\kappa(C'-a)\right).
$$

This is nonnegative with the same necessary equality conditions.
Undoing normalization, with $x=aD$ and $\sigma=SD>0$, gives for all
integers $i$

$$
\sigma(H_i-x)\le R^i(C^2-xH_{-i}).
$$

The slope is rational for rational $x$. Equality needs $x=C$ and $|i|\le1$.
Take $x=\min(C,|\mathcal A|)$ and average at $i=I$.
The mean on the left is nonnegative and the mean on the right is
at most $(C^2-x|\mathcal B|)\mathbb E R^I$. Since
$|\mathcal A|\le|\mathcal B|$, this excludes $|\mathcal A|>C$,
hence $x=|\mathcal A|$ and the bound follows. Equality forces both
sizes to equal $C$, every pair of orders to have $|I|\le1$, and every
genuine layer comparison to be tight.

## 7. Recovering the families

At equality every set omitting fewer than $s$ labels of $P$ lies
in $\mathcal A$, and none omitting more than $s+1$ does. This follows
by realizing the prescribed prefixes. The strict ratio bound on $Q$
forces every relevant tight test there to be constant at fixed
omissions. If $\mathcal A$ differs from $\mathcal F_s(P)$, equal
sizes give a member with $s+1$ omissions. The test on $(s+1)$-sets
of omissions having a witness is therefore nonempty. It cannot include
every set containing the first label. Otherwise extend each $s$-set
of omissions by that label or another if necessary. Down-closure of
requests and constancy on $Q$ give every member of $\mathcal F_s(P)$,
a contradiction by size.

Section 3 applied on $P$ now forces a tight ratio, $s>0$, and a test
requiring both first labels, say $Z$. Thus $s-1$ is optimal. Every
member of $\mathcal F_{s-1}(P\setminus Z)$ omits at most $s-1$
labels outside $Z$ within $P$. Enlarge its omissions together with
$Z$ to size $s+1$ and use the same lifting argument. This proves
containment in $\mathcal A$, hence equality by optimal size.

Once $\mathcal A=\mathcal F_j(S)$, any nonmember of that model misses
at least $j+1$ block points. Extend these to $t+j$ block points and
then to a $k$-set avoiding the nonmember as far as possible. Its overlap
is at most $t-1$, since $2k-n<t$. Thus $\mathcal B$ is contained in
the same model and has the same size.

Finally undo each shift from label $y$ to $x$. Ambiguity is possible
only if $x\in S$ and $y\notin S$. A set with a choice of $x$ or $y$
is specified by $j$ omissions from $S\setminus\{x\}$ and $k-t-j$
additions from the outside excluding $y$. If two such choices across
the families have disjoint omissions and disjoint additions, their
bases meet in just $t-1$ points, forcing agreement on the label.
In each coordinate the rank is zero or the available size exceeds
twice the rank, by optimality. Two choices differing by one exchange
therefore have a common disjoint neighbor. Connecting by exchanges
makes the choice constant and common to both families. This restores
either the same block or its exchange of $x$ with $y$. Reversing every
shift proves necessity. Model admissibility and optimal size, together
with Section 1, prove sufficiency.
