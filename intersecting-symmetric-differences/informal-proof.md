# Counting symmetric differences

Let $\mathcal F$ be an intersecting family of $k$-sets on $[n]$, where $n\ge10k$.
Write $\mathcal D=\{A\triangle B:A,B\in\mathcal F\}$, counting each set once.
The same member can be used twice. Since every pair must intersect, at $k=0$
the family is empty. At $k=1$ the family contains at most one singleton.
The bound is then one, attained exactly by a full star. Take $k\ge2$ below.

## The benchmark

Put $q=k-1$, $r=2q$ and $N=n-1$. If $D=A\triangle B$, then

$$|D|+2|A\cap B|=2k.$$

Thus only even sizes through $r$ occur. In the full star $\mathcal S_x$ all
differences avoid $x$. Conversely, split any $2i$-set avoiding $x$, $0\le i\le q$,
into two $i$-sets. Add $x$ and the same $q-i$ points outside the original set
to both halves. There are enough points since $N-2i\ge q-i$. This gives

$$|\mathcal{SD}(\mathcal S_x)|=B:=\sum_{i=0}^{q}\binom N{2i}.$$

We will show that $|\mathcal D|\ge B$ forces containment in a star.

## A cross-intersection estimate

Suppose $\mathcal A,\mathcal B$ are families of $r$-sets on $M\ge5r$ points,
$r>0$, and each member of one meets every member of the other. We claim

$$4|\mathcal A|\ge\binom Mr \quad\Longrightarrow\quad
4|\mathcal B|+|\mathcal A|\le\binom Mr.$$

Complement the members of $\mathcal B$ inside the ground set. Their
$r$-shadow, the collection of all $r$-subsets of these complements, avoids
$\mathcal A$. Its size is at most $\binom Mr-|\mathcal A|$.

We use the classical Kruskal–Katona theorem in the following form. Among
families of a fixed number of $d$-sets, an initial segment in colex order
minimizes the size of the shadow at each rank at most $d$. Of two distinct
sets the later one contains the largest point where they differ. Consequently
all $d$-sets on an initial block of points come first.

Take $d=M-r$. If the complements numbered at least $\binom{M-1}d$, their
shadow would contain at least $\binom{M-1}r$ sets by this theorem. Indeed the
first $\binom{M-1}d$ sets cover every $r$-set on the first $M-1$ points.
But $\binom{M-1}r=(1-r/M)\binom Mr\ge\frac45\binom Mr$, whereas the shadow
has size at most $\frac34\binom Mr$.

Thus the colex segment of size $|\mathcal B|$ fits on $M-1$ points. Call its
$r$-shadow $\mathcal R$. Every segment member contains $\binom{M-r}r$ members
of $\mathcal R$. Each member of $\mathcal R$ lies in at most
$\binom{M-r-1}{r-1}$ segment members, by choosing their complements within
the smaller ground set. The ratio of these degrees is $(M-r)/r\ge4$. Hence

$$4|\mathcal B|\le|\mathcal R|\le\binom Mr-|\mathcal A|,$$

where the last inequality uses the shadow theorem a second time. This
argument works on any subset of the original ground set.

## Finding a frequent color

Let $T$ consist of the differences of size $r$, and put $C=\binom nr$.
For $1\le j\le r$ the ratio $\binom n{j-1}/\binom nj=j/(n-j+1)$ is at most
$1/4$. Descending two ranks costs a factor at most $1/16$, so all lower even
levels together contain at most $C/15$ sets. Since $\binom Nr\ge4C/5$,
our assumption gives

$$|T|\ge B-C/15\ge 11C/15.$$

For each $D\in T$ choose one witnessing pair. Its intersection is a singleton
$\{x\}$ by the size identity. Color $D$ by $x$. Both witnesses are contained
in $D\cup\{x\}$ and for each $y\ne x$ at least one omits $y$.

Disjoint top differences have the same color. Otherwise, for colors $x,y$,
choose a witness of the first omitting $y$ and a witness of the second
omitting $x$. Any point common to them would be in both differences.
This contradicts intersection of the family.

If every color class had size below $C/4$, accumulate whole classes until
their union $\mathcal A$ first has size at least $C/4$. Then $|\mathcal A|<C/2$
and the remainder has size greater than $11C/15-C/2=7C/30$.
The two groups cross-intersect. The estimate above bounds the remainder by
$(C-|\mathcal A|)/4\le3C/16$, a contradiction.

## Charging differences to missing sets

Fix a color $x$ with class $H$ of size at least $C/4$. Write
$U=[n]\setminus\{x\}$ and let $\mathcal M=\binom Ur\setminus H$, $m=|\mathcal M|$.
Then $H\subseteq\binom Ur$. On $U$ the top differences of other colors
cross-intersect $H$. Since $N\ge5r$ and $4|H|\ge\binom Nr$, at most $m/4$
such differences avoid $x$. Allowing every lower even set on $U$ gives

$$|\{D\in\mathcal D:x\notin D\}|\le B-m+m/4.$$

Let $L$ consist of **all** differences containing $x$. Count disjoint pairs
$(D,E)\in L\times\mathcal M$. Choose witnesses $A,B'$ for $D$ with
$x\notin A$. If $|D|=2i$, their union has size $k+i\le2k-1=r+1$ and
contains $x$. Every $r$-set $E$ outside that union is disjoint from $D$ and
belongs to $\mathcal M$. Indeed if it had color $x$, its witness inside
$E\cup\{x\}$ would miss $A$. This gives at least $\binom{N-r}r$ neighbors
per $D$, independently of $i$.

Conversely, for fixed $E$, deleting $x$ injects its neighbors into the odd
subsets of $U\setminus E$ of size at most $r-1$. Set $P=N-r\ge4r$.
Consecutive downward binomial ratios through rank $r$ on $P$ points are at
most $1/3$. Thus

$$\sum_{i=0}^{q-1}\binom P{2i+1}
\le \binom Pr\sum_{j\ge0}3^{-1-2j}
=\tfrac38\binom Pr\le\tfrac12\binom Pr.$$

Only the final half bound is needed. Both binomial sum bounds also follow
by induction, adding one level at a time. Comparing the two counts and
canceling $\binom Pr>0$ gives $2|L|\le m$.

## Equality

Adding the two parts gives $B\le|\mathcal D|\le B-m/4$, so $m=0$.
If a member missed $x$, there would be an $r$-set in $U$ avoiding that
member since $N-k\ge r$. It has color $x$, so its witnesses also avoid the
member, an impossibility. Hence $\mathcal F\subseteq\mathcal S_x$.
Its differences are a subset of the star's differences, and reaching $B$
forces equality of these finite sets. Conversely, realizing every difference
of the containing star attains $B$ by the benchmark count. This proves both
the bound and its sharpness criterion.
