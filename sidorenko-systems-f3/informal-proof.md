# Two Sidorenko systems over F₃ answering Questions 5.4 and 5.5 of Kamčev, Liebenau and Morrison

We present the Gowers cube as an alternating square, derive its known
count by two mean-square inequalities and exclude forest presentations
with a common tuple length. The larger example couples three groups by one
zero-sum constraint. Its count depends on a weighted estimate for zero-sum
triples, which we prove below.

## Conventions

References are to [Kamčev, Liebenau and Morrison, arXiv:2107.14413v3](https://arxiv.org/pdf/2107.14413v3),
pp. 2–3 for templates, p. 4 for Definition 1.6 and pp. 16–17 for the questions.
See [the Lean definitions](KLM/Definitions.lean).

Write $F=\mathbb F_3$, $G=F^n$ and $N=3^n$. A scalar solution lies in the
kernel over $F$. A solution in $G$ satisfies the scalar equations in each
coordinate. Full row rank means surjectivity onto the space of right-hand
sides. Irredundancy means that for each pair of different variables some
scalar solution separates them.

For a full-rank irredundant $m\times k$ system, the Sidorenko inequality is

$$
N^m |\mathrm{sol}(A)|\ge |A|^k
$$

for every $A\subseteq G$. We count labelled tuples, including repetitions.
All averages below are uniform, with independent parameters unless specified.
There are $N^{k-m}$ solutions in $G$. Thus for $A$ of positive density
$\alpha=|A|/N$, it suffices to show that the average of $\prod_i f(x_i)$
over these solutions is at least one for $f=1_A/\alpha$. Indeed the average
is $|\mathrm{sol}(A)|/(N^{k-m}\alpha^k)$. The empty set is immediate and
the argument includes $n=0$.

A presentation is any family of linear forms whose common scalar kernel,
after a bijection of variables, is the given kernel. This is equivalent to
equality of row spans after relabelling. Indeed the common kernel is the
annihilator of the row span, and in finite dimension taking the annihilator
twice recovers the subspace, as one sees by extending a basis. Thus we may
undo the relabelling and allow redundant rows throughout.

## Question 5.5 · The alternating square

In [Cycle](KLM/Cycle.lean), take four consecutive pairs
$P_i=(x_{2i},x_{2i+1})$ for $0\le i<4$. Write $S(u,v)=u+v$ and
$D(u,v)=u-v$. Impose

$$
S(P_0)=S(P_1)=a,\quad D(P_1)=D(P_2)=b,\quad
S(P_2)=S(P_3)=c,\quad D(P_3)=D(P_0)=d.
$$

The letters label the common values, so these are four equations on eight
variables. This gives a graph template directly. Each vertex carries a
disjoint ordered tuple and each edge equates the same linear form at its
two ends. Here the tuples cover all variables and the edges run around
$0,1,2,3,0$.

The inverse to $(S,D)$ is $Q(s,t)=(-s-t,t-s)$ since $-2=1$ in $F$.
Thus the four pairs are $Q(a,d),Q(a,b),Q(c,b),Q(c,d)$ for arbitrary
labels. The scalar kernel has dimension four, giving rank four. The eight
coordinate forms are distinct since different pairs use different labels
and within a pair the difference label has opposite signs. Some basis
vector of the label space therefore separates any two coordinates.

These coordinates form the [Gowers $U^3$ cube described by Cho et al.](https://arxiv.org/pdf/2411.18389v1#page=25).
For each of the two labelled choices $s=a,c$, the four entries are

$$
-s-b+i(b+d)+j(b-d),\qquad i,j\in\{0,1\}.
$$

Indeed the offsets from $-s$ are $-b,d,-d,b$. The base point $-a-b$
and steps $a-c,b+d,b-d$ recover all four labels since $2$ is invertible.
Thus we count all labelled affine images of $\{0,1\}^3$, including
degenerate ones. The known Sidorenko bound follows by applying
[Frederickson and Yepremyan’s Theorem 1.11](https://arxiv.org/pdf/2308.13489v1#page=5)
twice, starting with the affinely independent pair $\{0,1\}$.
Here is a direct count.

Put $W(s,t)=f(-s-t)f(t-s)$. Its mean is one by the bijection $Q$.
Averaging over $b,d$ and then using the mean-square inequality twice gives

$$
\mathbb E_{a,c}\big(\mathbb E_b W(a,b)W(c,b)\big)^2
\ge \big(\mathbb E_b(\mathbb E_a W(a,b))^2\big)^2
\ge (\mathbb E_{a,b} W(a,b))^4=1.
$$

The left side is precisely the required product average.

### Why every forest with a common tuple length fails

Every nonzero scalar solution has at least four nonzero entries. Regard
the labels as edge values. A vertex incident to one nonzero edge contributes
two nonzero entries, and one incident to two contributes at least one by
invertibility. If all edges are nonzero this suffices. Otherwise a nonempty
path of consecutive nonzero edges has two endpoints, each contributing two.

Suppose a [forest template](KLM/Forest.lean) presents the kernel. As in
`Template.Forest`, each nonempty edge subset must meet a vertex whose
edges in that subset all lead to one other vertex. This holds for trees
even with parallel edges, by taking an endpoint of a longest simple path
in a component containing an edge. Tuple lengths agree along edges, so a
connected tree has one common positive length. We even allow unused variables.

There must be an edge since the kernel is proper. For each slot, put one
in that slot at every vertex and zero elsewhere. This solves every edge
equation because the tuples agree. The resulting nonzero vectors have
disjoint supports, each of size at least four, so there are at most two slots.

Take a leaf in the full edge set. In any solution copy its neighbour's tuple
onto the leaf. Every incident equation now compares identical tuples and
all others are unchanged. Subtraction gives a kernel vector supported on at
most two positions, hence zero. Corresponding variables at these distinct
vertices agree in every solution, contradicting irredundancy. This proves
[`KLM.question55`](KLM.lean).

## Question 5.4 · Three groups of twelve

In [System](KLM/System.lean) each group $i=0,1,2$ has two variables
$x_i,x'_i$ and five pairs $(y_{ij},z_{ij})$, $0\le j<5$. Write
$d_{ij}=y_{ij}-z_{ij}$. Impose four equations per group and one global equation

$$
d_{ij}=d_{i0}\quad(1\le j<5),\qquad
\sum_{i=0}^2(x_i+x'_i+d_{i0})=0.
$$

Let $t_i=d_{i0}$ and $s_i=x_i+x'_i+t_i$. Choose $s_0,s_1$ freely and set
$s_2=-s_0-s_1$. For each group choose $t_i,x_i$ and the five $z_{ij}$
freely. Then $x'_i=s_i-t_i-x_i$ and $y_{ij}=t_i+z_{ij}$. These choices
are uniquely recovered, giving $2+3\cdot7=23$ independent parameters
and rank $36-23=13$.

For each difference pair, put $(1,1)$ on that pair and zero elsewhere.
For each $x$ pair, use $(1,-1)$ instead. These solutions separate variables in different
pairs and separate the two members of an $x$ pair. Taking $t_i=1$ with
all other free parameters zero separates the members of every difference
pair in group $i$. This proves irredundancy.

### Reducing the count to a weighted triple inequality

For any nonnegative function $h$ on a finite $F$-vector space write

$$
T(h)=\mathbb E_{u,v} h(u)h(v)h(-u-v),\qquad H(h)=\mathbb E_u h(u)^2.
$$

We will prove that whenever $\mathbb E h=1$,

$$
T(h)H(h)^{11}\ge 1. \tag{1}
$$

To see why this is enough, take $f=1_A/\alpha$ as above and set

$$
U(s)=\mathbb E_x f(x)f(s-x),\qquad
R(t)=\mathbb E_z f(z)f(t+z),\qquad
g(s)=\mathbb E_t R(t)^5 U(s-t).
$$

For fixed total $s$ and difference $t$, the five independent pair choices
contribute $R(t)^5$ and the two remaining variables contribute $U(s-t)$.
Thus $g(s)$ is the group average and the full product average is $T(g)$
by the choice of the three totals ([Count](KLM/Count.lean)).

Both $U$ and $R$ have mean one. They have the same second moment $B$.
Indeed expansion gives $H(U)=\mathbb E_{x,y}f(x)f(y)R(x-y)$ by setting
$z=s-x$ in the inner average. Grouping by $x-y$ gives $H(R)$.
In particular $B\ge1$.

Let $M=\mathbb E R^5=\mathbb E g$. Under the probability weights
$R(t)/N$, applying the mean-square inequality to $R$ and then $R^2$
gives $B^2\le\mathbb E R^3$ and $(\mathbb E R^3)^2\le M$.
Thus $M\ge B^4$. Now $h=g/M$ has mean one and is a weighted average of
translates of $U$ with weights $R(t)^5/(NM)$. Squaring before averaging
bounds $H(h)\le H(U)=B$. By (1),

$$
T(g)=M^3T(h)\ge M^3/H(h)^{11}\ge B^{12}/B^{11}\ge1.
$$

This is the estimate in [Convolution](KLM/Convolution.lean). The five pairs
per group supply the fourth power of $B$ needed here.

### A cap bound

We derive a special case of the [Ellenberg–Gijswijt cap bound](https://arxiv.org/pdf/1605.09223v1#page=2)
(Theorem 4 with $q=3$ and $n=39a$). The argument below uses the symmetric
diagonal formulation described in [Tao’s Lemmas 1–2](https://terrytao.wordpress.com/2016/05/18/a-symmetric-formulation-of-the-croot-lev-pach-ellenberg-gijswijt-capset-bound/).

Fix an integer $a\ge0$ and set $V=F^{39a}$. A cap is a set $C\subseteq V$
in which $x,y,-x-y\in C$ implies $x=y$. We claim

$$
|C|\le 3\cdot3^{36a}. \tag{2}
$$

Call a monomial low if its exponents are in $\{0,1,2\}$ and its total
degree is at most $26a$. Let $D$ count these monomials. Give exponents
$0,1,2$ weights $25,15,9$ respectively and multiply across coordinates.
The total weight is $49^{39a}$ and each low monomial of degree $d$ weighs
$3^d5^{78a-d}\ge3^{26a}5^{52a}$. Thus $D\le3^{36a}$ by the integer
comparison $49^{39}\le3^{62}5^{52}$ (direct exponentiation).

Over $F$ the function

$$
\prod_{\ell=1}^{39a}\big(1-(x_\ell+y_\ell+z_\ell)^2\big)
$$

is the indicator of $x+y+z=0$. On $C^3$ this is one exactly when $x=y=z$.
Each factor expands into a constant, three negative squares and three
pairwise products. Every term has degree at most $78a$, so at least one
of its three variable blocks is low.

Choose $w:C\to F$ of maximal support $S$ subject to
$\sum_{x\in C} w(x)m(x)=0$ for every low monomial $m$. If $|C|-|S|>D$,
these $D$ linear constraints have a nonzero solution supported outside
$S$. Adding it to $w$ enlarges the support, a contradiction.

Multiply the diagonal identity by $w(x)$ and sum over $x$. This gives
the matrix indexed by $y,z$ with diagonal $w$ and zeros elsewhere, of
rank $|S|$. In the expansion all terms low in $x$ vanish. Group the
remaining terms low in $y$ by their $y$ monomial, then the rest by their
low $z$ monomial. Each group is a product of a function of $y$ and a
function of $z$, of rank at most one. Thus $|S|\le2D$, proving (2).
[Cap](KLM/Cap.lean) expresses the two dimension bounds by injective
encodings of finite function spaces.

### From caps to weighted triples

For $w:V\to[0,1]$ define the score

$$
\sum_x w(x)-\sum_{x\ne y} w(x)w(y)w(-x-y).
$$

The three positions in each product are distinct since the characteristic
is three. The score is affine in each entry separately, so we can round one
entry at a time to zero or one without decreasing it. For binary weights
retain the selected points $x$ for which no selected $y\ne x$ has $-x-y$
selected. Each discarded point costs at least one ordered term in the
second sum, so the score is at most the number retained. They form a cap.
By (2) every score is at most $3\cdot3^{36a}$ ([Round](KLM/Round.lean)).

Let $p:G\to[0,1]$ have mean $\delta>0$. Pull it back along a uniform
affine map $\phi:V\to G$, choosing the images of a basis under the linear
part and the translation independently and uniformly. Each image is
uniform. For $x\ne y$ the two images are jointly uniform, since $y-x$
can start a basis and translation makes $\phi(x)$ uniform independently
of the linear part. Collisions are allowed. Also
$\phi(-x-y)=-\phi(x)-\phi(y)$ since $-2=1$.

Writing $Q=3^{39a}$, the expected score is $Q\delta-Q(Q-1)T(p)$.
Dividing the score bound by $Q$ gives $\delta\le 3/27^a+Q T(p)$.
Choose the least $a$ with $27^a\delta\ge6$. Since $\delta\le1$,
we have $a\ge1$ and $27^a\delta<162$. The first term is at most
$\delta/2$ and $Q=(27^a)^{13}$. Consequently

$$
\delta^{14}\le 2\cdot162^{13}T(p). \tag{3}
$$

This proves the estimate in [Restriction](KLM/Restriction.lean).

For indicator functions, [Frederickson and Yepremyan, pp. 4–5, Lemma 1.10(c)](https://arxiv.org/pdf/2308.13489v1#page=4)
record the stronger bound $T(p)\ge\delta^{\gamma}$ with $\gamma\approx13.901$.
They trace it to Fox and Pham’s observation from Fox and Lovász’s triangle
removal bound. The same exponent extends to weights in $[0,1]$ by the
standard passage from sets to functions (compare [Fox, Pham and Zhao,
pp. 3–4, equation (1)](https://arxiv.org/pdf/1910.06436v2#page=4)).
Indeed, sample points of $G\times F^r$ independently with probabilities
$p(x)$ depending only on the $G$-coordinate $x$. The expected triple
average tends to $T(p)$ since the probability of repeated points is
$1/(N3^r)$. For the random density $D$, convexity gives
$\mathbb E[D^\gamma]\ge(\mathbb E D)^\gamma=\delta^\gamma$. Our direct estimate (3) suffices for (1).

Finally let $h\ge0$ have mean one, put $H=H(h)\ge1$ and truncate at
$p=\min(h/(2H),1)$. Pointwise $h-h^2/(2H)\le2Hp\le h$.
Averaging gives $\mathbb E p\ge1/(4H)$, while positivity gives
$(2H)^3 T(p)\le T(h)$. Inserting both bounds in (3) yields

$$
1\le C_0 T(h) H^{11},\qquad C_0=2\cdot162^{13}\cdot4^{14},
$$

where we have dropped a factor $1/8$ on the right. The exponent is
$14-3=11$. Apply this bound on $G^r$ to the product of $r$ copies of
$h$. Its mean stays one and both $T$ and $H$ multiply across independent
coordinates. Hence $1\le C_0(T(h)H^{11})^r$ for every positive integer
$r$. A base below one would make the right side tend to zero. This proves
(1) and completes the Sidorenko count ([Weighted](KLM/Weighted.lean)).

### A row that fails in every presentation

Every presentation has a row with nonzero coefficient at $x_0$, since
otherwise the unit vector there would solve the system. Scale that row
to make this coefficient one. It belongs to the row span, and only the
global equation involves $x_0$. Hence its global coefficient is one.
The remaining rows are differences of differences, so the row has form

$$
\sum_{i=0}^2(x_i+x'_i)+\sum_{i,j}c_{ij}(y_{ij}-z_{ij})=0.
$$

We prove failure for arbitrary $c_{ij}\in F$, even allowing zeros
([Obstruction](KLM/Obstruction.lean)).

Work in $F^2$ and sample every variable independently and uniformly from
$A=\{0,e_1,e_2\}$, where $e_1,e_2$ are the standard basis vectors.
A Sidorenko row would vanish with probability at least $1/9$.
Define $K(0)=2$, $K(1,1)=K(-1,-1)=-1$ and $K=0$ elsewhere.

For a fixed offset $t$, let $W_r(t)$ count ordered $r$-tuples from $A$
whose sum plus $t$ is zero. Starting from $W_0=1_{\{0\}}$, use
$W_{r+1}(t)=W_r(t)+W_r(t+e_1)+W_r(t+e_2)$. Six iterations give, with
rows and columns indexed by $0,1,-1$,

$$
W_6=\begin{pmatrix}63&81&81\\81&90&81\\81&81&90\end{pmatrix},
\qquad W_6(t)=81-9K(t).
$$

For independent uniform $Y,Z$ from $A$, the increment $c(Y-Z)$ is zero
when $c=0$. For $c\ne0$ its nine equally likely outcomes comprise three
zeros and each of the six vectors off the diagonal line once. The sum of
$K$ on each coset of that line is zero. Thus the six off-line increments
contribute zero in total after any translation, and

$$
\mathbb E K(t+c(Y-Z))=
\begin{cases}K(t)&c=0,\\ K(t)/3&c\ne0.\end{cases}
$$

Starting at zero and adding all fifteen independent increments yields
an offset $T_0$ with $\mathbb E K(T_0)=2\cdot3^{-b}>0$, where $b$ counts
the nonzero coefficients. The six remaining variables now give probability
$\mathbb E W_6(T_0)/729<81/729=1/9$, as required.
[Certificate](KLM/Certificate.lean) verifies the finite identities directly.

### No decomposition into independent blocks

Suppose coordinatewise multiplication by a scalar vector $m$ preserves
the kernel. Putting $1,-1$ on any two of the six $x$ variables and zero
elsewhere shows by the global equation that all six multipliers equal
some $\lambda$. Putting $1,1$ on any one difference pair and zero elsewhere
shows that its two multipliers coincide, since its new difference must
match the untouched pairs in that group.

In one group now take every pair equal to $(1,0)$ and set one of its
$x$ variables to $-1$, with everything else zero. After multiplication
the five differences must still agree, and their common value must be
$\lambda$ by the global equation. Repeating for each group proves that
$m$ is constant.

If every row of a presentation depended only on variables on one side
of a binary partition, zeroing the other side would preserve solutions.
Each row would either keep its value or evaluate on zeros. The multiplier
would be the indicator of a side, hence constant by the preceding argument.
One side must therefore be empty. Together with the row obstruction this
finishes [`KLM.question54`](KLM.lean).
