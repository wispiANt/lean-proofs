# Why three polytopes suffice

## 1. The equality test

The question in Chan and Pak, [arXiv:2309.05764v3](https://arxiv.org/abs/2309.05764v3), §10.8, concerns the number of distinct bodies in the hardness statement for equality in Alexandrov–Fenchel. We prove an implication. Assume a language in PH agrees with the promised equality test. We will put the comparison of two perfect three-dimensional matching counts in PH, and deduce a finite collapse. The proof uses the ordinary normalization $V(H[n])=\mathrm{vol}_n(H)$.

For a finite poset $P$ with minimal mark $x$, write $P'=P-\{x\}$, let $e(P)$ count linear extensions and put $r(P)=e(P)/e(P')$. Even the empty order has one extension. Adding a greatest element preserves both counts because its position is forced. Thus we can pad two marked orders $P,Q$ to equal size $m\ge2$, including singleton orders. We first reduce $r(P)=r(Q)$ to one equality query.

## 2. The bodies

Use $m-1$ coordinates $u$ for $P'$, $m-1$ coordinates $v$ for $Q'$, a shared marked coordinate $w$ and an interval coordinate $z$. Their total is $n=2m$. For nonnegative $p,q,d$, take the region $R(p,q,d)$ given by

* $0\le u_i\le p$, antitone on $P'$, and $0\le v_j\le q$, monotone on $Q'$,
* $0\le w\le p+q$ and $0\le z\le d$,
* $u_i\le w$ for $x<i$ and $w-v_j\le p$ for $y<j$, where $y$ is the mark in $Q$.

Every row is a difference of two optional unit vectors. The column criterion of Tau Ceti applied to the transpose gives total unimodularity. The bodies are closed, bounded, convex and contain zero. For the sums used here, the first triple is strictly positive and the second is nonnegative. Adding the defining inequalities gives one inclusion into the region with summed parameters. For the reverse inclusion write $p,q,d$ for the totals and split the marked coordinate as $\min(w,p)$ and $w-\min(w,p)$. The first part completes the reversed $P$ block and the second completes the $Q$ block. Divide these blocks by $p,q$ respectively and the interval coordinate by $d$. For each summand multiply the three normalized blocks by its three parameters and recombine the marked coordinate. This preserves the inequalities, and the two results add to the given point. A zero parameter in the second summand is allowed.

Set $K=R(2,1,1)$, $L=R(1,2,1)$ and $C=R(1,1,0)$. The first two have full span, and the third spans $z=0$. To isolate each unmarked basis vector, subtract the indicator of the strict principal ideal from that of the weak one on the reversed side, using filters on the other side. Lean fixes $w=p$ in both constructions. The $w$ unit vector itself is feasible, as is the $z$ vector when $d=1$. Since zero belongs to each body these ranks are also affine dimensions. A nonempty $P'$ allows a coordinate value 2 in $K$ forbidden in $L$. The $z$ interval distinguishes both from $C$.

## 3. Computing the mixed volumes

The cut $w=p$ has zero ambient measure. Below the cut, the remaining constraints give the product of the scaled order polytopes of the dual of $P$ and of $Q'$, times the interval. Above it, translating $w$ by $-p$ gives the corresponding product for the dual of $P'$ and for $Q$. Coordinate permutations and these translations preserve volume. Reversing the order preserves the extension count. The order polytope volume theorem therefore gives

$$
\mathrm{vol}\,R(p,q,d)=d(ap^mq^{m-1}+bp^{m-1}q^m),\quad
(a,b)=\frac{(e(P)e(Q'),e(P')e(Q))}{m!(m-1)!}.
$$

For $H=R(p,q,d)$, extract the quadratic coefficient of $\mathrm{vol}(C+tH)$. The volume polynomial theorem gives $D V(H,H,C[n-2])$ with $D=\binom{n}{2}$. The displayed formula gives
$d[a(mp+(m-1)q)+b((m-1)p+mq)]$.
Lean cancels the factor $t$ and differentiates the remaining polynomial at zero. Apply this identity to $K,L,K+L$ with the last parameter triple $(3,3,2)$. By symmetry and additivity the cross volume is the arithmetic mean of the two diagonal volumes. All three are positive. The diagonal difference times $D$ is $a-b$. Thus equality holds exactly when $a=b$, equivalently $r(P)=r(Q)$.

## 4. Making the queries and certifying counts

The formal input bundles two rows for each of the three systems. It uses one header followed by one column per coordinate. The code in BinaryWire is injective on symbol lists. For a promised input there is at least one block because the bodies differ. Header count and total symbol count recover the dimension. Positive and negative flags recover even missing endpoints. Request enumerates the two special vertices and then the unmarked vertices, marked comparisons and weak order pairs of each side. Numbering places each mark at the start of its poset presentation and assigns separate output slots to $w,z$. Every block uses polynomially many tests and fixed bit strings. EmitTime and Oracle prove the resulting PH pullback for families with polynomial-time sizes and comparison predicates.

To compare quotients, the construction of Chan and Pak, Lemma 7.3, gives a marked order with ratio
$|H|+(1+r(J)/r(H))^{-1}$. The two possible orders of the bridge and pivot give two ordinal sums. In one, a new mark shuffles with the dual of $H$ before the pivot and $J'$. In the other it shuffles with the dual of $H'$ before the pivot and $J$. These alternatives put the bridge at the original mark of $H$ or $J$, respectively. The number of insertion slots is $|H|+1$ or $|H|$, and deleting the mark removes this factor. This gives counts
$(|H|+1)e(H)e(J')+|H|e(H')e(J)$
and $e(H)e(J')+e(H')e(J)$ after deletion. Equalize the two denominator orders in size, then pad the outputs. Injectivity of the displayed expression in the positive quotient gives the desired comparison.

Starting from a singleton, add a minimal element below every old element except the mark. Keeping the mark or switching to the new one gives $1+r$ or $1+1/r$. Euclidean division realizes any $N/b\ge1$ with word length one less than its Euclidean quotient sum $s(N,b)$. To keep certificates short, let $A=e(P), B=e(P')$ and $d=|P|$. Inserting the mark first always works, and there are at most $d$ insertion slots, so $B\le A\le dB$.

For $N<2^k$, the proof bounds $\sum_{b=1}^N s(N,b)$ by $2Nk^2$. At a division of $a$ by $r>0$, the Euclidean state has $ua+vr=N$ and $ub\equiv\pm r\pmod N$, starting with $u=1,v=0$. The next coefficients are $v+\lfloor a/r\rfloor u,u$. Put $g=\gcd(N,u)$ and $r=gi$. Charge the quotient at most $N/(ugi)$ to $(u,i)$. Remainders strictly decrease. For fixed $(u,i)$ there are at most $2g$ eligible values of $b$. Summing gives twice $N$ times the square of the harmonic sum, bounded by dyadic grouping. Averaging both costs over $1\le b\le B$ yields a common denominator with total cost at most $2(d+1)(1+\mathrm{size}(A))^2$, where size means binary length. Since $A\le d!$, this is polynomial in $d$.

Guess the two words for $A/b,B/b$. Compute their ratios by binary additions and swaps, and use the quotient comparison against $r(P)/1$. Comparing the same quotient with a proposed rational verifies a claimed ratio. The machine checks rational arithmetic exactly. Along a sorted presentation guess all suffix extension counts in binary. Check adjacent ratios and the last value 1. Backward induction forces every count, including the initial one. This also covers the empty input. Bounded guesses and bounded universal tests stay in PH by the alternation characterization. A clocked machine extends a computation on a verified subtype before its use on the ambient domain.

## 5. Recovering a matching count

For a three-partite triple system with $k$ vertices in each part and $n$ triples, use one upper element per triple and $t$ lower copies per vertex. A copy is below precisely the triples containing that vertex. For a subset $S$ keep all copies, including isolated ones. Let $c(S)$ count covered vertices and $W(S,t)$ be the extension count divided by $(|S|+3kt)!$. Then $W(\varnothing,t)=1$ and

$$
(|S|+c(S)t)W(S,t)=\sum_{e\in S}W(S\setminus\{e\},t).
$$

Indeed count extensions by last element. Each isolated copy can appear last and contributes the same normalized count after deletion, by the shuffle formula. Moving these terms to the left leaves precisely the displayed factor.

Multiply by $D_n(X)=\prod_{j=1}^n\prod_{c=0}^{3k}(j+cX)$ at $X=t$. The recurrence builds a polynomial numerator of degree at most $(3k+1)n$. At each deletion stage with $j$ remaining triples, its factor is the product over $c$ with the single factor for $c(S)$ omitted. Evaluate the **cleared polynomial** at $-1/3$. For $j\le k$ the product vanishes unless the omitted index is $3j$, precisely disjointness. Disjointness persists under deletion. At larger sizes any branch still containing a perfect matching covers all $3k$ vertices. For each fixed matching there are $j-k$ ways to remove a triple outside it, then $j$ ways to delete a triple once only disjoint triples remain. The surviving factors and multiplicities are exactly the nonzero scale in CountingExtract. Dividing by that scale gives the perfect matching count. For $k>n$ the count is zero. For $k=n=0$ the empty matching contributes one.

Interpolate from integer samples $t=0,\ldots,(3k+1)n$. Each poset has $n+3kt$ elements. The query construction ranks triples from the adjacency encoding and lists the lower copies first. The verification guesses the binary counts, checks every entry by the previous step and evaluates the rational interpolation formula. CountingRuntime implements the products, factorials, Lagrange basis and division with polynomial-time binary arithmetic. If there are at most $A$ factors and each has absolute value at most $2^B$, every partial product has absolute value at most $2^{AB}$, including the initial product $1$. Lean bounds the encoded accumulator length by $2(AB+2)+2$. The PH computation can consequently compare two matching counts.

## 6. One level for all of PH

In PaperLib, PP membership amounts to a nonnegative difference of two exact counting functions. Apply the parsimonious reduction to three-dimensional matching to each function. The comparison just proved lies at a fixed PH level $k$, so the same level handles every PP language by many-one pullback. Toda's theorem puts each PH language in polynomial time with a PP oracle. Allowing nondeterminism at that outer machine gives level $k+1$. The converse inclusion follows from the definition of PH. This is the uniform collapse asserted in Solution.
