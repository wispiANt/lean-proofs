# Counting missing points

Use the classical families in Frankl and Wang, [arXiv:2603.07991v2](https://arxiv.org/abs/2603.07991v2), Definitions 1.1 and 6.1. Fix $d=t+rs\le n$. A member of $B_s$ is a $k$-set missing at most $s$ points of $[d]$. The union of the missing parts of any $r$ members has size at most $rs$. At least $d-rs=t$ points belong to every member chosen, even with repetition. Thus identical copies also satisfy the cross condition.

A complement has $n-k$ points. If it has $i$ points in the block, its remaining $n-k-i$ points are outside. Every pair of such parts determines one member by complementing their union. Hence for $s\le n-k$,

$$
|B_s|=\sum_{i=0}^s \binom di\binom{n-d}{n-k-i}.
$$

Write $S=\binom{n-t}{k-t}$ for the size of a star. Assume $r\ge2$ and $1\le t\le k\le n$. The Frankl–Wang assertion also assumes $t+r\le n$, $(r-1)(n-k)>k-t$ and $|B_1|\le S$. It would bound every $r$-wise $t$-intersecting uniform family by $S$. Tokushige’s product assertion instead assumes $0<p=k/n\le(r-1)/r$ and $t\le(p^{1-r}-p)/(1-p)-r$. It would bound the product for $r$ cross-$t$-intersecting uniform families by $S^r$.

## A margin of one set

For $(n,k,r,t)=(13,10,4,2)$ the strict hypothesis is $3\cdot3>8$. The formula gives

$$
|B_1|=35+6\cdot21=161,\qquad
S=\binom{11}8=165,\qquad
|B_2|=1+10\cdot3+45\cdot3=166.
$$

This proves small_witness. Applying Conjecture 6.4 on p. 25 to $B_2$ would give $166\le165$ by (6.2), proving frankl_wang_6_4 by contradiction.

## Six equal families

Take $(1026,853,6,4)$. Put $x=n-k=173$, $y=k-t=849$, $h=rs$ and write $(a)_b$ for a falling factorial. For $s=1,2$ and $0\le i\le s$, multiplying out the factorials gives

$$
\binom{x+y-h}{x-i}(x+y)_h=\binom{x+y}y (x)_i(y)_{h-i}.
$$

Both sides reduce to $(x+y)!/((x-i)!(y-h+i)!)$. Thus $|B_s|/S$ equals the sum of $\binom{4+h}i(x)_i(y)_{h-i}$ over these indices divided by the positive $(1022)_h$. For reference, reducing the fractions by hand gives

$$
\frac{|B_1|}S=\frac{74211425901756}{74262220940203}<1,
\quad
\frac{|B_2|}S=\frac{74052973095061002241716}{74052348551866113241903}>1.
$$

Lean checks the inequalities by cross multiplication. The first conjecture's strict condition also holds since $865>849$. For $p=853/1026$ we have $0<p<5/6$ and

$$
\frac{p^{-5}-p}{1-p}-6=\frac{1806590205470581}{451590872919493}>4.
$$

Six copies of $B_2$ therefore meet all assumptions of [Tokushige, Conjecture 3](https://doi.org/10.1007/s10801-012-0419-4), p. 655. Their product $|B_2|^6$ strictly exceeds $S^6$. This is common_witness and contradicts the universal bound, giving tokushige_3.
