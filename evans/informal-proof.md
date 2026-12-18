# Two positive optima suffice

[Evans and Saeedi](https://arxiv.org/pdf/1906.00191v1), §§4.1 and 5.2,
Definition 6 and Conjecture 4, use one crossing per selected line.
Each consecutive disjoint pair has both colors. The number of selected
lines below the path cannot decrease from one even cell to the next.
A selection of m pairs has size 2m. We compare levels 2 and n.

## The arrangement

For a = 2ʲ take (a,a²) and its dual y = ax − a². Use exponents
1 through n for red and n+1 through 2n for blue. The signed height above
the chord through u and v is (a−u)(a−v). This excludes collinear triples.
It is positive throughout the other color, hence on its convex hull by
affinity. Both colors avoid each other. K = 3·2ⁿ/2 strictly separates them
(`geometry`).

## One curve for both lower bounds

Traverse ((1+K)t, Kt²) from t = K down to 1. Extend the initial point
rightward and the final point leftward by rays of slope K. Clamping t
to [1,K] in the quadratic and adding the linear correction gives
`curve`. The first coordinate is (1+K)t on the entire real line,
so the continuous curve is injective and escapes every bounded box
at both ends (`proper`).

On the arc the signed height above the dual line factors as
(a−t)(a−Kt). For a red a = 2ʲ only t = 2ʲ belongs to the arc.
For a blue a = 2ⁿ·2ʲ only t = (2/3)2ʲ belongs. Here 1 ≤ j ≤ n in
each color. The surviving roots lie strictly inside the arc. Each is
simple since the other factor is nonzero and both factors have
nonzero derivative. Along the rays the residual slope is K−a.
In the outward directions this preserves both endpoint signs
(`redCross`, `blueCross`).

For descending j each red event precedes its blue partner, which
precedes the next red. Exactly the reds start below. Every pair
exchanges one red for one blue. For any 1 ≤ m ≤ n keep j ≤ m in
both colors on this very same curve. After k pairs sample at
(7/6)2^(m−k). The samples bracket the pairs strictly, and exactly
one line per pair lies below at every sample (`median`). Taking m = n
attains all 2n lines. Taking m = 2 gives size four at level two.

## Any competing path

At any point (x,y), a line is missing from the below set if
a²−xa+y ≤ 0. This is an interval in slope order by strict convexity
(`interval`). The before and after signs are complementary since each
line crosses exactly once. Hence the initial below set and its complement
are both intervals on the selected slopes. The initial set is a prefix
or suffix.

Suppose m ≥ 4 and the initial level is two. The two initially below
are at one extreme and have the same color (`monochrome`). Call it
the first color. Stop just before the final pair, which contains the
last insertion of the other color. Exactly m−1 crossings of each color
have occurred. At least one of the two initially below has been removed.
At least one initially missing line of the first color has been inserted
since m−1 > 2. Its slope lies strictly between the removed line and
the still missing last line of the other color. This contradicts the
interval property (`prefixBound`, `upper`). This argument uses neither
horizontal monotonicity nor the within-pair order. It also works
without requiring the even-cell levels to be nondecreasing.

Thus size at level two is at most six. If six is unattainable, four
is maximal by evenness. With n > 3C, the two positive optima satisfy
2n > 6C ≥ C L(2). Their ratio lower-bounds the ratio over all positive
optima. For n = 4 this gives eight versus at most six. The same proof
works for either path convention (`gap`, `fixed`, `reoptimized`).
