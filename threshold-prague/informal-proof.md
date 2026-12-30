# Deletion and equality for two cliques

## The six words

Give the edge endpoints 0000 and 1111. Give the four other vertices 0123, 1230,
2301 and 3012. Two words in the same part differ everywhere. A cross pair agrees
once. Lean checks this witness directly. The lower bound below proves sharpness.

## Delete one vertex

Take parts A and B of sizes m−1 and m+1 with m ≥ 3. Suppose threshold t ≤ m works.
Give A weight −1 and B weight 1, changing the weight of any one vertex of B to zero.
The remaining weights sum to one. For a single coordinate, let δ(z) be the sum
of weights carrying symbol z. Sum over ordered pairs, weighting a mismatch by the
product of the two vertex weights. Subtracting matches from all pairs gives

    1 − Σ δ(z)² = Σ δ(z)(1 − δ(z)) ≤ 0.

Only the finite image is needed. Every integer summand is nonpositive.
Equality requires exactly one symbol of weight one and all others of weight zero.

Let W sum distances on unordered surviving pairs inside the parts and C on cross pairs.
The score summed over coordinates is 2(W−C). Lean doubles this score again to use
integer arithmetic. For distinct surviving vertices of weights u,v, the contribution
to the doubled score is at least uv(2t−1)+1. This is 2t within a part and −2(t−1)
across. The diagonal contributes zero. Counting (m−1)² within pairs and m(m−1)
cross pairs gives

    0 ≥ 4(W−C) ≥ 4(m−1)(m−t) ≥ 0.

So t=m, and equality holds separately at every coordinate and every surviving pair.
Every pair survives some deletion. In particular all within distances are m and all
cross distances are m−1. The six-vertex proof computes the retained weight totals
directly and uses the triangle left after deleting the fourth vertex of B.

## Restore the vertex

In any coordinate, the full signed counts consist of the surviving unit plus a unit
at the restored symbol. Any B symbol can be restored, so each has positive mass.
An A-only symbol would have negative mass. Thus there are at most two symbols.
A triangle in B contributes either zero or two mismatches per coordinate, whereas
its perimeter is 3m. This excludes odd m, including m=3. Writing m=2k+1 gives
exactly the orders 4k+2 with k ≥ 1.

## From words to a matrix and back

Fix a vertex in B. Sum its distances to every vertex weighted by the original signs.
This gives m²−(m−1)²=2m−1. Each coordinate contributes the total mass two minus
the mass at the fixed vertex's symbol. Constant coordinates contribute zero.
Every other coordinate has masses one and one, so exactly 2m−1 coordinates remain.

Give the fixed vertex's symbol sign +1 at each retained coordinate and the other
symbol sign −1. Two rows at distance D have inner product 2m−1−2D. This is −1
within parts and +1 across. Negate the A rows and adjoin a column of ones.
All distinct rows are now orthogonal and the array is square.

Conversely, multiply each row of a square orthogonal sign array by its entry in a
chosen column. The column becomes positive and deleting it leaves distinct row
products summing to −1. Negating the A rows changes the cross sums to +1.
The same distance identity gives m within and m−1 across, realizing threshold m.
