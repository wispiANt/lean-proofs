# Counting diamonds by row products

## 1. Five vertices

Choose a possible apex of a four-set. Its three arcs must agree in direction relative to it, and the remaining arcs must make a directed cycle. Testing all four choices gives the Boolean predicate in `Tournament.isDiamond_iff` (Diamonds/Quad.lean). On five labelled vertices the ten forward arcs are independent bits. Reverse arcs are their complements. For each of the 1024 assignments, `five_check` adds the five test values obtained by omitting one vertex at a time. The sum is always zero or two. Every four-subset omits exactly one vertex, so this counts the edges of the diamond hypergraph without multiplicity.

## 2. A count and an example

Let D count the diamond vertex sets in a tournament on n vertices. Write c(n) = (n+3)(n−1)(n−2)(n−3)/96 for the proposed upper bound. Write S for the skew sign matrix, with 1 for an arc, −1 for its reverse and zero on the diagonal. Let Q be the sum of squared inner products over all ordered row pairs. Thus Q = tr(S⁴). Put P(x,y,z,w) = S(x,z)S(y,z)S(x,w)S(y,w).

On distinct vertices, four times the diamond indicator equals one minus the sum of P over the three pairings. The six arc decisions prove this directly (`four_ind`). Summing P without restrictions gives Q. Cross-pair coincidences give zero. Each of x=y and z=w contributes n(n−1)², with overlap n(n−1). Hence the injective sum is Q−2n(n−1)²+n(n−1). The three pairings give equal sums by permutation. Each diamond has 24 labellings, so `diamondCount_eq` gives

    96 D = n²(n−1)(n−2) − 3(Q − n(n−1)²).

For the out-neighbour lists in `out17`, Lean checks the arc laws and computes Q = 5008 over the integers (`q17`). This gives D = 702 while c(17) = 20·16·15·14/96 = 700. Section 1 transfers this strict inequality to four-uniform hypergraphs.

## 3. Exchange three vertices for four

A skew conference matrix C of order m satisfies Cᵀ = −C and has zero diagonal, signs elsewhere and CCᵀ = (m−1)I. Replace its block rows by (C,C+I) and (C−I,−C). Block multiplication gives another skew conference matrix of twice the order. Double twice to reach N = 4m. Choose p,q with C(p,q)=1, possible by skew symmetry for m ≥ 2. Label copies by their two successive left/right choices. Remove LL(q), RR(p), RR(q). Their upper triangular signs are −1,1,1. The surviving vertex v = LL(p) beats all three.

Let A be the remaining block and x,y,z the restricted removed columns. Set f = xyz pointwise and g = Af. Append columns

    (f−x+y+z)/2, (f+x−y+z)/2, (f+x+y−z)/2, (x+y+z−f)/2.

All entries are signs by the eight possibilities for x,y,z. Complete by skew symmetry with new upper triangle −1,−1,1,−1,−1,1 in row order (`Kmat`). Call the matrix S₀. The conference identity gives A² = −(N−1)I + xxᵀ+yyᵀ+zzᵀ. Consequently the old block of S₀² is −(N−1)I−ffᵀ. Its new block has diagonal −N and signs elsewhere. Expanding the mixed block as A times the appended columns plus those columns times Kmat reduces its squared norm to inner products of x,y,z,f,g. The removed rows give the products among x,y,z. Products with f reduce to pair products since signs square to one. Move A across an inner product using skew symmetry and use −A² for the norm of g. Summing the squared entries of S₀² gives N³+4N²−3N (`trace_S0`).

Reverse the arc from v to the first new vertex. Expanding the fourth power under the trace and cyclically permuting factors reduces the change to entries of S₀² and S₀³ at the endpoints (`reversal`). Substitution of the mixed block and `cube_S0` gives a change of 8N+24g(v). Write B for the twice-doubled matrix and d₁,d₂,d₃ for the removed indices in order. Expanding its four blocks gives ∑ᵢ B(v,i) B(i,d₁) B(i,d₂) B(i,d₃) = 8−4m (`fourfold`). Removed indices contribute zero, so g(v)=8−N. Thus Q = N³+4N²+5N+24(8−N). Relabel the n = N+1 vertices and substitute into section 2 to obtain D = c(n)+(n−13)/2. This difference is −2 for m=2 and positive for m ≥ 4.

## 4. Unbounded orders

Start with the skew matrix of order two with upper entry 1. Repeated doubling gives order m = 2^(k−2) for every k ≥ 4. Section 3 gives n = 2^k+1 and excess 2^(k−1)−6 ≥ 2. For any threshold B choose k=B+4. Then n exceeds B and is 1 modulo 4. Applying section 1 to each witness proves the second unboundedness assertion.
