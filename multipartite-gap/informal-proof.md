# Proof of the transition and the four-color row

## Components and the upper bound

Use the notation and the two uniform statements in the [README](README.md). The graph has finitely many vertices, and every part occurs. In each color, name the component containing a vertex by a representative, even if the component is a singleton. Include the color in the label. Each vertex now gives a word of size r. Hitting the words by labels is equivalent to covering the vertices by components. In particular several labels in one coordinate are allowed.

Two words from different parts meet in the color of their edge. Their union hits every word, giving the 2r−1 bound from [DeBiasio et al., p. 9](https://doi.org/10.37236/9914). Minima exist since all vertices can be used as centers. Both classes of graphs are nonempty for k,r ≥ 2. Give each part a copy of the residues modulo r and color by the sum. Bounded nonempty sets of natural costs have maxima.

Write τ for the cost and s = 2r−τ. Opposite words meet in at most s letters. If τ > r, every word has a disjoint mate in its own part, since otherwise that word hits everything. Pick a disjoint pair in each part and give their letters signs +1 and −1 respectively, with zero elsewhere. For each part form a real vector on subsets of the full alphabet of size at most 4s. Its entry is the product of the signs on the subset.

Two distinct parts have at most 4s letters in common between their supports, by the four cross comparisons. The inner product therefore sums over every subset of that intersection and factors into the product of one plus the corresponding sign products. A positive word meets the other negative word, making one factor zero. Each vector has empty entry 1 and squared norm at most (1+z)^(2r) / z^(4s) for 0 < z ≤ 1, by weighting subsets by z to the power of their size. Compare the empty entry of the sum with its norm to get

    k ≤ (1+z)^(2r) / z^(4s).

Given c > 0, take z = min(c/8, 1/2) and ε = min(1/2, c/(8 log(1/z))). If τ > (2−ε)r then τ > r and log k ≤ 2rz + 4s log(1/z) < cr. This proves the uniform upper statement, including the equality boundary.

## Choosing the lower construction

We give the integer parameters used in Lean. Let d ≥ 100 be an integer with 30/d ≤ ε/2. Set e = 1/d, C = 10d, v = 64C/e. Choose an integer D ≥ 4 exp(v), then primes Q and T in that order satisfying

    eQ ≥ 1,   Q−1 ≥ exp(v),   e³Q ≥ 32CD,   L = 4Q²,
    T ≥ max(2Q,10d),   10+L ≤ e²T/8,   e⁶T ≥ 256.

Only unboundedness of the primes is used. For a positive integer j tending to infinity set

    m = 4dTDj,    P = (2−e)m,    M = mQ,    K = 2^j,
    N = d^(3m),   a = 4(d+8)Qj,  B = aD,    t = floor((1−3e)T),
    s = 3em/4,    u = em/2,      g = (2−4e)M,    n = (2−10e)MT.

These counts are integers. We construct K ordinary parts and one special part. First we work with sets of points, then sets of colored labels, then graphs.

For clarity, the probability estimates below use the following finite product bound. For independent indicators with total mean μ, the exponential moment at λ ≥ 0 is at most exp(μ(exp(λ)−1)), by multiplying the individual moments. Multiply by exp(−λx) to bound the probability of reaching x. For μ ≤ (1−e)x this gives exp(−e²x/2) or better. All choices below are finite. The numerical inequalities are separated in the modules Parameters, Rates, Slack, Integers and Blocks.

### Outer words

Take P positions, each a separate affine plane over the field of order Q. Assign each ordinary part a string of nonzero slopes with pairwise agreement below em/4. Against a fixed earlier string the mean agreement of a uniform string is P/(Q−1). At λ = v the tail bound times K is less than one, so choose strings successively.

In **each** part on **each** m-position support take N independently indexed words. A word uses a uniform intercept independently at each selected position with its prescribed slope. Retain repetitions. On a fixed m-position support use the Q constant-height horizontal words as tests. The tests are disjoint. Two ordinary words in distinct parts share at least s points because their supports overlap in at least em positions. Each ordinary word and each test share at least em points.

We can simultaneously arrange the following two properties.

1. Any set H of at most g points hitting every ordinary word leaves more than eM points of each ordinary word outside H.
2. Any subset of a test of size at most 2m has at least u contacts with fewer than L ordinary indices.

For the first property, require an avoiding sample for each part, support and H having at least eQ lines clear of H at each supported position in the prescribed direction. Each trial succeeds with probability at least e^P. The failure probability exp(−N e^P) beats the exponential count of triples. If a word W has at most eM points outside H, then H outside W has size at most (1−3e)M. A position with fewer than eQ clear lines costs at least (1−e)Q−1 ≥ (1−2e)Q points outside W, since W spoils at most one parallel line. Fewer than (1−e)m positions are bad. Some m-position support therefore has an avoiding sample, a contradiction.

For the second property, the independent intersections with a horizontal test have mean count in the chosen subset at most 2m/Q. The moment bound at v gives probability at most exp(−2Cm) per index. For L different indices multiply these bounds, even when realized words can coincide. With A = K 2^P N bounding the number of ordinary indices, the total bound is at most

    2^(PQ²) (A exp(−2Cm))^L.

It tends to zero since log A ≤ Cm, P ≤ 2m and L = 4Q².

### Buckets and variants

Mark s shared points for each opposite ordinary pair and each ordinary-test pair. Hash all outer points independently into B uniform buckets. A word is overloaded in a bucket when its load exceeds t. We require at most a overloads per word or test, loss of fewer than eM points per ordinary word on any deletion of at most 4a buckets, and loss of fewer than s−u points from each marked set on every such deletion.

For a specified a buckets the mean load is aM/B ≤ (1−e)ta. The overload bound is exp(−e²ta/2). For deletion, a point is lost with probability at most 4/D. Use λ = v with thresholds eM and s−u on M and s trials respectively. Both bounds are at most exp(−6Cm). The union bounds multiply by at most 2^B bucket choices and at most (A+Q) words or (A+Q)² pairs. They tend to zero since B ≤ m and e³Q ≥ 32CD.

Use every ordinary variant deleting at most 2a buckets with remaining loads at most t. Opposite variants intersect by the marked sets. Use as special words the sets with loads at most t+L meeting every required ordinary trim. A horizontal test with overloads removed works. The marked-set argument even covers trims deleting up to 2a arbitrary buckets without imposing the load restriction.

### Inner labels

At each outer point p use a fresh affine plane of order T. An ordinary variant chooses one common finite slope, and a special word uses the vertical direction. In each bucket assign its points distinct parallel lines in the chosen direction. Take all labels (p,z) with z on the assigned line, colored by (bucket,z). An ordinary word also chooses one index to omit from three. At each p take the other two labels (p,slope,index), colored by (outer position,outer abscissa,index) in a separate palette. Include every allowed assignment and choice.

Colors within a word are distinct by parallelism and by the nonvertical outer lines. At a shared point distinct directions intersect, and equal ordinary directions have a shared extra index. Each part has a word omitting any prescribed color. For a finite color avoid one line in its bucket, possible since t+L < T. For extras omit the prescribed index. The number of colors is BT²+3PQ.

### Rounding and simultaneous assignments

Suppose fewer than n labels hit all inner words. Let w(p) count the selected finite labels at p, with total F. If I extras were selected, some ordinary slope has selected extras on a set U of at most I/T points. Fix that slope. Put U into H and independently include the other points with probability min(1,w(p)/τ), where now τ = (1−e)T. The expected size is at most (F+I)/τ < n/τ < g. Markov gives a positive lower bound independent of j for the chance of size at most g.

In a nonoverloaded bucket of any original word or test consider the survivors outside H. Require that every nonempty subset of size i of these survivors contain a point with w(p)+i+L ≤ T. This property is hereditary. It gives assignments avoiding **any** set of at most L forbidden lines and all selected labels. Remove that point, assign the others by induction, then at most w(p)+i−1+L lines are unavailable. Equivalently one can process points in decreasing weight.

Failure requires i survivors with w(p)+i+L > T. Hence i > h = eT/2 since survivors have w(p) < τ. For fixed i each qualifying point survives with probability at most (i+L)/τ. The mean is at most t(i+L)/τ ≤ (1−e)i by the choice of T. A union bound gives at most p₀ = (T+1) exp(−e²h/2) per bucket. For one word, bucket failures use disjoint random variables. The chance any word or test has more than a such failures is at most

    (A+Q) 2^B p₀^a.

This tends to zero by the bounds on Q and T. Thus choose a single H with both properties. The event controls all subsequent deletions and forbidden sets, including those chosen after seeing H.

If H misses an ordinary word, delete overloads and failing buckets and assign surviving lines in the fixed slope. This allowed variant avoids the selected labels. Consequently H hits all ordinary words and leaves more than eM points of each outside.

Choose a test meeting H in at most 2m points by averaging. Remove H, overloads and failures from it. Except for fewer than L indices, every ordinary trim still meets the remainder. Indeed at least u marked contacts survive the combined bucket deletions and fewer than u were in H on the test. For each exceptional index add one point outside H in each bucket where its word has such a point. These buckets number more than 4a by the loss bound, so every trim is met. At most L points per bucket are added. Assign the added points first in the reserved direction since each has more than eT available lines. Assign the retained test points avoiding these lines by the hereditary property. This produces a special word missed by the selected labels, the final contradiction.

### Spanning lift and passage to all parameters

Merge the K+1 parts surjectively into k parts and inject the palette into any larger palette. Cross-intersection and omission persist. For a word and color c, force the use of its c-label if that label occurs across parts. This is unambiguous. In the absence of a forced choice allow any label of the word. Retain choices that are also allowed at c on some opposite word. A forced choice works on the word sharing it. Otherwise use an opposite word omitting c and take a shared label.

Make clones for every simultaneous retained choice and every residue modulo r. Color an edge by a coordinate of agreement, giving priority to the sum of the residues if possible and otherwise taking a fixed choice from the agreeing coordinates. A shared original label forces agreement at its own coordinate. Each clone sees every color by choosing a partner allowing its label at that coordinate and the complementary residue. On a monochromatic path the chosen label at the edge color is constant. Thus any component cover yields a transversal of the original words with no increase in size.

Put R = (BT²+3PQ)/j, independent of j. Substitution gives n ≥ (2−30e)Rj. For sufficiently large r take j = floor(r/R). With c = log(2)/(2R), exp(cr) ≤ 2^j. The unused fewer than R colors cost at most 2R in the estimate, absorbed by εr/2. This proves the uniform lower statement.

If log k = o(r), the lower statement and 2r−1 squeeze both normalized maxima to 2. Conversely if either tends to 2, for every c > 0 the upper statement eventually excludes every k ≥ exp(cr). Nonnegativity gives the desired limit, with no assumption of monotonicity. Apply this to k = r and k = r+1. Reindex with r−1 colors. For all sufficiently large r both maxima in the spanning class exceed r−1 with r and r−1 parts respectively, contradicting the multipartite clauses of journal Conjectures 9 and 10.

The qualitative obstruction predates this argument. See OpenAI's [intersecting examples](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Counterexample-to-Rysers-Covering-Conjecture-September-23-2026/paper.pdf) and [balanced examples](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Balanced-Counterexamples-to-Rysers-Conjecture-at-Prime-Orders-September-27-2026/paper.pdf), Theorem 1.1 in each. In the balanced case take the edges of the intersecting (q+1)-partite hypergraph as graph vertices and split them by the first coordinate. All q+1 values occur since the cover number is q+1. Color across parts by any shared remaining coordinate. A component fixes a hypergraph vertex, so q components cannot suffice. Merging two parts gives the other diagonal. This observation concerns unrestricted multipartite graphs and supplies no premise to the Lean proofs.

## Four colors

### Two parts

[Chen, Fujita, Gyárfás, Lehel and Tóth](https://arxiv.org/pdf/1212.6861v1), Theorem 1 and the permutation example, give six. Use three vertices on one side and the 24 permutations of four colors on the other. Each permutation assigns its first three entries to the edges to the three vertices. Each color is a union of stars and isolates. The module FourTwo checks the equivalent list of words, giving a private symbol to each missing color on the permutation side. It branches on the four possible labels covering the first remaining vertex, deletes all words hit by that label and repeats. No five choices work.

Here is the local six-cover argument. Suppose six labels never suffice. Opposite words agree exactly once. For opposite x,y, remove from their union a label of y absent from x. The remaining six must miss a word. It is in the part of x, disjoint from x, and contains the removed label. In particular every label occurs across parts, and there are at least seven labels per coordinate. Thus when finding a mate disjoint from x one can prescribe a fresh letter in one coordinate by first finding it across parts.

Among words opposite y agreeing with it at c there are at most two letters in any coordinate d. Otherwise take three with distinct d letters and call the other two coordinates a,b. A mate of y avoiding their b letters must match at least two at a. Likewise some pair agrees at b. A mate avoiding their d letters matches each exactly once at a or b. For a pair agreeing at a either both match it there or both match at b. In the former case the repeated b pair intersects that pair and must also agree at a, by uniqueness of the match. Thus some pair agrees at both a and b. Force a mate of y using the d letter of just one of this pair. Matching the other at a or b would give a second match with the first.

Now collect the coordinate-zero letter of y and those of opposite words agreeing with y at 2 or 3. There are at most five such letters in total. Opposite words using either of two fresh zero letters must agree with y at 1. In the bipartite case take two such words and transfer the zero letter of the first across to y's side. Force a mate of the second with that zero letter. It must both agree and disagree with y at 1, a contradiction.

### Three and more parts

The three-part example in Four has these rows, grouped by part.

    0030 0320 0402 1113 1211 1441 2000 3112 4004 4121
    0011 1100
    1022 4410

Color by the first agreement. Lean checks all cross edges and proves by path induction that a component fixes that coordinate. The same first-uncovered-vertex recursion excludes four labels. Five components in color zero suffice, with zero-based centers 10, 11, 13, 6 and 7.

For k ≥ 4 the [Lean witness](Multipartite/FourMore.lean) `stars k 4` has four vertices (i,c), 0 ≤ c < 4, in every part i. Give each edge incident to (0,c) color c and every other cross edge color zero. A nontrivial component of color c meets part zero only at (0,c), if at all. Isolates also cover at most one vertex there. Thus the four vertices in part zero require four components. It suffices to prove the four-part upper bound since merging parts discards only edges and restoring them preserves every covering path.

### Exhaustive upper certificates

Suppose the proposed bound b fails, where b is five for three parts and four for four. The largest opposite overlap ℓ lies between 1 and 7−b. Choose a realizing pair x,y and disjoint mates u,v in their respective parts. The first four anchors are x,u,y,v. Encode letters by first occurrence separately per coordinate. Sort the coordinates by the pair of entries in y,v. The checked root lists have 4, 12 and 3 entries for ℓ = 1,2,3 respectively. Take a disjoint pair in the third part, ordered by the numerical codes of their projections before insertion. Appending the first can only increase the other's code. For four parts, if necessary append one vertex of the last part. The proof in Coverage shows every actual extension reaches a checked case.

Project unseen letters to one star per coordinate and retain the part tag. A star never matches an anchor. Keep all projected words with between 1 and ℓ matches against every opposite anchor. After a projected word is asserted present, opposite projections need a possible agreement, allowing two stars, and at most ℓ certain agreements, counting only equal old letters. This relaxation retains every real vertex even with repeated rows.

Each test proposes at most b old labels. A bad graph supplies some escaping vertex. Check every escaping projection against the listed children and restrict the pool by that possible vertex. A leaf leaves no escape. Induction rules out a bad graph. Lean checks the masks using base-nine indices for all four digits, the decoding, branch coverage and the implications for actual vertices. The generator searches for trees, and the proofs in Mask, Refute, Branch, Finish, Roots and Coverage verify them against the graph definitions.

For three parts a remaining option is that every used letter in every coordinate occurs exactly ℓ+1 times among the six anchors. Undo sorting and renaming. Fix all but u. Every replacement mate of x would again have to give these multiplicities, since the same maximum pair remains. The missing letter in each coordinate is unique, so all such mates have the same word. The four labels of x and one label of this word cover everything. This excludes the exceptional option and completes both upper proofs.
