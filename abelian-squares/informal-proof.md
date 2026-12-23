# Why nesting gives the sum–difference exponent

## 1. Counting classes

A Parikh vector lists the number of occurrences of each letter. Equal vectors imply equal lengths. A square with half vector P has full vector 2P, so its class is determined exactly by P. There are finitely many factors and, on a nonempty finite alphabet, finitely many words of each length and at least one. Thus the supremum SQ is attained. Appending letters preserves every witness, and injecting the alphabet preserves distinct vectors. These are the monotonicity arguments in `Defs`.

For the small checks, `mem_squareList` enumerates the starting index and positive half length. Requiring a full second half excludes truncated slices. Deduplication counts vectors once. `mem_words` covers every word by prepending every possible letter recursively, and `SQ_eq` combines an upper check with an attaining word. For instance 0100101001001 gives five classes (Example 1.2 of Kociumaka et al.).

## 2. Multiplying the number of classes

Read the zero or one steps of an integer walk T as a binary word. Three equally spaced times with spacing p > 0 and successive height increments v give adjacent halves with v ones and p−v zeros. Distinct (p,v) therefore give different classes (see `AbelianSquares.card_le_SQ`).

Take positive integers F, H, K, L with K < L. A gadget uses an integer height function f on positions 0 through L−1, which we may extend constantly thereafter. Each step has absolute value at most F. It realizes a set S of spacing and increment pairs (p,v) by such triples. For fixed spacing the increments differ by less than K, with 1 ≤ K < L. Suppose an inner walk of length n realizes pairs (q,w) with analogous spread H. Put M = n + 2FH and c = T(n)−T(0)+FH. Place copies of T at times iM, shifted vertically by ic + H(f(i)−f(0)). Each gap needs between 0 and 2FH rises. Fill it with those rises followed by level steps.

Combining the outer and inner triples realizes
`(Mp+q, Hv+pc+w)`. Division by M recovers p and q. With these fixed, the spread of w is less than H, so equality forces equal v and then equal w. The new spread is less than HK by integrality. Thus `Level.nest` multiplies counts. Starting with the single pair (0,0) on a zero-length walk, each further level has positive spacing. Length changes to Ln + (L−1)2FH and H starts at 1 and multiplies by K. Induction gives n + 2FL K^j ≤ 2FL L^j after j levels since K ≤ L−1. Padding yields at least |S|^j classes at length 2FL L^j for j ≥ 1.

## 3. A concrete family and the refutation

Set B = 3^m. Give a ternary digit 0, 1 or 2 height 0, 0 or 1 respectively, and extend digitwise in base three to h(a). Take all ordered pairs a,b below B differing in every digit. Place heights 2h(a), h(a)+h(b), 2h(b) at 2a, a+b+2B, 2b+4B. The three ranges are disjoint. Each digit sum is 1, 2 or 3, so subtracting 1 recovers a ternary digit modulo three and determines the corresponding height sum. Recursion recovers the rest (`mid`). The six ordered digit differences in position and height are distinct modulo three. Reducing both differences and stripping digits proves injectivity for all m. This implements the idea of Katz and Tao’s example with a deterministic second coordinate.

The resulting gadget has L = 6B and F = K = 2B. Its heights lie between 0 and 2B and increments h(b)−h(a) have spread less than 2B. Hence `explicit_bound` gives at least 6^(mj) classes at length 4B(6B)^(j+1), including m = 0. For 0 ≤ s < log 6 / log 3 choose m large enough that 6^m > (6B)^s. Between successive lengths the ratio of the lower count to the next length raised to s grows geometrically. Monotonicity now gives the bound n^s eventually, also for larger alphabets. Negative s follow from s = 0. For the finitely many smaller n ≥ 2 the word of zeros supplies one class, giving a uniform positive prefactor. Lengths zero and one have no square.

Since 6^5 > 3^8, take s = 8/5. Dividing by n^(3/2) leaves a lower bound growing as n^(1/10). This contradicts every eventual upper constant. Apply it to the maximum for Hypothesis 7.1 and to an attaining word for Conjecture 28, using n√n = n^(3/2).

## 4. From words to projections

Write N for the maximum of the three projection sizes and C for the infimum in the README. Counting pairs gives exponent 2 and the two pairs (0,0),(1,0) have distinct differences and N = 2, forcing α ≥ 1. Admissibility is upward closed, treating the empty set separately. Every α > C is therefore admissible.

For each half vector choose one occurrence. Pair the prefix vectors at its end and start. Their difference is twice the half vector and their sum is twice the middle prefix. Each endpoint ranges over at most n−1 positions, as does the middle. This adapts Theorem 3.3 of Kociumaka et al. In `exists_hom`, evaluate integer vectors as polynomials at an integer avoiding the finitely many roots of nonzero vectors in the required difference set. This preserves the distinctions and cannot enlarge any projection. Thus `Upper` gives SQ ≤ (n−1)^α for every admissible α, using zero for truncated subtraction when n = 0. The same separation works for finite data in a torsion-free abelian group because the subgroup generated by the coordinates is free of finite rank. This proves transfer to such groups, including real vector spaces.

## 5. From projections back to words

If 0 ≤ s < C, failure of the projection inequality gives a finite example with D > N^s pairs and distinct differences. Transfer it to integers as above, preserving D and possibly decreasing N. Necessarily N ≥ 2. Take m-fold products. Choose a prime p between 16N^m and 32N^m by Bertrand’s postulate, taking m large enough that p exceeds four times the original absolute coordinate bound.

Use two independently varying linear forms modulo p for horizontal and vertical coordinates X,Y. For distinct projected vectors u,v, choose a coordinate i where u−v is nonzero modulo p. For any colliding coefficient vector c and any residue t, form c + t eᵢ. Evaluating this vector on u−v recovers t and hence c. This injection bounds the fraction of colliding vectors by 1/p. For each product pair discard collisions of its first, second or sum vector in X, or of its difference vector in both forms. The union bound costs at most 3N^m/p + N^(2m)/p² since D ≤ N². Averaging leaves at least half the pairs for some forms. Retain the larger class according to whether Y₁+Y₂ carries modulo p. This leaves at least D^m/4 pairs.

Use the three positions from section 3 with B = p and endpoints X₁,X₂, using Y₁,Y₂ for heights. Horizontal uniqueness on the retained projections and the fixed carry make middle heights well defined. Joint separation of differences gives distinct spacing and increment pairs. This is `exists_gadget`. Choose m so D^m/4 exceeds (192N^m)^s. With L = 6p ≤ 192N^m and F = K = 2p, nesting and the same geometric argument give SQ ≥ n^s eventually. Again, negative s follow from s = 0.

## 6. Taking the limit

For σ ≥ 2 squeeze log SQ / log n between arbitrary exponents below and above C for large n. Positivity follows from the constant word for n ≥ 2. Section 3 forces C ≥ log 6 / log 3. If a projection bound with constant A held at α < C, choose s strictly between max(0,α) and C. Applying it to the prefix example of an attaining word would give n^s ≤ |A|n^max(0,α) eventually, a contradiction. Thus allowing a constant in Katz and Tao’s definition leaves the same infimum. The argument needs no claim of attainment at C.
