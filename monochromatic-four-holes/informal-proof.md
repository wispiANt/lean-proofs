# A certificate for 86 points

The witness is the table of points p0 through p85 in [the certificate](FourHoles/Certificate.lean). Each entry stores an index, two natural coordinates and a mask row. Forget the row and index and embed the coordinates in the real plane. Give the first 43 points one color and the rest the other.

## Distinct sites in general position

The kernel verifies that the list of first coordinates has no repetitions (`uniqueX`). Equality of real points implies equality of their first coordinates, so passing to finite sets preserves the lengths and separates the colors (`distinct`, `counts`).

For points a,b,c put
\[
 D(a,b,c)=(b_x-a_x)(c_y-a_y)-(b_y-a_y)(c_x-a_x).
\]
Expanding, the positive terms sum to aₓbᵧ + bₓcᵧ + cₓaᵧ and the negative terms to aᵧbₓ + bᵧcₓ + cᵧaₓ. Comparing these natural sums avoids truncated subtraction. The lemma `sign` identifies the comparison with the sign of D after casting to the reals. The triangular scan `GP.valid` covers every ordered three-element sublist of the 86 sites. Each determinant is nonzero.

## Covering the quartets

Call a triple blocked if a listed point q makes D(a,b,q), D(b,c,q) and D(c,a,q) all have the same strict sign as D(a,b,c). The sign tests use points of either color. The generator finds such a point when possible and otherwise marks the last index in a mask for the first pair. The proof only needs the following checks.

For each same-color triple a,b,c in list order, inspect bit c of the mask M(a,b). If clear, decode the stored seven-bit witness and check its signs. The lookup always returns a listed point, even for a malformed index. If set, check that the bitwise intersection of M(a,b), M(a,c) and M(b,c) is zero. The proof does not assume that marks describe empty triangles correctly.

Consider any four sites a,b,c,d of one color in list order. If no triple is blocked, the tests on abd, acd and bcd force bit d in all three masks. The test on abc forces their intersection to vanish. This contradiction is `blocked4`. Thus the two lists of triple tests cover all 2 times binomial(43,4) = 246,820 quartets. The scan lemmas derive each test by sublist induction, and the individual rows are checked by kernel reduction.

## From signs to a hole obstruction

Write Δ = D(a,b,c). For a blocker q take weights
\[
 x=D(b,c,q)/Δ,\quad y=D(c,a,q)/Δ,\quad z=D(a,b,q)/Δ.
\]
All three are positive in either orientation. Expansion gives x+y+z=1 and xa+yb+zc=q coordinatewise. First combine a and b with weights x/(x+y) and y/(x+y), then combine that point with c using weights x+y and z. Thus q belongs to every convex hull containing a,b,c. A repeated vertex would give a zero edge determinant. This proves `triangle` and `strict_inside`.

Filter the original ordered list by membership in any selected finite subset. Distinctness makes its length exactly the subset cardinality (`selectSites`). This transfers the triple test to every three-element subset and the blocker argument to any monochromatic four-element subset Q. If Q were an empty convex quadrilateral, its hull would contain no site outside Q. Hence the blocker would be in Q. It differs from the three triangle vertices, so it would be the fourth vertex in their hull, contradicting convex position (`noQuartet`).

This proves `avoiding86`. Any proposed forcing threshold at most 86 would apply to the union of the two disjoint classes, contradicting the witness. Hence `threshold_lower_bound` follows without requiring a least threshold or assuming that one exists.

## Attainment with two levels of splits

For the same points, `Witness` gives four lists, two in each half. Their concatenations partition the drawing, with lengths 21 and 22 in each half. At each split we check every ordered pair of distinct sites of one child against every site of the other. All signs for the fixed pair must be strictly positive or all strictly negative. The strict half-plane is convex, so the same inequality holds on the entire opposite hull. We check the reverse direction as well. The cardinalities and disjointness follow from the list identities and distinct first coordinates. This proves `balanced86`.

## Reducing the upper bound to two groups

Suppose an avoiding drawing has at least 87 sites. At the first split the larger group has at least 44 and the smaller has at least 43. At the next split of the larger group both children have at least 22. Only this second split will be used. The colors need not be balanced.

Write \(T(a,b,c)\) for positive signed area, and call the two parts of a mutually avoiding split siblings. All sites of one sibling are on one strict side of any secant of the other. Otherwise a point of the segment between two sites would lie on the line. When each sibling has at least two sites, no site of one lies in the hull of the other. Indeed a secant through it and another site of its group would meet the opposite hull. Each sibling therefore inherits avoidance. A hole in a subset whose hull contains no further sites remains a hole in the full drawing.

## Looking from a sibling

For a group viewed from z in its sibling, choose another sibling site v so the group lies on the positive side of zv, interchanging the two observers if necessary. In coordinates relative to z, let w be the determinant with the vector v−z and u the dot product with it. Use the chart \((u/w,-1/w)\). It is injective on w positive. It multiplies signed areas by the positive factor \(\|v-z\|^2/(w_a w_b w_c)\). More generally, a map with affine numerators and a common positive affine denominator sends a convex hull onto the hull of the images. A convex combination on a segment acquires weights proportional to the old weights times the two denominators. Conversely divide the desired weights by those denominators and normalize. These two directions give the hull identity. For our observer chart, injectivity then lets us pull back any hole in the image to a hole in the original group. The positive determinant factor on the domain, including the opposite hull, keeps each inner secant disjoint from that hull.

Order the projected sites by increasing first coordinate. In the original picture a precedes b exactly when \(D(a,b,z)<0\). No ties occur. This comparison is independent of which opposite site is used. An ordered pair is clear if there is no intervening site p with \(T(a,p,b)\). Equivalently in the chart no intervening site lies below the chord. For a clear pair the triangle abz is empty. A further site of its group in that triangle would have both intervening comparisons and the forbidden turn by the triangle edge inequalities. A site of the observer's group inside would put a and b on opposite sides of its line to z.

Two clear pairs of the same color, one per sibling, give an empty convex quadrilateral. If the pairs are ab and zv in their respective orders, the positive cyclic order is a,v,z,b. The triangles avz and azb are empty. Also a monochromatic triple a,b,c with negative turn and clear successive pairs gives such a quadrilateral with any observer of its color, in order z,c,b,a. In both cases the four cyclic signs give strict extremality. To exclude a further hull site, extend the oriented edge inequalities to the whole hull, use general position to make them strict and use the sign at the diagonal to place the site in one of the two empty triangles.

Both colors occur in a group of size at least seven, and there is a monochromatic clear pair. Here are the finite arguments used in Lean. The first five sites cannot have one color, by the packet, diagonal and blocking tests below on their triples and quadruples. If there is no monochromatic clear pair, adjacent colors alternate. Every consecutive triple must turn positively since its endpoints have the same color and the middle site must block the chord. Applying the same tests on the first seven sites contradicts avoidance on positions 0,2,4,6. Lean checks these small implications directly by propositional case analysis. In particular all blockers considered lie between the end indices of the relevant triangle.

Consequently the two siblings have disjoint nonempty sets of clear-pair colors. Each forbids exactly one color for clear pairs. They also forbid negative-turn monochromatic triples with two successive clear pairs, since the observer group contains both colors. We refer to these restrictions as a profile. In the outer chart name the forbidden pair color red. The bottom profile used by the proof needs only the red pair test and the blue triple test. Apply the sibling argument again to the two children in this chart. Call the group forbidding blue toward its sibling D and the one forbidding red E. Reflect the whole drawing horizontally if needed so E starts to the left of D. This reverses both the horizontal order and the orientation signs and preserves the tests.

## Finite geometric exclusions

The proof uses four exclusions. In each case the sites are x-ordered, in general position, with no hole and with the bottom profile just described.

| Sites | Additional profile and boundary conditions |
| --- | --- |
| 10 | From above, red pairs forbidden |
| 10 | From above, blue pairs forbidden |
| 9 | From the left, blue pairs forbidden, first site lowest |
| 22 | From the right, red pairs forbidden, last site lowest and blue |

From above, a pair is blocked by an intervening point above the chord, and the prohibited triple has positive turn and the other color. For side views, heights are distinct. In increasing height order a right blocker k of ij has intermediate height and negative turn ijk. A left blocker has intermediate height and positive turn. The forbidden triple in height order has the other color and negative turn for a right view or positive turn for a left view.

Here is why the propositional checks apply to real drawings. The variables include the signs of sorted triples, site colors, and flags for empty monochromatic triangles. For four ordered sites a,b,c,d let A,B,C,D be the signs on abc, abd, acd, bcd. If A and C agree then B must agree, and if A and D agree then C must agree. This follows by expressing the corresponding determinants as positive weighted combinations up to a positive factor. If abc and acd are both flagged then A and D must differ. If abd and acd are both flagged then B and C must agree. Otherwise the indicated common diagonal gives one of the empty quadrilaterals proved above, allowing reversal of orientation.

For a monochromatic triple its flag must hold or there must be a blocking site inside its triangle. The closed vertical strip between the leftmost and rightmost sites contains the whole triangle. Thus we need only the other intermediate indices. When c lies inside abd, C and D differ. When b lies inside acd, A and B differ. These implications follow by testing the edges at the blocker and the opposite vertex. Hidden-pair variables have the witnesses described in the profile tests. The side cases also encode height comparisons, their transitivity and the turn constraints at local height maxima and minima. Orientation signs on unsorted triples are obtained by permutation parity. The interpretation assigns every variable directly from the real drawing.

## Checking the refutations

For each case the proof checks only the input clauses actually needed for a contradiction. It decodes variables via a symbol table and checks the entire literal list, including signs, against a geometric rule with checked site bounds. The validity theorem for that rule makes the geometric assignment satisfy the row. No assumption that a generator enumerated every possible clause is needed. A missing clause would matter only if a later step relied on it.

In the order of the table, the four certificates use 434, 138, 502 and 36,468 original clauses. They derive 159, 75, 194 and 84,287 further clauses respectively. The database for each case stores these rows in order. The invariant `Prefix` at index i says that the assignment satisfies every row with index less than i. The geometric checks establish this invariant at the end of the original rows.

Each step uses reverse unit propagation. Suppose the proposed row is false and mark each of its literals false. In a cited earlier row, all literals other than a designated pivot must already be marked false. Since the assignment satisfies that row, the pivot must be true. Mark its complement false. The final cited row has all its literals marked false, a contradiction. Thus the assignment satisfies the proposed row. For the three smaller cases, `block` extends the invariant by this argument, treating an out-of-range citation as a tautology.

For 22 sites the checker rejects a citation unless its index is strictly less than the current index. It scans each row as a counted sequence of 16-bit literal fields. To check the last cited row it uses 65,536 as the pivot, which cannot match any field. Hence every field must be marked false. The lemmas `forced` and `conflict` justify the two scans. The implementation selects a branch of the database using the low bit of the index and continues with the remaining bits. The lemma `select_eq` proves that this retrieves the same packed row as the original lookup. The lemma `chosen_eq` identifies the entire optimized check with the scan proved sound in `fastBlock`. Thus `chosenBlock` extends the same invariant.

The 22-site chain uses 1,718,163 references in 349 blocks. Starting from `inputs36468`, induction through the blocks gives satisfaction of all 120,755 rows. The last row is empty, so `close` yields a contradiction. Each smaller certificate likewise ends with an empty row. Lean checks the geometric tables and the propagation tests by kernel reduction. Neither the solver nor the programs that trim and pack its traces need to be trusted.

## Bounding overlap

When the child x intervals overlap, call the higher group H and the lower L. More precisely, any H pair whose open x interval overlaps the L interval has all of L below its line. With the roles exchanged all of H lies above. To see consistency, take one pair from each group with overlapping intervals. Up to exchanging the groups, the first left endpoint comes from H. The two orders are HLLH and HLHL. In each, constancy of each pair's signs on the other group and the packet implications above force opposite signs for the two pairs evaluated at the opposite group, with both pairs ordered left to right. Compare first the two extreme pairs, then each relevant pair with the opposite extreme pair.

The L sites strictly inside the H interval form a consecutive subdrawing of L. They inherit the bottom profile since any intervening H site is above their chord. Comparisons of an included L site with any L site from H give the reversed x order. Thus these sites are consecutive in the view from H and inherit the upper profile. Ten such sites are impossible by the two ten-site exclusions, applied to a consecutive window of ten if necessary. Restricting to that window preserves avoidance by the vertical strip argument and keeps every intervening blocker of a retained pair.

In a gap between consecutive L sites the H sites are above the endpoint chord. Both endpoints are below every line of a pair of gap sites. Hence the endpoint pair and every pair joining an endpoint to a gap site are clear from below. Two red endpoints are impossible. Two blue endpoints force all gap sites red by the forbidden blue triple, so two consecutive ones are impossible. With one red endpoint all gap sites are blue, and two consecutive gap sites together with the blue endpoint violate the triple test. Thus each gap contains at most one H site. Except possibly the rightmost H site, each H site in the L interval has a distinct immediate successor in L inside the H interval. The count is at most nine plus one. Neither child interval can contain the other since both sizes are at least 22.

## Trimming and the corner

Discard the H sites strictly inside the L interval, at most ten. If the two intervals are separated discard nothing. The remaining groups are an E prefix followed by a D suffix, each of size at least twelve. The retained H sites form a single tail. Any removed site between two retained L sites is above their chord. For a mixed chord the line through the removed site and the retained H endpoint has the L endpoint below, so the removed site is again above the chord. No bottom blocker was lost. The tail is also consecutive in angular order because all comparisons with removed sites put them on the same end. This preserves the side profiles.

Translate an E observer to the origin for D, and use \((-1/x,y/x)\) on the positive side. For E translate a D observer and use \((-1/x,-y/x)\) on the negative side. These maps preserve orientation and x order within their groups. Height comparison is given by the sign of the determinant with the observer. It is independent of the chosen opposite endpoint. The profiles become the left blue profile on D and right red profile on E. A left blocker cannot be farther right than both endpoints, by its turn and intermediate height. Thus the first nine sites retain the left profile. Likewise a right blocker cannot be farther left than both endpoints, so the last 22 retain the right profile whenever available.

D cannot start lowest by the nine-site exclusion. If E lost sites, D was the lower group and its first point lay inside the higher interval. Every D pair starting there sees the E observer above, making that first point lowest in the left chart. Hence E lost no sites and still has at least 22.

Mark prefix minima of height in D and suffix minima in E. The first D site and the first subsequent site lower than it form a clear pair from below and from the left. All intervening heights exceed the first height, and no later site can be a left blocker. These two records therefore have different colors. A mixed edge between marked sites is lower-clear. Indeed every intervening E site is higher than the E endpoint in its chart and every intervening D site is higher than the D endpoint in its chart. The height comparisons translate back to being above the mixed chord.

No marked E site is red, since it would pair with a marked red D site. If the last E site is not lowest, take the nearest earlier site below it. Both are blue suffix records. Their rising edge is lower-clear and any D site lies below its extension by the rightward height comparison. Together with a marked blue D site they form a forbidden blue triple. Therefore E ends at its lowest site and that site is blue. The last 22 sites violate the corner exclusion. This contradiction proves the restricted upper bound. Together with attainment it gives exactly 86 in this class.
