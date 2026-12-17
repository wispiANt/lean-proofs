# A doubled pentagon and its powers

In [*Looms* v2](https://arxiv.org/pdf/2309.03735v2), Aharoni, Berger, Briggs, Guo and Zerbib ask whether the fractional cover number of the union always equals the larger rank (4.1), and whether each side always has fractional cover number equal to the opposite rank (4.2). In our example all three values are 15/2 and both ranks are eight.

[Maksim Sekletsov, *Fractional counterexamples for looms*](https://doi.org/10.5281/zenodo.22945080), Theorems 1.1 and 1.2, already gave both negative answers and the vanishing ratios. We give a different construction with exact optima.

## The 65 vertices

Use five points modulo five. For each i make two links from i to i+1 and one from i to i+2. Give each link a tile of three cells. Give each point two private tiles of two cells each. The cells are distinct vertices, 45 on links and 20 private. In `Board.lean` a cell records a tile and an index in it.

An A-edge fills two disjoint links and a private tile at the remaining point. A B-edge chooses a point and takes one cell from each of its six link tiles and two private tiles. The image and cardinality conditions in `B` force exactly one cell per tile.

To see why the spanning condition in `A` gives exactly this description, let n tiles include h links. They have n+h point incidences and cost 2n+h cells. Spanning implies n+h ≥ 5 and n ≥ 3, so the cost is at least eight. Equality requires n=3 and h=2 with no repeated point. This proves that opposite edges meet in one cell (`one_tile`, `cross`). The samples below prove full support.

## Integral covers

For a proposed cover S, call a tile touched when S contains some cell of it, and full when S contains every cell of it.

To hit B, the full tiles must span the five points. Otherwise choose a cell outside S independently in each tile at a missed point. The converse is immediate. The cost calculation above gives the lower bound eight. At equality all cells of S belong to the three full tiles, giving precisely A (`spans_full`, `b_closed`).

To hit A, delete a pair of points whenever all its link tiles are touched. A point is good if two disjoint surviving pairs leave it out. Both private tiles at every good point must be touched, since the surviving pairs have untouched representatives. Write d for the number of link tiles on deleted pairs and b for the number of good points.

The theorem `masks` checks the following alternatives for all ten deletion bits. Either d ≥ 9, or d+2b ≥ 10, or some good point has all incident pairs deleted. In the last case all eight tiles at that point are touched. The ten bits range independently, so the 1,024 cases include the graph from any S. The five tests for goodness each list the three matchings of the complementary four points. The kernel checks every corresponding triple of tiles for every parallel choice. Disjoint groups of tiles add their costs in `touch_cases`. Thus at most eight cells force exactly one per tile of a star (`aSmall`).

Every edge hits all opposite edges, so both side minima are attained and both closure identities hold.

Now suppose S hits both sides. Let its n full tiles include h links. For any collection U of touched tiles, charge one cell per member and all cells of full tiles, deducting one per overlap. This gives
`|S| ≥ |U| + 2n + h − |U ∩ full|` (`budget`). Here n+h ≥ 5 and n ≥ 3.

* With nine touched links the overlap costs at most h, giving at least 9+2n.
* With ten touched tiles the overlap costs at most n, giving at least 10+n+h.
* With a touched star at p the overlap counts full tiles incident to p. Four other points require at least four incidences away from p, so the overlap is at most n+h−4. This gives at least 8+n+4.

Each bound is at least 15. The union of any opposite pair attains 15 (`jointLower`, `joint_attain`).

## Two distributions

Give each link cell weight 1/6 and every private cell zero. Each edge contains six link cells, so this weight is exact and totals 45/6. A pin would meet every edge in one vertex. Exact fractional weights need not be indicators.

In `Fractional.lean` each distribution uses fifteen equally likely samples indexed by a point p and a number k in {0,1,2}.

* For A, when k is 0 or 1, take copy k of the boundary links starting at p+1 and p+3. For k=2 take the diagonals starting at p+1 and p+2. Fill these and private tile k mod 2 at p.
* For B use the star at p. Choose cell k on each link and cell k mod 2 on each private tile.

In either sample list every link cell occurs twice and every private cell occurs once or twice. Thus every vertex occurs. For any nonnegative real cover w of the sampled side, summing the fifteen edge inequalities and interchanging finite sums gives 15 ≤ 2∑ w. This also bounds the union. The common weight attains all three bounds.

## Independent substitution

Take two finite looms as in `multiply`. The outer loom has ranks (a,a) and joint integral minimum 2a−1. The inner loom has ranks (c,c) and joint integral minimum 2c−1. In each loom assume a common nonnegative weight that sums to one on every edge and attains the fractional minimum on each side.

Following the blow-up in §5.2 of *Looms*, replace each outer vertex by a separate copy of an inner loom. On each side select an outer edge and independently select one corresponding inner edge at each of its vertices. Product edges have size ac. Opposite edges meet in one copy and there in one vertex. Full support persists.

Let P and Q index the copies in which S covers the first and second inner families respectively. The first product family is hit exactly when P hits the first outer family. Indeed, an outer edge avoiding P admits an avoiding choice in each of its copies. Hence the cost is at least c|P| ≥ ca. Equality forces P to be an opposite edge, each of its rows to be an opposite inner edge, and all remaining rows empty. The same proof works on the other side (`product_side`).

For a joint cover, each row costs at least c for one obligation and 2c−1 for two. Summing gives at least
`(c−1)(|P|+|Q|)+|P∪Q| ≥ 2a(c−1)+2a−1 = 2ac−1`,
since the union hits both outer sides. Opposite edges attain the bound.

Multiply the two exact weights pointwise on ordered pairs. The edge sums factor to one and total masses multiply. Conversely, for any product cover on one side assign each outer vertex the least weight of an inner edge in its row. These minima exist because the inner families are finite and nonempty. Independent choices of minimizers show that the resulting weights cover the outer family. A row with minimum m costs at least mq for inner fractional optimum q. For m positive divide the row by m and apply the inner bound. For m zero use nonnegativity. Summing proves the product lower bound (`cheapest`, `multiply_lower`).

Starting with the doubled pentagon and using it as the inner loom at each step gives order 65^t, rank 8^t, joint minimum 2·8^t−1 and all fractional values (15/2)^t for every positive integer t. The common weight is (1/6)^t on tuples of link cells and zero elsewhere.
