# Why the two-endpoint bound is sharp

Take one vertex from each shore. All components containing either vertex cover the graph, since every vertex has an edge to one of them. The edge between the chosen vertices saves one component, giving at most 2k − 1.

To force equality we construct two families of words. A cell is a symbol paired with its coordinate. Each opposite pair agrees in exactly one coordinate. Color its edge by that coordinate. Every cell used on one side occurs on the other, so the coloring is spanning. Along any path of a fixed color the symbol at that coordinate stays constant. Thus each monochromatic component gives one cell, and a component cover gives a set of at most as many cells meeting all words. In fact each used cell gives a complete bipartite component. It suffices to rule out a joint cell cover of size at most 2k − 2.

The following translation is informal. A word also defines an edge of a k-partite hypergraph, with the coordinate as part and its tagged symbol as vertex. Restrict to the used cells. Every vertex then occurs on both sides and every cross intersection is a singleton. Collapsing repeated edges preserves all transversals. The same lower bound on a joint transversal contradicts both the exact-cross and general cross-intersecting conjectures.

## A seed with many surviving cells

First forget coordinates. A loom of ranks (a,b) has two families X,Y of sets of sizes a,b. Opposite sets meet exactly once and minimum covers of either family are exactly the other family. Each ground element occurs on both sides. Let U(X,W) be the union of the X-sets disjoint from W. We seek a factor λ such that

    |U(X,W)| ≥ λa(b − |W|),    |U(Y,W)| ≥ λb(a − |W|).

Use seven points. Give every pair a tile of three cells and each point two private tiles of two cells each. All tiles are disjoint, giving 91 cells. An X-set takes entire tiles of three disjoint pairs and one private tile at the remaining point. A Y-set picks one cell in each of the eight tiles incident with a single point. These sets have sizes 11 and 8 and meet exactly once. We show λ = 91/88 works.

For Y, mark the points incident with tiles fully contained in W. At an unmarked point every available cell in an incident tile extends to a surviving choice. If u points are marked, the full tiles cost at least 3u/2. Tiles internal to those points contain at most 4u + 3u(u−1)/2 cells, including all full tiles. Thus

    |U(Y,W)| ≥ 91 − 4u − 3u(u−1)/2 − |W| + 3u/2.

For u from 0 through 7 and 2|W| ≥ 3u this implies the required bound. A cover must mark every point. With h full pair tiles and j full private tiles this requires 2h+j ≥ 7. Cost 3h+2j ≤ 11 forces h=3, j=1 and no repetition or waste, exactly an X-set.

For X, only the touched tiles matter. Here is the incidence count used in Lean. Generate 210 choices by listing four tiles covering each point exactly once. Each pair tile occurs 30 times, each private tile 15 times, disjoint pairs together six times, and a private tile with a pair avoiding its point three times. The kernel checks these identities and the validity of each entry. Completeness of the list is unnecessary since we only use it to lower-bound the surviving union and test putative covers.

Let d pair tiles and j private tiles be touched. Let m be the maximum touched pair degree. Write z for the number of surviving entries, p and b for the numbers of pair and private tiles in their union. Let q sum the numbers of entries using both members of each ordered pair of distinct touched pair tiles. Then

    630 + q ≤ 3z + 90d + 45j,     3z ≤ 30p,     z ≤ 15b,
    d(6d+6) ≤ 12dm + q.

Indeed an entry using t touched pairs contributes t(t−1) to q and 3+t(t−1) ≤ 3t for 1 ≤ t ≤ 3. Each private deletion kills at most 15 entries. For the last inequality, each touched pair has at least d+1−2m disjoint touched pairs.

At a point of touched degree e each untouched private tile retains at least 15−3(d−e) entries. In particular, the following estimates hold.

* If d ≤ 4, then b+j ≥ 14.
* If j ≤ 1, use an untouched private tile at a maximum-degree point. Then both z and p are at least 15+3m−3d, since every surviving entry there uses three pairs and each pair appears there at most three times.
* If j=0, d is 5 or 6 and m ≤ 3, at least two points have degree ≥ d−4. Otherwise the degree sum is at most 3+6(d−5) < 2d. Thus b ≥ 4. If j=0, d=7 and m ≥ 3, then b ≥ 2.

For d+j ≤ 8 these inequalities imply that either z is positive and 8(3p+2b) ≥ 91(8−d−j), or d=6, j=2, m ≥ 3, q=z=0. This finite arithmetic split is Seed.num. It first excludes d ≤ 4 in the failure case and then splits d=5,6,7,8 at m=2. In the exception all touched pairs intersect. Three incident pairs force every other pair through their common point. Both private tiles there must be touched. Hence a cover of size at most eight takes one cell per tile of a star, exactly a Y-set. The exception has zero residual demand. This proves both seed bounds.

## Independent substitution

Replace every element of a loom of ranks (a,b) by a separate copy of one of ranks (c,d). In each outer word choose an inner word of the corresponding side independently at each element. Opposite intersections remain unique. For a deletion W let Q be the outer elements where W covers the inner first family. A first-side cover requires Q to hit every outer first word and costs at least d|Q|. Equality at bd forces a minimum outer cover, minimum inner covers there and no other cells. The reverse argument is identical.

If the factors are λ and μ, every surviving inner word in each copy indexed by U(X,Q) extends to a surviving product word. Therefore the residual size is at least

    μc(d|U(X,Q)| − (|W|−d|Q|)) ≥ μλac(bd−|W|),

using λa ≥ 1 and |W| ≥ d|Q|. The same applies in reverse.

## The explicit progression

Use 100 seeds, giving R=11^100, s=8^100 and factor (91/88)^100 > 10. Finally substitute a block of 100s copies, using the whole block on the first side and an arbitrary singleton on the second. The ranks become r=100sR and s, with r ≥ 100s². Call the resulting elements boards. If each surviving first word has at most 4s boards in a fixed exceptional set, each block in its residual union contains at most 4s such boards. In particular at least nine tenths of the union are outside that set.

## Two permutations

Fix M ≥ 100r², a=sM and k=ra. Each board has rows (i,j) with r palettes i and M indices j, and a columns ℓ. Color (i,ℓ) is a coordinate. A left word chooses x in X, bijects its boards to palettes and chooses one entire row of that palette per board. A right word chooses y in Y and independently for each palette bijects the a rows on y to the columns, taking one cell per row. Every color occurs once in each word. Opposite words share one board and there meet in exactly one cell. Prescribing a single assignment in a permutation is possible by a swap, so every cell extends on both sides.

Suppose S hits all words and |S| ≤ 2k−2. A row is touched if it meets S. Write q(v) for the number of palettes having all M rows touched at board v. Let H consist of the heavy boards with q(v) ≥ r−4s. Let D consist of the dense rows containing at least a−4r selected cells and V their boards. Write h=|H|, d=|D|. Direct counting gives h ≤ 3s and d ≤ 3r.

Hall's theorem on each x gives j boards with at least r+1−j common blocked palettes. Otherwise one can choose untouched rows. Thus j(r+1−j) ≤ 2rs. For 4s ≤ j ≤ r−4s the product exceeds this by concavity and r ≥ 100s². When j < 4s all j boards are heavy and j=1 requires complete blockage. Consequently an x with at most one heavy board and no completely blocked board has at most 4s inactive boards, where inactive means q(v)=0.

For each y some palette has no avoiding permutation, since the choices are independent. Hall gives p rows with at least a+1−p common selected columns. Now p(a+1−p) ≤ 2ra and a ≥ 100r². The same gap shows that if y contains at most one dense row and no full row, then p > a−4r. Each board there has at least M−4r touched rows in that palette.

## Simultaneous counting

Let T be all touched rows, F those in H, O=T minus F, and m the selected mass in D. Counting one cell per touched row outside D gives |T|+m ≤ |S|+d. Use the two integer quantities

    L = 2|F| + |O| − 2d,      P = 2m + |O|.

Their sum is at most 2|S|. This deliberately subtracts the full possible overlap until the final step.

Let u count active boards outside H. Then |F| ≥ h(r−4s)M and |O| ≥ uM. If h<s, the first Hall conclusion, residual estimate and block argument give u ≥ 9r(s−h). If h=s and H misses a word, u ≥ r−4s. If h=s and a heavy board is incompletely blocked, delete the other s−1 heavy boards. The same block argument gives u ≥ 9r−1. In these cases and when h>s,

    4rs+r ≤ 2(2h(r−4s)+u),

so L ≥ 2(k+r) using d ≤ 3r and M ≥ 100r². Otherwise h=s, H hits X and all its rows are touched, so L ≥ 2k−6r.

Let v count boards outside H and V with some palette having at least M−4r touched rows. Then

    P ≥ 2d(a−4r) + v(M−4r).

For d<r the second Hall conclusion on words avoiding V gives v ≥ 10s(r−d)−3s ≥ 7s(r−d). For d=r with repeated boards it gives v ≥ 7s. If d=r on distinct boards with an incomplete dense row, omit that board from the deletion and discard it afterwards, giving v ≥ 7s−1. In these cases and when d>r, 4rs+2 ≤ 4ds+v. Substitution with M ≥ 100r², d ≤ 3r gives P ≥ 2(k+4r). Otherwise there are r full rows on distinct boards and P ≥ 2k.

Thus both exceptional configurations are forced. We need k touched rows on H and k cells in the full rows, saving at most |H ∩ V| since the full rows are on distinct boards. If V hits Y then V belongs to X and H belongs to Y by minimality, so the saving is at most one. Otherwise choose y avoiding V. If y=H there is no saving. If y differs from H its size s gives a board outside both sets. It contributes at least M−4r extra touched rows, more than offsetting any saving of at most s. Each case contradicts the budget.

Taking M = 100r² gives k = 10^8·11^300·8^400. For this k the lower bound contradicts the proposed universal 2k − 2. The same construction attains 2k − 1 at every subsequent step of size rs.

## All sufficiently large palettes

Start again from the seed. The progression proof uses equal widths and therefore imposes divisibility on k. To remove this restriction we vary the widths while keeping the total on every first word equal to k. All parameters below are local to this construction.

Use 300 copies. Write R = 11^300 and s = 8^300. The residual factor (91/88)^300 exceeds 1000. Set C = 1000R, M = 300sC(C+1), D = 10^6 s C M and r = DR. Replace each element by D copies, using the full block on the first side and a singleton on the second. Call the resulting elements boards. The resulting loom has ranks r,s and retains the factor. A surviving first word contains every copy in each of its blocks. Thus if each surviving word has at most D/2 exceptional boards, at most half of its entire residual union is exceptional.

## Rows with prescribed widths

Fix the loom first. Put n = Cr, w = n!, and let N be the number of boards after replication. The proof allows any integer k at least the maximum of

    4,   1 + 50rs(6r + 30r²),
    2n + 6rR + 1000s²(w+1) + 256r²s(1 + Nw + n(3+1024r²s)).

This large bound lets us sample full permutations, even when several permutations give the same menu. Only the number of boards and fixed parameters occur in the threshold.

Write k = r(CL + f + 4m) + e with 0 ≤ e < r. Take L = ⌊⌊k/r⌋/C⌋ − 1. Divide ⌊k/r⌋ − CL − 250R by four to get quotient m and remainder f − 250R. Thus 250R ≤ f ≤ 250R+3 and 180R ≤ m ≤ 438R. Split the colors into n groups. There are rm groups of size L+4, rf+e of size L+1, and the remaining groups have size L.

At each board prescribe m slots of the longest type and f plus a correction of the middle type. Fill the remaining slots up to C with the shortest type. To distribute the corrections, fix a second word before replication. Select e pairs of a serial index and an index among R. At the copies of that word use the number selected at their serial index. Elsewhere use zero. Every first word receives correction e by orthogonality. For each type, the sum of the quotas over any first word is exactly the group population of that type. Every quota is at least C/8 and the ratio of quota to population lies between 1/(2r) and 2/r. The width of each menu on board v is a fixed a(v) with |a(v) − k/r| ≤ R.

On board v put b(v) = ⌊k/s⌋ rows, adding k mod s on one fixed first word. Every second word has k rows. Choose the groups in a row by permuting all groups within their types and reading designated slots. Sample these permutations as evenly as possible on each board, so every permutation occurs. A row contains one cell per color in its groups.

A left word takes one row per board of a first word so that the menus partition the groups. Allocate disjoint slots by type using the quota sums. Each board's designated slots can be carried to its allocation by a type-preserving bijection. A common permutation of the allocation realizes any prescribed menu at one board, so every cell extends on the left. A right word matches the rows of a second word bijectively to the colors using available cells. Opposite words share precisely the cell matched to the chosen row at their unique common board.

## Avoiding touched rows

Suppose S consists of at most 2k cells. A row is touched if S meets it. For a fixed first word forbid the permutations at a board that give menus with no untouched representative there. Write F(v) for the forbidden fraction. If the permutation space has size W ≤ w, each permutation has at least ⌊b(v)/W⌋ representatives. Thus the touch count is at least (1 − 1/(1000s))kF(v)/s. In particular the sum of F over the word is at most 3s.

Call a board heavy at (1 − 1/(500s))k/s touches and active at k/(5rs) touches. Suppose at most one board is heavy, none completely touched, and more than D/2 are inactive. Then every F is below one, at most one exceeds 1 − 1/(1000s), and each inactive board has F below 1/(4r).

Mark boards at forbidden fraction 1/(100C). Mark groups at the same threshold for the sum over boards of the probability of a forbidden menu containing that group. The combined count is at most M by summing incidences. Greedily assign disjoint allowed menus to marked boards, taking the possible exceptional one first. Then place each remaining marked group at a fresh inactive board. There are enough such boards. Previously used groups number at most MC. The chance of meeting them is at most 8MC/r, or 16MC/r conditional on including a prescribed unused group by sampling without replacement. The choice of D makes the first bound less than 1/(1000s) and the second less than 1/2. A prescribed group occurs with probability at least 1/(2r), so the forbidden fraction at a fresh board leaves an allowed choice.

Pin the chosen slots. Each still possible ordered forbidden assignment on one remaining board has at most twice its initial probability, since avoiding the pinned groups there had probability at least 1/2. Join two events if they share a board or group. Their total neighboring probability at any event is bounded by 2(C+1)/(100C).

Forcing an ordered assignment slot by slot swaps the requested label into place. Recording the old label reverses each swap. Uniform permutations therefore become uniform conditional on the pins. Every true nonneighbor remains true because neither its slots nor its labels are prescribed. Consequently the probability of an event given avoidance of any collection of nonneighbors is at most its original probability p. For arbitrary conditioning families excluding that event, induction bounds this by 2p. First condition on avoiding the nonneighbors. If neighbors remain, the induction bound and a union bound make the probability of avoiding those neighbors at least one half. Positivity follows at each step since 2p < 1. This proves simultaneous avoidance and yields an untouched left word.

## Right words and Hall's theorem

Call a row dense when at most 4r of its cells lie outside S. Suppose a second word has no avoiding matching, at most one dense row and no full row. Hall gives a rectangle of p rows and q colors with p+q > k, all existing cells of the rectangle in S. Put a = k−q. Each of the p rows has at most a < p available colors. If p ≤ 4r they are dense, forcing one full row. Each row has width at least 5k/(6r), so a < k/(4r) with p > 4r also exceeds the budget of 2k.

Set E = ⌊k/(256r²s)⌋ and m′ = 1024r²s. Our threshold ensures E ≥ Nw + n(3+m′), 2k ≤ m′E and 128r²sE < k. Let J consist of groups with at least m′ of the q colors, and let u count groups outside J. Each group has size at most k/n+3, so ku ≤ (a+E)n. At most E of the p rows can contain a group in J since each such row costs at least m′ cells.

Some type has at most fraction u/n outside J. Sampling two slots of this type without replacement gives probability at most (u/n)² of avoiding J. Rounding the menu samples adds at most W rows per board. Thus an² ≤ ku² + 2En². Combining the two bounds gives an ≤ au + 3En and then aq ≤ 4Ek. Since a ≥ k/(4r), we have q < k/(8rs).

Choose any of the q colors. It appears on at least 3k/(8rs) rows of each board, by the quota ratios and the sampling bound. Fewer than q rows lie outside the rectangle. Hence **every board in this second word has at least k/(4rs) touched rows**. This also proves extension of any prescribed cell. Take S to consist of the rest of its row. There is at most one dense row, no full row and only one touched row, so an avoiding matching exists and must use the prescribed cell.

## Why the charges force equality

Suppose S meets both word families and costs at most 2k. Write H for the h heavy boards and V for the boards of the a dense rows. We have h ≤ 3s and a ≤ 3r since heavy boards have nearly k/s touches and a dense row costs at least k/r − 5r. Charge all selected cells on dense rows to the right. Charge one unit to the left for each other touched row on H. Outside H, charge half a unit per nondense touched row to the left on active boards and half to the right on boards outside V with at least k/(4rs) touches. A row may receive both half charges. Write L,P for twice the respective charges, so L+P ≤ 4k.

Let u count active boards outside H and t count boards outside H and V with at least k/(4rs) touches. The touch and width estimates imply

    (100rh + 10u)k ≤ 50rs(L+6r) + rk,
    (8sa + t)k ≤ 4rs(P+30r²).

On the left, omitting dense rows loses at most 6r doubled units. On the right the total doubled width loss is at most 30r². Overlap among the boards counted by u and t is paid by the split charge.

If a < r, all second words missing V satisfy the Hall test. Their residual union implies t ≥ 1000s(r−a) − 3s ≥ 900s(r−a). Thus P ≥ 2k − 30r² in all cases.

If h < s, every first word missing H has at most D/2 inactive boards by permutation avoidance. The block argument gives u ≥ 500r(s−h). For h = s, a missed first word gives u ≥ r/2. If a heavy board has an untouched row, repeat the residual argument after dropping this board from H, obtaining u ≥ 500r−1. In all these cases and for h > s the first displayed estimate forces L+P > 4k by the threshold. Hence H is a minimum cover of the first family, a second word, and all its k rows are touched. Now L ≥ 2k−6r forces a = r and t = 0 by the second estimate.

Repeated dense boards would give |V| < r and a residual union of at least 1000s boards, impossible with t = 0. If one dense row is incomplete, discard its board from V for the residual test. The remaining second words have at most one dense row and none full. Again at least 1000s boards would have to lie in H and the discarded board. Thus the dense rows are full on r distinct boards.

Any second word missing V lies in H and therefore equals H. To rule out even this one survivor, let Q be the original boards whose D copies all belong to V. Each original second word avoiding Q lifts outside V, with any available copy at any one site prescribed. If |Q| < R, expansion before replication gives more than s surviving original boards, impossible since all must occur in the projection of H. Otherwise V is exactly R full blocks. A surviving original word then admits different lifts since D ≥ 2. Consequently V hits all second words and is a first word.

The r full rows on V now have total width exactly k. The k touches on H overlap these rows in at most one unit since V and H meet once. This gives |S| ≥ 2k − 1. The component transfer and the two-endpoint cover give equality in the example and identify the least universal budget.

The threshold precedes the choice of k. Thus the conclusion holds for every sufficiently large k. Neither construction determines the remaining small cases of Question 1.9.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.
