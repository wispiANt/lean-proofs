# Why the two stars suffice

Write k = n + 3 with n ≥ 0. Use k coordinates as colors. A cell specifies one letter at one coordinate. The construction combines constant rows and permutations, as in [Chen et al., Proposition 1 and the preceding example](https://arxiv.org/pdf/1212.6861v1#page=2), with two stars and an auxiliary letter. The extra entries let us give every vertex every color.

## Words and edges

In `Kiraly/Defs.lean`, the left side has one constant word for each of n ordinary letters. It also has every L(i,z), with auxiliary letter z at i and stars elsewhere. There are 2k − 3 auxiliary letters. A right vertex specifies an auxiliary letter and a permutation of the slots for this letter, two stars and each ordinary letter once. Interchanging the two star slots gives a different vertex even when the visible word is unchanged.

On a cross edge choose a coordinate where the two words agree. A constant word has a unique choice. For L(i,z), the canonical rule `color` takes i if the auxiliary entry matches. Otherwise it takes the first star in slot order unless that star is at i, in which case it takes the second.

To see spanning, place an ordinary letter anywhere for its constant neighbor. For L(i,z) put z at i to see i, or put the stars at i and h to see any h ≠ i. Conversely, a right vertex sees each ordinary position from the corresponding constant, its auxiliary position from the matching exception, and each star from an exception at the other star. These are `agrees`, `leftSees` and `rightSees` in `Kiraly/Lower.lean`.

## A lower bound for every agreement choice

On every walk of color h, the letter at h is constant. Thus every component maps to a cell. This transfer adapts the proof of Corollary 1.2 of OpenAI’s *Balanced counterexamples to Ryser’s conjecture at prime orders* to cross pairs. The image of any component cover hits every word and has size at most that of the cover (`transfer`). This allows cells to split into many components.

Suppose a hitting set S has fewer than 2k − 4 cells. Some auxiliary letter z is absent altogether. Each ordinary letter occurs in S by its constant word, and a star occurs by L(i,z). Call a coordinate available to a letter if the corresponding cell is outside S.

For any m ≥ 1 of these k − 2 distinct ordinary or star letters, their available coordinates together number at least m + 1. Otherwise each of the m letters costs at least k − m cells, and each other letter costs at least one. The excess over 2k − 4 is at least

    m(k − m) + k − 2 − m − (2k − 4) = (m − 1)(k − 2 − m) ≥ 0.

This contradicts the budget (`count`). Apply Hall's theorem to the k slots of a right word using z. Any subset containing the auxiliary slot sees every coordinate. A nonempty subset of the other slots with m distinct letters has at most m + 1 slots because only the star repeats. Hall gives an injection and hence a permutation. The resulting right word avoids S (`matching`, `obstruction`).

## A cover by actual components

For h ≠ i all edges from L(i,z) to right vertices with stars at h and i have unique agreement h. Such right vertices exist by permuting the two star slots. This complete bipartite subgraph lies in a single color-h component C(h,i), represented by the component through L(i,0) (`starPair`, `forced`, `inStar` in `Kiraly/Stars.lean`).

For distinct h,i,j, join L(j,0) to a right vertex with stars h,i and auxiliary letter 1. The edge must choose h or i. In the first case C(h,i) = C(h,j), and in the second C(i,h) = C(i,j). By permuting the triple, at most one of the three coordinates can distinguish the other two (`triple`).

Choose v for which C(v,a) and C(v,b) differ for some a,b distinct from v, if possible. Otherwise take any v. Select C(h,v) for all h ≠ v.

* For any right vertex, use the edge from L(v,z) with z different from its auxiliary letter. Its color h is a star outside v, so the right vertex lies in C(h,v).
* Exceptions at v are covered directly. For i ≠ v, if v distinguishes a and b then one of them, say h, has C(v,h) ≠ C(v,i). Thus h differs from i and the triple gives C(h,v) = C(h,i). If no coordinate distinguishes two others, any h outside v,i gives this equality. This covers all L(i,z).

Add one component of color v through each constant word. The union has at most k − 1 + n = 2k − 4 members (`pivot`, `upper` in `Kiraly/Cover.lean`). The lower bound forces equality (`exactOrdered`). This works even for n = 0. The two exactness targets restrict to k ≥ 4.

## Király's inequality

For k = 1,2 use the [cyclic matching construction described by Hawranick and Luo, §1.1, p. 3](https://arxiv.org/pdf/2603.04704v1#page=3), writing the color as a sum modulo k on two copies of the residues. Negating the left label changes a difference to this sum. Translation is bijective and 2k − 4 ≤ 0. For k ≥ 3 the proof uses the ordered words, starting at n = 0. These cases prove `constant_gap`. As √k ≥ 1, the same witnesses give `kiraly_lower_bound`. Any number that suffices for all spanning colorings must suffice for these examples.
