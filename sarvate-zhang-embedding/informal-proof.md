# Embedding equal-group triple systems: the Sarvate–Zhang problem

## 1. Problem and results

A \(\operatorname{GDD}(m,n,3;0,\lambda)\) is a multiset of triples on \(m\) disjoint groups of \(n\) points. Pairs from the same group occur zero times; pairs from different groups occur \(\lambda\) times. A \(\operatorname{BIBD}(v,3,\lambda)\) is a multiset of triples in which every pair of distinct points occurs \(\lambda\) times. A triple has three distinct points, but a block may be repeated. An embedding injects the points and retains the blocks with their multiplicities.

Sarvate and Zhang [1, §6 and Table 1] ask for the least number \(s_*\) of extra points needed to embed a \(\operatorname{GDD}(m,n,3;0,\lambda)\) in a \(\operatorname{BIBD}(mn+s_*,3,\lambda)\). We take \(s_*\) to be the least number that works for all such inputs, as the Lean statement does; by Section 2 the answer does not depend on the input. We consider their remaining class:
\[
 m\ge3,\qquad m\equiv1,3\pmod6,\qquad n\equiv5\pmod6,\qquad \lambda\equiv1,5\pmod6,
\]
with positive \(n,\lambda\). Their guesses for \(s_*\) were \(mn+1\) when \(m\equiv3\) and \(mn+3\) when \(m\equiv1\).

**Universal bound.** Put \(S=(m-1)n+2\). Every input embeds with \(S\) extra points. Since \(n\ge5\), this is strictly less than \(mn+1\), and hence also less than \(mn+3\). Both guesses are false.

**Exact values.** Write \(r=\lambda\bmod6\in\{1,5\}\), and let the two-point condition mean \(m\equiv1\pmod6\) and \(mr\le\lambda\).

- At any index, \(s_*=2\) if and only if the two-point condition holds. Also \(s_*=4\) if and only if that condition fails and \(m\le2\lambda\).
- For three groups, \(s_*=6\) at index one and \(s_*=4\) at every higher admissible index.
- At index one with \(m\equiv1\pmod6\), the answer is \(S\) if \(n\le m\), and \(m+1\) otherwise.
- At index one with \(m\equiv3\pmod6\) and \(m\ge9\), the answer is \(S\) if \(n\le m+2\), and \(m+7\) otherwise.
- For \(n=5\), apply the following rules in order: the answer is \(2\) under the two-point condition, \(4\) if \(m\le2\lambda\), \(6\) if \(m=3\), and \(S\) otherwise.
- For thirteen groups at index five, \(s_*=8\) for every admissible \(n\ge11\). At \(n=5\) the preceding rule gives \(62\).

**The full formula.** For \(\lambda\ge5\) and \(n\ge11\), the answer is the least positive even \(s\le S\) for which \(mn+s\equiv1\) or \(3\pmod6\), \(mE(s)\le\lambda\binom s2\), and, if \(s=2\), \(m(\lambda\bmod6)\le\lambda\). Here \(E(s)\) is obtained by rounding \(\max\{s/2,\lceil\lambda n\max(0,s-n+1)/2\rceil\}\) up to the next integer congruent to \(-\lambda(\binom n2+ns)\) modulo three, including the starting integer if it already has that residue. At index one and at group size five, use the cases above.

Lean proves the universal bound, the two strict comparisons, the exact values above, and the exact minimum for the full class. Section 8 explains why the counting lower bound is attained. The Bryant–Horsley embedding theorem [5] (the proved Lindner conjecture) used in the proof is also formalized. Section 3 records the overlap with Horsley [2], whose Theorem 2 already refutes the guesses for large group counts.

## 2. The leave and counting obstructions

Write \(G_i\) for the old groups and \(N\) for the set of \(s\) extra points. After relabeling by the embedding, the cross-group pairs are already used \(\lambda\) times. The **leave** to be filled consists of \(\lambda\) copies of each within-group, old–new, and new–new pair. Conversely, a triangle decomposition of this multigraph extends any input, so the optimum does not depend on the input's blocks.

Inputs exist: take a Steiner triple system (STS) on the \(m\) group labels, using Kirkman's classical existence criterion \(m\equiv1,3\pmod6\) [8]. Replace each label triple, ordered as \((i,j,k)\), by all triples \(\{(i,a),(j,b),(k,a+b)\}\) with \(a,b\in\mathbb Z_n\). Each pair across its three groups determines the third coordinate uniquely. Repeat the blocks \(\lambda\) times. In particular at \((m,n,\lambda)=(3,5,1)\) this gives the 25 triples of the addition table modulo five, an explicit witness to `tiny_gdd_exists` in `Challenge.lean`; `gdd_exists` in `SarvateZhang/Inputs.lean` proves existence throughout the class.

The old leave degree \(\lambda(n-1+s)\) is even, so \(s\) is even. The full pair count \(\lambda\binom{mn+s}{2}\) is divisible by three and \(3\nmid\lambda\), hence \(mn+s\equiv1,3\pmod6\). Thus \(s\equiv2,4\pmod6\) for \(m\equiv1\), and \(s\equiv0,4\pmod6\) for \(m\equiv3\). At \(s=0\) a triangle of the leave must stay in a single group, whose edge count \(\lambda\binom n2\equiv\lambda\pmod3\) precludes a decomposition.

Let \(F_i\) be the multigraph of new pairs used by triples with one point in \(G_i\), and let \(e_i=|E(F_i)|\), with multiplicity. For each \(x\in N\), the \(\lambda n\) incidences from \(x\) to \(G_i\) are used two at a time except for the \(d_{F_i}(x)\) incidences used singly. Thus every \(d_{F_i}(x)\) is positive odd. In particular,
\[
 e_i\ge s/2,\qquad m\le\lambda(s-1),\qquad \sum_i e_i\le\lambda\binom{s}{2}.
\]
The number of triangles through two points of \(G_i\) and one new point is \((\lambda ns-2e_i)/2\). It is at most \(\lambda\binom n2\). Moreover the triangles meeting \(G_i\) cover precisely \(\lambda(\binom n2+ns)+e_i\) pairs with multiplicity. Consequently
\[
 e_i\ge \lambda n(s-n+1)/2,\qquad
 e_i\equiv-\lambda\left(\binom n2+ns\right)\equiv-\lambda(1+2s)\pmod3.
\]
The new-only residual has even degrees (both \(m\) and \(\lambda\) are odd), and its edge count is divisible by three by subtracting the group counts from the total leave count. These divisibilities do not themselves guarantee a triangle decomposition.

Summing the old-pair inequality and applying the new-pair budget gives
\[
 f(s):=s(s-1)-mn(s-n+1)\ge0. \tag{1}
\]
At \(s=2\), \(e_i\) is odd and congruent to \(\lambda\pmod3\), hence at least \(r\). This gives the two-point condition, including the order congruence. At \(s=4\), \(e_i\ge2\) and \(e_i\equiv0\pmod3\), so \(e_i\ge3\); therefore \(3m\le6\lambda\).

### Exact lower bounds at index one and at group size five

At index one the degree bound gives \(s\ge m+1\). For \(m\equiv1\) and \(n\le m\),
\[
 f(m+1)=m(n-1)(n-m-1)<0,\qquad f(S-2)=n(n+1-2m)<0.
\]
By convexity, \(f\) is negative between these endpoints. Since any admissible size below \(S\) is at most \(S-2\), this proves the lower bound. If \(n>m\), the residues give \(n\ge m+4\), and the degree lower bound \(m+1\) suffices.

Suppose \(m\equiv3\), \(m\ge9\) and \(\lambda=1\). At \(s=m+1\) the new-edge budget forces every \(e_i=s/2\equiv2\pmod3\) instead of the required residue zero. At \(s=m+3\), every \(e_i\) must be at least \(s/2+2\): \(s/2\equiv0\) and the required residue is two. But the total slack above \(ms/2\) is \(\binom{s}{2}-ms/2=s=m+3<2m\). The next admissible candidate is \(a=m+7\). If \(n\le m+2\), concavity in \(n\) gives \(n(m+8-n)\ge5(m+3)\) on \([5,m+2]\) by the endpoint values. Thus \(f(a)\le-4m^2-2m+42<0\), and \(f(S-2)<0\) as before. Convexity excludes all admissible sizes from \(a\) to \(S-2\). If \(n>m+2\), then \(n\ge m+8\), and the lower bound is \(m+7\).

For \(n=5\), once two and four have been excluded and \(m\ge7\), the next candidate \(a\) is eight for \(m\equiv1\) and six for \(m\equiv3\). Here \(f(a)=56-20m\) and \(30-10m\), respectively, both negative. The same convexity argument gives \(s\ge S\). For three groups at index one, four fails \(m\le2\lambda\) and zero is impossible, so the first possible size is six. At higher index with three groups the first possible size is four. For thirteen groups at index five, two and four fail their bounds, and six is inadmissible; thus \(s\ge8\).

## 3. The universal construction and its relation to prior work

First decompose the leave at index one. Label the old points by \(A=\mathbb Z_m\times\mathbb Z_n\), with the first coordinate naming the group. Temporarily take new copies of the labels in \(A\) and one more point \(\infty\). Color each finite pair \(xy\) by the old point \((x+y)/2\), and each pair \(x\infty\) by \(x\). At each finite vertex \(x\), the finite pairs supply every color except \(x\), which its infinity edge supplies; all colors also occur once at \(\infty\). Thus each color is a perfect matching. Interpret each colored edge as a triple adjoining its old color point.

Delete the \(n-1\) new points \((0,b)\) with \(b\ne0\), and omit the color triple on \(\{(0,0),\infty\}\). At each surviving \(x=(i,j)\) with \(i\ne0\), pair the deleted labels as \((0,b),(0,-b)\). Insert the triple consisting of \(x\) and its two missing old colors \((i/2,(j+b)/2)\), \((i/2,(j-b)/2)\). This restores exactly the missing old–new pairs at \(x\). It uses every old pair \(\{(h,u),(h,v)\}\) with \(h\ne0\) exactly once: the preimage is \(x=(2h,u+v)\) and \(b=\pm(u-v)\). At \((0,0)\) and \(\infty\) the retained triples supply precisely the nonzero-group colors. What remains is the clique on the zero old group and these two new points. An STS on \(n+2\equiv1\pmod6\) fills it.

The new set has size \(mn+1-(n-1)=S\). Repeat the **added** triples \(\lambda\) times for the leave at index \(\lambda\); the input is retained as given, not decomposed into index-one designs.

**Prior work.** For index one the leave on the old set is \(H=mK_n\) on \(u=mn\) vertices. Inequality (1) is precisely the edge bound \(|E(H)|\ge s(u-s+1)/2\) in Horsley [2, §1], with the two allowed ranges separated by \(\alpha(H),\beta(H)\). The refinement in [2, Lemma 5], originating in Bryant [3], requires a subgraph of the leave whose complement in the leave decomposes into triangles and whose edges are colorable with \(s\) colors, with at least \(s(u-s+1)/2\) edges. In an embedding take the old edges used with a new point, colored by that point. In our leave each color has at most \(m(n-1)/2\) edges, giving \(s\ge m+1\) for \(s>0\) by the same bound.

Specializing Horsley [2, §1, Lemmas 5 and 20, Theorem 2] to the index-one leave \(H=mK_n\), Theorem 2 already gives an embedding with \(S=(m-1)n+2\) new points for \(m\equiv1\pmod6,\ m\ge19\), or \(m\equiv3\pmod6,\ m\ge21\), for every group size in our class. Indeed its degree and edge hypotheses are \(n-1\le(u-9)/4\) and \(mn(n-1)/2<(u-5)(u-11)/32+2\). The second follows from \((u-5)(u-11)=u(u-16)+55\) and \(u-16\ge16(n-1)\) for \(m\ge16\) (it fails at each smaller admissible \(m\)); the first holds in the stated ranges. Also \(u+S\) is admissible, \(S>(u+1)/2\), and \(f(S)=(n-1)(n-2)>0\), so \(S\ge\beta(H)\). This already contradicts both guesses on those ranges. With the edge and edge-colouring bounds it gives the exact index-one value \(S\) for \(n\le m\) there; at the boundary \(m\equiv3,\ n=m+2\) the per-group congruence of Section 2 is also needed, since the edge bound alone does not exclude \(s=m+1\). Repeating the *leave fill*, not the input, gives the same upper bound \(S\) at every admissible index in these ranges, so the guesses were already refuted there at higher index as well. For \(n=5\) in those ranges, the lower bound in Section 2 makes \(S\) exact whenever both the two- and four-point tests fail. This does not give the general higher-index minimum. Theorem 2 does not give the small-side attainments \(m+1\) and \(m+7\), and it does not apply at smaller group counts.

Our explicit construction removes the group-count restriction. The index-one \(m+1\) branch is a consequence of the classical one-hole existence theorem and a one-factorization, together with the counting lower bound. The two- and four-point tests use classical incomplete triple systems for the empty-new-pair layers. See the proof for the allocation and counting steps specific to this problem. We did not locate a prior complete minimum formula, a construction attaining this uniform bound for the whole class, or an earlier formalization of these embedding statements; this is not a claim of priority.

## 4. Local fillings and the two- and four-point constructions

A **local fill of index \(k\)** on one group and \(N\) covers every old pair within the group and every old–new pair \(k\) times; it covers the new pairs according to a specified multigraph. We combine one such fill of index \(\lambda\) per group with new-only triangles to fill the leave.

We use the Colbourn–Hoffman–Rees characterization [4]: for \(t\ge3\) groups of size \(g>0\) and one hole group of size \(w>0\), the graph of pairs between groups has a triangle decomposition if and only if
\[
 w\le g(t-1),\qquad g(t-1)+w\equiv gt\equiv0\pmod2,\qquad
 g^2\binom t2+gtw\equiv0\pmod3.
\]
At \(g=1\), this lets us extend a local template on \(n_0\) old points and \(s\) new points: make those \(n_0+s\) points the hole and the \(n-n_0\) additional old points singletons. Add \(k\) copies of the hole design for index \(k\). It supplies precisely the required pairs involving the additional old points. When both the hole and the total order are Steiner-admissible, this singleton-hole case also follows from Doyen–Wilson [9], or by embedding an STS on the hole via Bryant–Horsley [5] and deleting its blocks, as in the formal proof.

**One perfect matching, index one.** Choose an old hub, and join it to the edges of the prescribed matching on \(N\). Fill outside the hole consisting of the hub and \(N\). For \(s\equiv2\pmod6\), \(n\ge s+3\), we have \(t=n-1\equiv4\) and \(w=s+1\equiv3\pmod6\); the size and parity conditions hold and both edge-count summands are divisible by three. For \(s=2\) the local graph is simply \(K_{n+2}\).

**One star on four new points, index one.** With old points \(h_0,h_1,h_2\), new center \(c\) and leaves \(x_0,x_1,x_2\), use \(\{c,h_i,x_i\}\) and \(\{x_i,h_{i+1},h_{i+2}\}\) for \(i\in\mathbb Z_3\). Every old and mixed pair is covered once and the only new pairs are the three spokes. For \(n\ge11\) transfer with \(t=n-3\equiv2\pmod6\), \(w=7\), where \(t\ge8\) and \(\binom t2+7t\equiv1+2\pmod3\). For \(n=5\), with two additional old points \(p,q\), use instead \(\{h_0,h_1,h_2\},\{c,p,q\}\) and, for each \(i\), \(\{c,h_i,x_i\},\{x_i,p,h_{i+1}\},\{x_i,q,h_{i+2}\}\). The hub triangle, \(pq\), and the six hub-to-\(p,q\) pairs account for all old pairs; the blocks at each new point supply its five old neighbors once.

**No new pairs, for \((k,s)=(2,4)\) or \((6,2)\).** On \(\mathbb Z_n\), the difference class \(D_d=\{\{i,i+d\}:i\in\mathbb Z_n\}\), \(1\le d\le(n-1)/2\), has degree two at every old point. Joining each edge of a class copy to a new point gives that new point two incidences with each old point. For \(n=5\) choose classes \(d,e=1,2\), and for \(n=11\) choose \(d,e=4,5\). At index two assign the four new points one class each in order \(d,e,d,e\). At index six assign the two new points three copies each of \(d,e\), respectively. At \(n=11\) also use two developments of \(\{0,1,3\}\) at index two, or **three** such developments at index six; each development (all translates) covers one copy of each of classes 1, 2, 3. At index six additionally decompose \(3K_n\) on the old points by taking all \(\{i-d,i,i+d\}\), for \(i\in\mathbb Z_n\), \(1\le d\le(n-1)/2\). Each difference occurs twice as a short edge and once as a long edge, since doubling permutes differences up to sign. This supplies exactly the remaining three old-pair layers at either base size. For \(n\ge17\), transfer from five old points: \(t=n-5\ge12\) is a multiple of six, and \(w=9\) or 7, so size, parity and divisibility hold. Existence of these empty layers also follows from Stern's incomplete-triple-system theorem [6] (Wang–Yin [7, Theorem 1.4]); the explicit proof here gives the templates used in the development.

**Two new points.** Under the two-point condition, set \(e_i=r\) except in one group where \(e_i=\lambda-(m-1)r\). The sum is \(\lambda\); every \(e_i\) lies between \(r\) and \(\lambda\) and is congruent to \(\lambda\pmod6\). In group \(i\) use \(e_i\) copies of the matching fill and \((\lambda-e_i)/6\) copies of the index-six empty-new-pair fill. This covers the sole new pair \(\lambda\) times and proves attainment at two, hence the claimed equivalence by Section 2.

**Four new points.** For \(m\le2\lambda\), give each group one star, choosing centers as evenly as possible, and add \((\lambda-1)/2\) copies of the index-two empty-new-pair fill. If \(c_v\) stars are centered at \(v\), the new pair \(uv\) is used \(c_u+c_v\) times. Use \(c_v+(\lambda-m)/2\) copies of the new-only triangle omitting \(v\). These are integers and nonnegative: \((m-\lambda)/2\) is an integer at most \(m/4\), and \(c_v\ge\lfloor m/4\rfloor\). The two such triangles through \(uv\) supply exactly \(\lambda-c_u-c_v\) further copies. This proves attainment at four. The four-point equivalence, including the higher-index three-group result, follows from Section 2 and the two-point equivalence.

**\(m+1\) new points.** If \(m\equiv1\pmod6\) and \(n\ge m+4\), partition \(K_{m+1}\) into its \(m\) perfect matchings using the midpoint coloring on \(\mathbb Z_m\cup\{\infty\}\). Give one matching fill to each group, and repeat the added blocks at index \(\lambda\). Together with Sections 2–3 this proves both index-one branches for \(m\equiv1\).

## 5. Six new points for three groups

We need a local index-one fill whose new pairs are the double star \(01,02,03,14,15\). Here are the bases for five and eleven old points: the new points are 0 through 5 and the old points start at 6. In each list, the pair check is to sort the three pairs from each triple: among the resulting 45 and 126 pairs respectively, none is repeated, and the only pairs wholly in \(\{0,\ldots,5\}\) are the five stated edges. The remaining counts are \(\binom n2+6n\), so every pair touching the old group is covered.

**Five old points**

```text
(0,1,6) (0,2,7) (0,3,8) (0,9,10) (2,6,9)
(2,8,10) (3,7,9) (3,6,10) (4,6,7) (1,4,10)
(4,8,9) (1,5,9) (1,7,8) (5,6,8) (5,7,10)
```

**Eleven old points**

```text
(0,1,6) (0,2,7) (0,3,8) (0,9,10) (0,11,12) (0,13,14) (0,15,16)
(2,6,9) (2,8,11) (2,10,13) (2,12,15) (2,14,16) (3,7,9) (3,6,12)
(3,11,13) (3,10,16) (3,14,15) (4,6,13) (5,6,16) (6,7,8) (6,10,14)
(6,11,15) (1,10,11) (5,7,11) (4,11,14) (9,11,16) (1,7,14) (5,8,10)
(5,9,14) (8,12,14) (5,12,13) (1,5,15) (7,13,15) (4,10,15) (7,10,12)
(4,7,16) (8,9,15) (1,4,8) (4,9,12) (1,9,13) (1,12,16) (8,13,16)
```

**An eleven-point hole.** For \(n\ge17\) transfer the five-old-point template with an eleven-point hole and \(t=n-5=6k\) outside points, \(k\ge2\). The singleton case of [4] applies (\(11\le t-1\), both degrees even, both edge-count summands divisible by three). Neither the hole nor the total order is Steiner-admissible, so one cannot use the STS subsystem argument here. The following explicit construction is the route formalized.

Label the outside points by \(\mathbb Z_t\). A distance \(d<H=t/2\) denotes the undirected class of all \(\{x,x+d\}\); the antipodal class \(H\) is a perfect matching. Put \(r=k-2\), \(a=\lceil r/2\rceil\), \(b=\lfloor r/2\rfloor\). Pair by reflection in two consecutive intervals, starting at \(r+1+\delta\). The first has length \(2a\) (empty if \(a=0\)) and gives the odd differences \(1,3,\ldots,2a-1\). The second has length \(2b+1\), leaves its midpoint unused, and gives even differences \(2,4,\ldots,2b\). Take \(\delta=1\) if \(k\) is even and the unshifted midpoint \(M=r+1+2a+b\) is even; take \(\delta=0\) otherwise. The last position is \(3r+1+\delta<H\). Each \(d=1,\ldots,r\) comes from exactly one pair of positions \(p<q\). Develop \(\{0,d,q\}\) modulo \(t\): its lengths are \(d,p,q\) since \(q-d=p\). All the lengths used this way are distinct across the starters: the \(d\)'s are at most \(r\), and each used position occurs once and is larger than \(r\). Each length is below the antipode, so development covers its class exactly once.

To factor the unused pairs, a lone odd distance \(e<H\) gives two perfect matchings, from even \(x\) to \(x+e\) and to \(x-e\). Pairing an even distance \(d<H\) with an odd distance \(e\le H\) works as follows. The \(d\)-cycles on the two parities are simple cycles of length at least three. Translation by \(e\) pairs the even-side cycles with the odd-side cycles. With rungs \(\{x,x+e\}\) for even \(x\), these form disjoint prisms. Color the edges of each even-side cycle properly with three colors (alternate two, using the third on the last edge if the length is odd), copy the colors to its partner, and color each rung with the color missing at both ends. This gives three perfect matchings. If \(e<H\), the opposite orientation from even \(x\) gives a fourth matching; if \(e=H\), the rungs already use up the antipode.

- For \(\delta=0\), the unused distances below \(H\) are \(M\) and \(3k-4,\ldots,3k-1\). Pair the two even top distances with the two odd ones to get eight matchings. If \(M\) is odd, its two matchings and the antipode give three more. If \(M\) is even, then \(k\) is odd; pair the even midpoint with the odd antipode. That prism gives three matchings and uses up the antipode.
- For \(\delta=1\), the unused distances below \(H\) are \(r+1,M+1,3k-3,3k-2,3k-1\). Of these only \(3k-2\) is even. Pair it with one odd distance to give four matchings; the three other odd distances give six, and the antipode gives one.

In either case join each of the eleven perfect matchings to a different hole point, using one triple per edge. Together with the developed triangles this covers precisely the pairs not wholly in the hole. Adding it to the five-old-point template yields the required double-star fill.

**Assembly.** Use the double-star fills in the three groups with center-and-leaf orders \((0,1,2,4,3,5)\), \((2,3,1,4,0,5)\), \((4,5,1,3,0,2)\). The first two entries in each order are the adjacent centers, the next two are leaves of the first center, and the last two are leaves of the second. The stars use each central pair once; between any two center pairs the two stars use opposite matchings. They partition \(K_6\). Adding the fills therefore completes every input at index one. This attains the lower bound in Section 2, also finishing the exceptional three-group branch of the five-points-per-group result.

## 6. The index-one band with answer \(m+7\)

Suppose \(m\ge9\), \(m\equiv3\pmod6\), and \(n\ge m+8\). Put \(s=m+7\). The plan is to partition \(K_s\) into \(m\) spanning graphs, each a three-edge star and a matching on its remaining vertices, plus new-only triangles. Then we fill each group's assigned graph locally.

**Partitioning the new pairs.** Write \(N=\mathbb Z_m\cup I\) with seven points in \(I\). On \(\mathbb Z_m\) color a finite edge by its midpoint. Color \(c\) is a matching missing only \(c\). Reserve three distinct nonzero distance classes \(D_d=D_{-d}\); each removes the edge \(\{c-d/2,c+d/2\}\) from color \(c\). Label the points of \(I\) by the seven offsets consisting of zero and the six \(\pm d/2\). In color \(c\) pair the point labeled \(a\) with \(c+a\). Each color is now a perfect matching, every finite–\(I\) edge is used exactly once, and only the reserved finite classes and \(K_I\) are uncolored.

For an uncolored path \(b-a-d\) whose shortcut \(bd\) has color \(c\), replace \(bd\) in that color by \(ab,ad\). Since \(a\)'s original matching partner is distinct from \(b,d\), this makes a star centered at \(a\) and leaves a matching on the other vertices. The shortcut becomes uncolored. We take the paths edge-disjoint and switch each color once.

- **\(m\ge15\).** Set \(h=m/3\) and reserve \(D_1,D_3,D_h\). For each \(t\in3\mathbb Z_m\), translate the cycle \((0,1,-2,-1,-4,-3,0)\) by \(t\). Its vertices are distinct. The positive starts for steps of size 1 are \(0,-2,-4\), and for steps of size 3 are \(-2,-4,-3\). Both lists contain one start in each residue modulo three. The cycles therefore partition \(D_1\cup D_3\). Switch at the translates of \(1,-1,-3\). The shortcuts form the triangle \(t+\{0,-2,-4\}\), with distances 2 and 4 outside the reserved classes and midpoints \(t-1,t-3,t-2\), giving each color once. The finite uncolored pairs are exactly the shortcut triangles and \(D_h\), which consists of the triangles \(\{j,j+h,j+2h\}\), \(0\le j<h\).
- **\(m=9\).** Reserve \(D_1,D_2,D_4\), the edges across the three classes \(C_j=\{j+3i:0\le i<3\}\), \(j=0,1,2\). Between \(C_j\) and \(C_{j+1}\) (cyclically), leave the equal-index pairs unused, and switch at each vertex of \(C_j\) using its two edges to the other indices in \(C_{j+1}\). The shortcuts form the triangle on \(C_{j+1}\) and their midpoints are exactly its three points: in a coset of the order-three subgroup the midpoint of two distinct points is the third. Thus each color is switched once, and the uncolored finite pairs are the three class triangles and three equal-index triangles.

In both cases \(K_I\) is decomposed by the translates of \(\{0,1,3\}\) on \(\mathbb Z_7\). This completes the partition.

**Prefill and local completion.** For one of the allocated graphs \(F\), treat the star vertices as a group of size four and the matched pairs as \(t=(s-4)/2\) groups of size two. Here \(t\ge6\) and \(3\mid t\), so [4] applies: \(4\le2(t-1)\), both degrees are even, and \(4\binom t2+8t=2t(t+3)\) is divisible by three. The triangle on the three star leaves supplies the only missing pairs in \(K_N-E(F)\) not between these groups. Thus there is a partial STS on \(N\) with leave exactly \(F\).

For clarity, the formal proof uses the following direct construction of this size-two/four design rather than the whole characterization. On six regular points, a one-factorization of \(K_6\) can have any prescribed matching as one factor by relabeling; join the other four factors to the four hole points. On twelve regular points on \(\mathbb Z_{12}\), the translates of \(\{0,1,3\}\) use distances 1, 2, 3 once, and distances 4 and 5 give four matchings by the prism argument of Section 5. Join those matchings to the four hole points, leaving the antipodal pairs as the regular groups of size two. Now write \(t=3k\). For odd \(k\), use \(k\) groups of size three on \(\mathbb Z_k\times\mathbb Z_3\), with triples \(\{(a,i),(b,i),((a+b)/2,i+1)\}\) for distinct unordered \(a,b\) and every \(i\). Same-layer pairs determine the endpoints and successive-layer pairs determine the other endpoint from the midpoint, so this covers exactly the cross-group pairs. Inflate by two, using the addition-table operation of Section 2, to obtain groups of size six. For even \(k\equiv0,4\pmod6\), delete a point and its incident blocks from an STS on \(2k+1\); the deleted blocks pair the remaining points into \(k\) groups of size two and the remaining blocks cover all cross-group pairs. Inflate by three. For \(k\equiv2\pmod6\), delete a point from an STS on \(k+1\) in the same way and inflate by six, giving \(k/2\) groups of size twelve. In each case fill the inflated groups by the six- or twelve-point construction with the **same** four-point hole. The resulting number of regular pairs is \(3k=t\); the fills never cover a hole pair, and the inflated blocks cover only pairs across inflated groups.

Apply the Bryant–Horsley theorem [5]: any partial STS on \(u\) points embeds in an STS of every admissible order \(v\ge2u+1\). Here \(u=s\), \(v=n+s\ge2s+1\), and \(v\equiv5+4\equiv3\pmod6\). Label the additional points by the old group. Delete the prefilled blocks. The remaining triples cover precisely the old clique, the old–new pairs and \(F\). Do this independently for every group, add the new-only triangles of the partition, and retain the input. This attains \(m+7\), completing the index-one result with Section 2.

## 7. Eight new points for thirteen groups at index five

We first need an index-two local fill on eight new points using just **two copies of one prescribed new pair** \(xy\). For \(n=11,17,23,29\), on \(\mathbb Z_n\) use two copies of the developments of the first zero, one, two or three triples, respectively, in the list
\[
 \{0,3,7\},\qquad \{0,5,11\},\qquad \{0,8,17\}.
\]
Their respective difference sets, when used, are \(\{3,4,7\},\{5,6,11\},\{8,9,12\}\). Exactly three classes with \(d\ge3\) remain, twice each; join one to each of the six new points other than \(x,y\).

In \(D_1\cup D_2\), take \(\{n-2,n-1,0\},\{0,1,2\}\), and the consecutive disjoint triples partitioning \(3,\ldots,n-3\). These triangles are edge-disjoint, use all four edges at 0 and use two edges at each other vertex. Include two copies of these triangles. In each of the two residual layers the degree is zero at 0 and two at every other point. Join one layer to \(x\), one to \(y\), and include two copies of \(\{0,x,y\}\). This covers exactly the required pairs. For \(n\ge35\), transfer the eleven-old-point template with hole size 19 and \(t=n-11\ge24\) divisible by six; all singleton-hole conditions hold.

Factor \(K_8\) into perfect matchings \(F_0,\ldots,F_6\) (for example, pair binary triples by each of the seven nonzero XOR differences). Assign \(F_0,F_1,F_1,\ldots,F_6,F_6\), one per group, using the index-one matching fill of Section 4. Set aside a triangle decomposition of \(K_8-F_0\): label the four matched pairs by 0, 1, 2, 3 and the two points of each pair by bits. On group triples 012, 013, 023, 123 use respectively the bit patterns \((0,0,0),(0,1,0),(0,1,1),(0,1,0)\) and their complements. Each pair of groups sees both bit differences once and thus all four crossing pairs are covered. Also set aside two copies each of two edge-disjoint triangles of \(K_8\), say two vertex-disjoint triangles; write \(E(T)\) for their six edges.

Subtract the assigned matchings and the set-aside triangles from \(5K_8\). The residual is \(2(K_8+F_0-E(T))\), with \(28+4-6=26\) double-edge slots. Assign any two slots to each group and use the index-two fill for each slot. This makes local index \(1+2+2=5\) and uses the residual exactly. Together with the original blocks and the set-aside triangles this completes the design. Section 2 excludes every smaller size. This mixed-index argument gives the thirteen-group result without relying on the higher-index families below.

## 8. Attaining the counting bound at higher index

For \(\lambda\ge5\) and \(n\ge11\), Section 2 gives the counting test in Section 1, including the separate two-point condition. The upper endpoint \(S\) passes because the universal construction works there. Let \(L\) be the first passing size. If \(L>n-1\), the polynomial exclusion shows that \(L=S\). Sizes two and four are attained by the constructions of Section 4. For \(6\le L\le n-1\), the proof partitions the new pairs into one allocation per old group and new-only triples, fills each group with its allocated new pairs, and combines those fills with the input. Through size 24, the proof uses finite certificates where needed alongside general constructions. For larger sizes it uses uniform constructions split by the residues of \(L\) and \(\lambda\). For \(L\ge28\) with \(L\equiv4\pmod6\), the proof selects from index-one layers and two kinds of index-two star partition when \(m\le\lambda(L-3)\). When \(m>\lambda(L-3)\), it uses the saturated star partition with ordinary index-one star layers instead. This attains \(L\) in every remaining case.

The certificate data are not assumptions. Lean checks the number and validity of the allocations, the triples, and every new-pair multiplicity. It also checks the local-fill certificates against the prescribed old, mixed, and new pair multiplicities. Packed checks prove that carries cannot hide an incorrect pair count.

### Explicit constructions at six, eight and ten points

The following are special-case constructions for the higher-index formula; they need not use the same witnesses as Lean. The six-, eight- and ten-point minima are instances of the formal theorem. For \(\lambda\ge5\), after the two- and four-point tests, the first admissible size at least six is six if \(m\equiv3\pmod6\), and eight if \(m\equiv1\pmod6\). At \(n\ge11\), the old-pair lower bound at either size is inactive. For these sizes the minimum group budget rounds \(s/2\) up to the residue \(-\lambda(1+2s)\pmod3\). For \(n\ge11\) the following thresholds are sufficient as well as necessary, so when smaller sizes fail they give the exact minimum (at \(n=5\) the rule of Section 1 applies instead):

| \(m\bmod6\) | \(\lambda\bmod6\) | Extra points | Threshold |
|---|---|---:|---|
| 3 | 1 | 6 | \(m\le3\lambda\) |
| 3 | 5 | 6 | \(4m\le15\lambda\) |
| 1 | 1 | 8 | \(m\le7\lambda\) |
| 1 | 5 | 8 | \(5m\le28\lambda\) |

Here is how these constructions attain the thresholds. At residue one use the index-one double star on six points or the index-one matching on eight. Use empty-new-pair index-six layers to raise the index. At residue five the local allocation is a three-edge star plus a matching on the other vertices. For six points it is obtained from the index-one double star and an index-four fill with two copies of a prescribed pair; for eight use the index-one matching and two index-two fills from Section 7. In either case use the trade that removes \(axy,byz,czx,abc\) and inserts \(xac,yab,zbc\), with \(a,b,c\) old and \(x,y,z\) new. It leaves old and mixed pair counts unchanged and releases one copy of each of \(xy,yz,zx\). For the eight-point trade the matching supplies \(axy\) and the two double-edge fills supply \(byz,czx\); one of them also supplies the old triangle through its hub \(b\) after relabeling. For six points use the double-star edges \(zx,zy\) with distinct old points and the two-copy fill on \(xy\); relabel its old hub and core triangle to make the trade. For the index-four fill on six new points, at \(n=11,17,23\) use four copies of the developments of the first zero, one or two triples, respectively, from \(\{0,4,9\},\{0,6,13\}\). Five classes remain. Use two developments of \(\{0,1,3\}\), leaving two layers of \(D_1\cup D_2\) and ten class copies of distances at least three. In the first two layers apply the core construction of Section 7, giving two copies of \(\{0,x,y\}\) and degree two to each of \(x,y\) off the hub. Assign one of the ten class copies to each of \(x,y\) and two to each of the other four new points. This gives index four, including at the old hub, and preserves the old core triangle through 0. For \(n\ge29\) transfer the eleven-old-point base with a hole of size 17. For the empty index-six layers on six or eight new points, the small old sizes \(11,17,23,29\) use six copies of successively zero through three developments from \(\{0,4,9\},\{0,6,13\},\{0,8,18\}\). These leave five classes including 1, 2, 3; use \(10-s\) developments of \(\{0,1,3\}\), then assign the remaining \(3s\) class copies three per new point. The larger old sizes follow by singleton-hole transfer: from eleven old points once \(n\ge29\) for six new points, or \(n\ge35\) for eight.

The partition of the new pairs uses the following ingredients:

- **Six points, residue one.** Use \(m/3\) layers of the three-double-star partition of \(K_6\). The even number of remaining layers is filled with copies of a triangle decomposition of \(2K_6\): develop \(\{\infty,0,1\}\) and \(\{0,2,4\}\) on \(\mathbb Z_5\) with \(\infty\) fixed.
- **Six points, residue five.** Use five finite pair partitions with \((m,\text{new-pair index})=(3,1),(9,3),(15,5),(21,7),(27,9)\). They combine with a partition of \(8K_6\) into 30 star-plus-matching graphs. For the latter take the orbit of the star at 0 with leaves \(\infty,2,3\) and matching edge 14 on the projective line over \(\mathbb F_5\), under projective transformations of square determinant. The group has order 60 and acts transitively on unordered pairs: it is transitive on points, and the stabilizer of \(\infty\) contains all translations on the finite points. The stabilizer of the graph lies in the order-ten stabilizer of 0; it contains negation but no element of order five, since such an element cycles the other five points and cannot preserve the matching edge. Its order is two. Thus every pair is used equally often, namely \(30\cdot4/15=8\) times. Increasing the number of groups by 30 increases the least odd index meeting the threshold by eight. Any remaining even index is filled as above.
- **Eight points, residue one.** When smaller sizes fail, \(m>2\lambda\). Set aside \(h=(7\lambda-m)/6\) copies of \(K_8-F_0\), with the triangle fill from Section 7. Here \(h\) is an integer in \([0,\lambda]\). The remaining \(\lambda\) copies of \(F_0\) and \(\lambda-h\) copies of each other factor give exactly \(m\) matchings.
- **Eight points, residue five.** On \(\mathbb F_2^3\), assign each two-dimensional subspace \(P\) a distinct nonzero direction \(d(P)\in P\), by Hall's theorem on the 3-regular incidence graph. For each \(c,P\), use a star at \(c\) on \(c+P\) and the direction-\(d(P)\) matching on the other coset. A pair occurs as a star edge six times (two centers, three planes through its difference) and as a matching edge four times (one chosen plane, four centers). The 56 allocations partition \(10K_8\). Write \(m=r+56q\) with \(r\in\{1,3,\ldots,55\}\). For each of those 28 remainders there is a finite pair partition at the least positive odd index \(k_r\) satisfying \(k_r+r\equiv0\pmod3\) and \(5r\le28k_r\). Then \(\lambda-10q=k_r+6h\) for \(h\ge0\), by the same parity, congruence and inequality. Use the remainder partition, \(q\) copies of the 56-allocation partition, and \(h\) copies of the all-triples layer, which supplies \(6K_8\).

The small finite partitions in these two residue-five gluing arguments are certificate-based results, not a claim that the numerical budgets alone suffice. A certificate lists the labeled star-plus-matching graphs and the new-only triangles; the check expands them into pairs and verifies the graph count and every pair multiplicity (15 or 28 pair counts). The finite certificates were checked separately from the search that produced them. The gluing indices in those certificates are budgets on the new pairs only; the local old-group fills use the actual design index \(\lambda\).

**Ten extra points.** For \(n\ge11\) and admissible order \(mn+10\), completion at ten is possible if and only if \(6m\le45\lambda\). In Section 2 the ten-point group budget is at least five and is divisible by three, so each group uses at least six of the \(45\lambda\) new pairs. This proves necessity. In particular, when smaller sizes fail, this threshold gives \(s_*=10\).

For sufficiency, assign each group a spanning three-edge star and a matching on the other six new points. To realize this graph at index one, prefill its complement in \(K_{10}\) using the design of type \(2^3 4^1\) from [4] and the triangle on the star leaves. The embedding theorem [5] extends that partial STS to order \(n+10\), which is \(3\pmod6\) and at least \(2\cdot10+1=21\); deleting the prefill gives the local fill. Raise the index with \((\lambda-1)/2\) index-two layers that use no new pairs. For \(n=11,17,23,29\), take two copies of the developments of the first \((n-11)/6\) triples from \(\{0,4,9\},\{0,6,13\},\{0,8,18\}\). These developments use disjoint sets of three difference classes, leaving five classes; assign their ten copies one per new point and join the old edges to that point. For \(n\ge35\), transfer from eleven old points using the singleton-hole construction of Section 4 with a hole of size 21.

To partition the new pairs, the finite certificates give \(a\) allocated graphs and a triangle decomposition of the remainder in \(kK_{10}\) for \((a,k)=(1,1),(3,1),(5,1),(7,1),(30,4)\). The last partition uses no triangles. Write \(m=30q+r\) with \(r\) odd and \(1\le r\le29\). After taking \(q\) copies of the 30-graph partition, the remaining budget satisfies \(6r\le45(\lambda-4q)\). Let \(j\) be the least positive odd integer with \(6r\le45j\). Then \(j\) is 1, 3 or 5 and \(j\le r\le7j\), so \(r\) is the sum of \(j\) numbers in \(\{1,3,5,7\}\). Overlay the corresponding index-one partitions. Fill the remaining even index with copies of a triangle decomposition of \(2K_{10}\): on \(\mathbb Z_9\cup\{\infty\}\) use all translates of \(\{0,7,8\}\) and \(\{0,4,7\}\), the three triples \(\{i,i+3,i+6\}\) for \(0\le i<3\), and \(\{\infty,i,i+4\}\) for every \(i\in\mathbb Z_9\). The translates supply multiplicities \((2,2,1,1)\) in the four finite difference classes; the other triples finish classes 3 and 4 and supply both copies of each pair at infinity.

All 45 pair counts in each finite certificate and in the triangle decomposition of \(2K_{10}\) were verified computationally, as were the resulting new-pair counts on all 880 triples with lower bound ten in the sample range \(m<92,\ n<140,\ \lambda<62\). This sample checked this construction set; the formal theorem covers every triple. Separate checks covered the index-one fill at \(n=11\), the four index-two bases and the transfer at \(n=35\), and all pairs of the added leave at five sample triples.

These explicit constructions do not by themselves reach every first candidate of twelve or more; the region they leave is the region not settled by those constructions, not an open region of the full result. For the general attainment proof in Lean, see `SarvateZhang/CountingAttainment.lean` for the exclusion above \(n-1\), `SarvateZhang/CountingUpTo24.lean` for candidates through 24, and `SarvateZhang/ExactMinimum.lean` and `SarvateZhang/CompleteMinimum.lean` for the remaining residue classes.

## References

1. D. G. Sarvate and L. Zhang, “An open problem in embedding,” *Journal of Combinatorial Mathematics and Combinatorial Computing* **121** (2024), 53–57. [DOI](https://doi.org/10.61091/jcmcc121-05).
2. D. Horsley, “Small embeddings of partial Steiner triple systems,” *Journal of Combinatorial Designs* **22** (2014), 343–365. [DOI](https://doi.org/10.1002/jcd.21359).
3. D. Bryant, “A conjecture on small embeddings of partial Steiner triple systems,” *Journal of Combinatorial Designs* **10** (2002), 313–321. [DOI](https://doi.org/10.1002/jcd.10017).
4. C. J. Colbourn, D. G. Hoffman and R. Rees, “A new class of group divisible designs with block size three,” *Journal of Combinatorial Theory, Series A* **59** (1992), 73–89. [DOI](https://doi.org/10.1016/0097-3165(92)90099-G).
5. D. Bryant and D. Horsley, “A proof of Lindner's conjecture on embeddings of partial Steiner triple systems,” *Journal of Combinatorial Designs* **17** (2009), 63–89. [DOI](https://doi.org/10.1002/jcd.20189).
6. G. Stern, “Tripelsysteme mit Untersystemen,” *Archiv der Mathematik* **33** (1979), 204–208. [DOI](https://doi.org/10.1007/BF01222747).
7. J. Wang and L. Yin, “A class of group divisible designs with block size three and index λ,” *Australasian Journal of Combinatorics* **46** (2010), 51–66. [Full text](https://ajc.maths.uq.edu.au/pdf/46/ajc_v46_p051.pdf).
8. T. P. Kirkman, “On a problem in combinations,” *Cambridge and Dublin Mathematical Journal* **2** (1847), 191–204.
9. J. Doyen and R. M. Wilson, “Embeddings of Steiner triple systems,” *Discrete Mathematics* **5** (1973), 229–239. [DOI](https://doi.org/10.1016/0012-365X(73)90139-8).
