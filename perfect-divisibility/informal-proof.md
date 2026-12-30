# A counterexample from ordered independent sets

For a graph with an edge, deleting a set lowers its clique number exactly when the set meets every maximum clique. We build a finite odd-hole-free graph in which every perfect set misses a maximum clique. This answers [Hoàng's Problem 8.2](https://arxiv.org/pdf/1510.02324v3) and refutes [Conjecture 4.1](https://arxiv.org/pdf/2506.12660v2#page=5).

## 1. Independent sets in a binary Cayley graph

We first construct a graph $F$ with no closed walk of length five. This also excludes triangles, since traversing an edge twice more would give such a walk. Write $V$ for the binary vector space of dimension 1536 and $N=2^{1536}$ for its order. We choose $2^{192}$ distinct generators in $V$. A vertex $x$ is adjacent to $y$ when $x+y$ is a generator.

Maintain the condition that no odd list of at most five generators sums to zero, allowing repetitions. With $S$ the generators already selected, forbid sums of at most four elements of $S$, including the empty sum. Padding with zeros gives at most $(|S|+1)^4\le 2^{800}$ forbidden choices before any step. If a new odd relation existed, cancel pairs of occurrences of the newest generator. Either the old generators already violate the condition or the newest generator is forbidden. The resulting graph has no loops, has degree $2^{192}$ by translation and has no five-step closed walk by summing its edge differences.

We must also bound independent sets. For every $a\in V$ define $\chi_a(x)=(-1)^{a\cdot x}$. A nonzero $a$ has some coordinate equal to one. Translation by that coordinate vector pairs opposite signs. Thus $\sum_x\chi_a(x)=0$ for $a\ne0$, and symmetry gives the corresponding identity summing over $a$.

Put $\epsilon=2^{-100}$ and maintain the potential
$$
W(S)=\sum_{a\ne0}\prod_{x\in S}(1-\epsilon\chi_a(x)).
$$
The average trial potential, multiplying each summand by its factor for a prospective next generator, equals the old potential by cancellation. All terms are nonnegative. Since at least a fraction $1-\epsilon^2$ of vertices remain legal, one legal trial has potential at most $W(S)/(1-\epsilon^2)$. Choose such a vertex at every step. Bernoulli's inequality gives $(1-\epsilon^2)^{2^{192}}\ge1-2^{192}\epsilon^2\ge1/2$. The final potential is at most $2^{1537}$.

If $\sum_{s\in S}\chi_a(s)<-2^{112}$ for any nonzero $a$, pair every positive sign with a negative one. The paired factors contribute at least $1/2$. The excess negative signs contribute at least $(1+\epsilon)^{2^{112}}\ge 2^{4096}$ by applying Bernoulli in blocks of $2^{100}$. This exceeds the potential bound.

For an independent set $A$, put $u_a=\sum_{x\in A}\chi_a(x)$ and $\lambda_a=\sum_{s\in S}\chi_a(s)$. Expanding and summing characters gives
$$
\sum_a u_a^2=N|A|,\qquad \sum_a\lambda_a u_a^2=0.
$$
The first sum counts equal pairs. The second counts triples with $x+y=s$, which independence excludes. The constant character contributes $2^{192}|A|^2$ to the second sum. The rest contribute at least $-2^{112}N|A|$. Hence $|A|\le 2^{1456}$, including the empty case. Every two-colourable set has at most $a_0=2^{1457}$ vertices.

## 2. Ordered lists

Set $q=2^{1296}$, $r=2^{2^{1232}}$ and $d=2^{189}$. We seek $r$ independent lists of length $q$, with three further properties.

1. Consecutive entries have distance greater than three, allowing infinite distance.
2. There is an edge between every two distinct lists.
3. Every two-colourable vertex set misses some list.

With $h$ entries already chosen, let $U$ be the union of their open neighbourhoods. Exclude these entries and $U$, all vertices with at least $d$ neighbours in $U$, and the endpoints of walks of lengths two and three from the last entry if present. Every degree is between $2d$ and $16d$. Counting incidences bounds the third group by $16|U|$. At most
$$
h+16dh+16(16dh)+(16d)^2+(16d)^3
$$
vertices are excluded. Each addition gains at least $d$ new neighbours. Every completed list has at least $qd$ neighbours.

Retain exactly $w_h=N-2^{1484}$ legal choices for $h<2^{1286}$ and $w_h=N/2$ thereafter. Substituting the endpoint of each phase in the increasing exclusion bound proves there are enough choices. Uniform sampling of the leaves is uniform at each branch. Histories are stored in reverse order.

Fix a completed first list. The fraction of second lists avoiding all its neighbours is at most
$$
\prod_{h<q}\frac{\min(w_h,N-qd)}{w_h}.
$$
In the first phase each factor is at most $1-2^{-52}$. Blocks of $2^{52}$ factors give at most $1/2$ each. Thus the union over at most $r^2$ ordered pairs of different indices costs at most $r^2 2^{-2^{1234}}$.

For a fixed two-colourable set the fraction of lists avoiding it is at least $\prod_{h<q}(w_h-a_0)/w_h$. Each factor is at least $1-2^{-78}$. A block of $2^{77}$ factors retains at least half, hence the avoidance fraction is at least $2^{-2^{1219}}$. In every block of $2^{2^{1219}}$ independent samples, the chance all hit that set is at most half. There are $2^{2^{1232}-2^{1219}}\ge N+2$ such blocks. Union over at most $2^N$ tests costs at most $1/4$. Together the two failure bounds are strictly below one. Lean implements these comparisons by finite products and integer cardinalities.

## 3. Rows and gaps

Put $p=q-1$ and $m=rp$. In a graph $H$ give each occurrence its own entry vertex. Join entries when their originals are adjacent in $F$. In each of the $p$ gaps of each row place a label adjacent only to the two bordering entries. The labels form an independent set.

An all-entry closed walk of length five projects to one in $F$. With one label, the remaining three steps between its neighbours project either to a triangle or to a forbidden walk between consecutive entries. With two labels, their common neighbour forces the same row, and the remaining entry edge would be internal to that row. Three label positions are impossible. This also excludes triangles. In $J=\overline H$ a five-hole would give a five-cycle in $H$, and a longer odd hole would give a triangle on positions 0, 2 and 4 in $H$.

Suppose first that an independent set of $H$ omits an entry in every row, and fix one omission in each row. Charge every chosen entry left of the omission to its right gap and every chosen entry right of it to its left gap. Chosen labels use their own gaps. The charges are injective, so the set has at most $m$ vertices. Now suppose the set contains every entry of some row. By property 2 no other row is full. Delete the first entry of the full row. The remaining set omits an entry in every row, so it has at most $m$ vertices, and the original set has at most $m+1$. Thus the independence number is at most $m+1$, and equality requires a full row. The entries of one row and all labels of the other rows attain equality.

## 4. Why perfect sets must miss a row

Call a set admissible if every induced copy it contains of the complement of a graph with no closed five-step walk has a two-colourable underlying graph. This property pulls back through induced embeddings.

Every perfect set is admissible. Otherwise the underlying graph has an odd closed walk, since in the absence of one the parity of a chosen walk from a root in each component gives two colours. A shortest odd closed walk is an induced cycle. A repeated vertex splits it into shorter closed walks, one odd. A chord likewise closes the two arcs, one giving a shorter odd walk. Its length is $2l+1\ge7$ since triangles and five-cycles are excluded. A clique in its complement avoids its cyclic successor set, so it has at most $l$ vertices. The positions $0,2,\ldots,2l-2$ attain $l$. Each colour class has at most two vertices because the original cycle contains no triangle. Thus at least $l+1$ colours are needed, contradicting perfection.

In $J$ take the originals represented by entries of an admissible set. Choose one occurrence per original. These representatives induce the complement of the corresponding induced subgraph of $F$, so the originals are two-colourable. Property 3 gives a row with no selected entry.

## 5. Forcing an outside clique

Let $k=m+1$. For each $0\le j<k$ take the induced piece of $J$ retaining all entries and exactly $j$ labels. Its labels form a clique. If an admissible set avoids these labels, choose a missed row as above. Replace each retained label in that row by the entry immediately to its left and add the last entry of the row. These $j+1$ vertices form a clique outside the set. This also works for $j=0$.

Identify the label clique with a specified $j$-clique of a current graph, adding no other edges between the strict sides. Both graphs remain induced. Every clique lies in one side, preserving the bound $k$. A hole meeting the common clique can be indexed starting at a common vertex. Its nonconsecutive vertices form a path avoiding the common clique, so they lie in one strict side. Both neighbours of the starting vertex then belong to that side or the common clique. A hole avoiding the common clique also lies in one side.

Begin with a piece having no retained labels. Every admissible set leaves an empty clique. Whenever every admissible set leaves a $j$-clique, attach a separate piece along every labelled $j$-clique present before that stage, one at a time. All earlier embeddings survive. Pull an admissible set back to the old graph, choose an outside clique and use its attached piece to get an outside $(j+1)$-clique. All stages are finite. At the end every admissible set leaves a $k$-clique. The empty set is admissible, so the graph has an edge since $k\ge2$. No perfect set lowers the clique number. Taking the full vertex set in the definition finishes the proof.
