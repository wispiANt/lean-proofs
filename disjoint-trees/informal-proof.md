# Row orders and marked exterior products

Let the nonempty target shores have sizes $a,b$, and write $K=b$ and $n=K-1$. The host relation on $X,Y$ has more than $(a-1)|Y|$ pairs and at least $K$ neighbours at every row. Thus both host shores are nonempty and $|Y|\ge K$. We prove the host contains the prescribed tree, preserving the two shores.

## 1. Reserve a row

For $a=1$ choose any row and inject the columns into its neighbourhood. Otherwise, while the chosen leaf of the current tree is a column, delete it. Removing a leaf preserves connectedness and acyclicity. All rows remain, so at least two vertices remain and a leaf exists. Finiteness forces us eventually to choose a row leaf. Delete this row too and root the remainder at its former neighbour.

It suffices to embed this remainder with an unused row adjacent to the root image. Put the deleted row there. Every omitted column had one row neighbour, which is still present. Restore these columns one at a time. At most $b-1$ labels are used before any addition, and the parent has at least $b$ choices.

## 2. What is counted

Assign each $y\in Y$ a vector $v_y=(1,t_y,\ldots,t_y^{K-1})$ for distinct rational numbers $t_y$. Every $K$ distinct labels give a basis of $V=\mathbb Q^K$ by the Vandermonde determinant.

For a rooted piece let $m,p$ count its rows and columns **excluding its root**. We need the following bound whenever $p\le n$. Take a host incidence $xy$ and a permutation of $X$. Write $U$ for the set of rows preceding $x$.

* At a row root use $x$ there and put the other rows injectively in $U$, avoiding $x$.
* At a column root use $y$ there and put all rows injectively in $U$.

Respect all adjacencies. The nonroot column images are enumerated by a tuple of length $p$ whose range is their image set. The formal definition allows collisions. Let $W\subseteq\bigwedge^p V$ be the span of products of the vectors in these tuples. Define the loss
$$
1-\frac{\dim(v_y\wedge W)}{\binom np}.
$$
Marking by $v_y$ kills a tuple containing $y$ or any repeated label. Every nonzero marked generator therefore gives an injection on the nonroot columns and avoids $y$. The spaces increase with $U$.

Sum losses over all incidences and all row orders. We claim this total is at most $m|Y|$ times the number of orders. A singleton contributes zero because the empty product spans degree zero and every marked vector is nonzero. This includes $K=1$.

## 3. Leading indices and gluing

Fix an ordered basis. Give index set $I$ weight $\sum_{i\in I}2^i$. The highest weight with nonzero coordinate gives the leading set. The weights distinguish subsets. A subspace has as many leading sets as its dimension. Indeed, restriction to those coordinates is injective. Conversely, vectors chosen with distinct leading sets are independent by looking at the highest leading set in a proposed dependence.

For disjoint leading sets, wedging gives their union as leading set. Overlapping monomials give zero, and a disjoint pair gives the union up to sign. Weights add, so the top pair is unique.

Choose the basis to contain $v_y$ and let $H$ be the kernel of multiplication on the left by $v_y$ in the relevant degree. Use the leading sets of $W+H$ avoiding the marked index as successes. The leading sets of $H$ are exactly the sets containing that index. Each such basis monomial lies in $H$, and an avoiding leading set would survive multiplication. Hence the success count equals $\dim(W+H)-\dim H=\dim(v_y\wedge W)$ by rank–nullity. There are $\binom np$ candidates.

Split a piece into two meeting only at the root, with no edges between their interiors. On disjoint row pools, products of the two spans lie in the combined span. Glue row maps and concatenate column tuples. Repetitions vanish by alternation. Terms containing a factor in the corresponding kernel belong to the combined kernel by associativity and graded commutation. Thus disjoint successful sets give a successful union.

## 4. Waiting for a success

Fix disjoint candidate sets of sizes $p,q$. Order $X$ without $x$. For the first set take the shortest successful prefix and for the second take the shortest successful reversed suffix. Give failure length $|X|$. For a monotone predicate, the waiting length counts exactly the unsuccessful positions for inserting $x$.

Move the reversed chosen suffix to the front, reversing the whole word on failure. This permutes the orders. On the reversed word keep the first successful prefix and reverse its remaining tail. This last operation is an involution since the first successful prefix stays fixed. When no prefix succeeds it fixes the reversed word. This is the row-order version of the argument in Riordan and Scott, Theorem 7, Case 2.

If the lengths sum to less than $|X|$, both chosen blocks exist and are disjoint. Their union is an initial segment of that length after the move. Otherwise their sum already bounds the combined waiting length. Sum over orders, then insert $x$ at every possible position.

Average over all ordered disjoint pairs. For each left set there are $\binom{n-p}q$ right sets. For each right set there are $\binom{n-q}p$ left sets. Every union has $\binom{p+q}p$ decompositions. The three marginals are uniform, so the combined loss summed over orders is at most the sum of the two component totals.

## 5. Adding a root

**New column.** For each fixed column and row order, reveal the rows in sequence. The new piece's loss decreases from at most one to at least zero. When an adjacent row appears, the new loss after the step is at most the child loss just before it, because the row-rooted child can be attached at that row. Sum the drops. The extra cost is at most one per column per order, exactly the allowance for the new nonroot row.

**New row.** Fix the row $x$ and its predecessor set. Write $j=1+p\le n$ for the new exterior degree. Use any $K$ neighbours as a basis. Let $W$ be the new row piece's unmarked space of degree $j$, independent of the marked neighbour. For basis index $i$ let $U_i$ be the child space already marked by that neighbour. Attaching the child puts $U_i$ inside $W$, and wedging again with the same vector kills it.

Write $H_i$ for this wedge kernel in degree $j$. Every pivot of $W\cap H_i$ is a pivot of $W$ containing $i$. Each pivot can contribute to at most $j$ such counts. Thus
$$
\sum_i \dim U_i\le\sum_i\dim(W\cap H_i)\le j\dim W,
\qquad
\sum_i\dim(v_i\wedge W)\ge (K-j)\dim W.
$$
The second inequality uses rank–nullity. Since $j\binom n j=(K-j)\binom n{j-1}$, the sum of new losses is at most the sum of child losses. This holds on every $K$-subset, hence on the full neighbourhood. To see this, induct on its size, removing a minimum difference of new minus child loss. By induction the remaining neighbours have nonpositive total difference. If the removed minimum were positive, all remaining differences would be positive, contradicting that bound since at least $K$ neighbours remain. No additive term is needed.

## 6. Completion and sharpness

Every edge of a tree is a bridge. Cutting one at the root leaves two smaller connected pieces joined by this edge alone. Add a new root to the child piece and glue at the original root. The two operations give precisely the bound claimed in Section 2. The nonroot column counts in each recursive call are at most the count in the parent.

For the remainder from Section 1, $m=a-1$ and $p\le b-1$. If all marked spaces were zero, each incidence would contribute one per order, contradicting the strict edge hypothesis. A nonzero marked space at an incidence $xy$ gives a copy with its root at $y$ and all its rows among the predecessors of $x$. Thus $x$ is an unused row adjacent to the root image, as required.

For Liu's question, column degrees at least two give $2b\le a+b-1$ by counting edges. Hence $b\le a-1\le 2a-1$. Finally the complete relation on $a$ rows and $b-1$ columns has $a(b-1)>(a-1)(b-1)$ pairs for $b\ge2$, yet cannot receive an injection of $b$ columns.
