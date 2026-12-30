# A support exchange at length eight

We answer the suggestion in [Eberhard, Kahn, Narayanan and Spirkl, §4, p. 5](https://arxiv.org/pdf/1909.11578v4#page=5) on the reading that it concerns every largest family. Fix an alphabet of size $k\ge3$ and put $q=k-1$. Identify the eight positions with residues modulo eight.

Call a family **admissible** if every two words agree somewhere and the coordinate permutations preserving the family act transitively on positions. A largest family has maximum cardinality among all admissible families. The **exact $a$-support** of a word is the set of positions where it equals $a$.

Let $U$ be a family of sets of positions. Require every two members of $U$ to intersect, including each member with itself, and the permutations preserving $U$ to act transitively on positions. Its **one-letter lift** at $a$ consists of all words whose exact $a$-support contains some member of $U$. These lifts are precisely the set-intersecting families of the paper.

The key is to match an upper bound for all one-letter lifts with the size of a family that cannot be a lift.

## 1. The group on the positions

Let $U$ be a symmetric intersecting family of sets generating a lift with letter $a$. Let $G$ be its group of coordinate automorphisms and $P$ a Sylow 2-subgroup. For any position $i$ the point stabilizer $G_i$ has index eight. Since $P\cap G_i$ lies in $G_i$,

$$8\mid [G:P\cap G_i]=[G:P][P:P\cap G_i].$$

The first factor is odd. The second is the size of the orbit of $i$ under $P$, at most eight, hence exactly eight. Thus $P$ is transitive. Its nontrivial center contains an element $z$ of order two by Cauchy's theorem. If $z$ fixed a point, centrality and transitivity would make it fix every point, contrary to faithfulness. Its cycles are four pairs. Conjugating by a relabelling sends $z$ to addition by four since the cycle types coincide.

## 2. Which supports can occur?

Suppose $t$ is stable under $z$, has size at most four and meets every $P$-translate of itself. For any $g\in P$, every point of $t\cap gt$ brings its distinct partner with it, so the overlap is at least two. But its average over $P$ is $|t|^2/8$. Indeed, for each point the number of group elements sending it into $t$ is the same by transitivity, and the eight counts sum to $|P||t|$. Summing over the points in $t$ gives the average. For $|t|<4$ it is below two. For $|t|=4$ it equals two but the identity gives four. Both cases are impossible.

Each exact $a$-support $s$ of a word of the lift contains a generator. It therefore meets every translate of itself since the generators intersect and $P$ preserves them. The set $s\cap zs$ contains a pair and $s\cup zs$ is stable and meets every translate. Hence

$$2|s|=|s\cap zs|+|s\cup zs|\ge 2+5.$$

In particular $|s|\ge4$. At size four the intersection with $zs$ has size at least two and less than four. In the relabelled coordinates, Lean filters all four-subsets by this condition on the subset or its complement. The kernel computes 48 survivors.

**Alternative argument (not formalized)**

Among the $\binom84=70$ four-subsets, $2^4=16$ choose one position from each pair $\{i,i+4\}$, and $\binom42=6$ consist of two whole pairs. These have overlap zero and four respectively, as do their complements. Every other four-subset and its complement each contain exactly one whole pair, giving overlap two. Hence $70-16-6=48$ survive.

The actual four-supports and their complements form disjoint collections because any two supports contain intersecting generators. Both collections fit in the 48, so there are at most 24 four-supports.

## 3. Counting words

For exact support $s$, every position outside it has $q$ choices. If a second, different letter is prescribed on a disjoint set $t$, only the positions outside $s\cup t$ have these choices. Lean counts the product of the coordinate sets, then partitions the lift by exact support. The four-support limit and all subsets of sizes five through eight give the bound

$$L=24q^4+56q^3+28q^2+8q+1.$$

This argument only uses containment of generators. It applies whether or not $U$ is upward closed.

## 4. Constructing the exchange

Start with all words having the following exact $a$-supports. Take all translates of $\{0,1,2,4\}$, $\{0,1,3,4\}$ and $\{0,1,3,5\}$ as four-supports and all larger supports. Write $D_i=\{0,1,3\}+i$ and $E_i=\{2,6\}+i$. Delete the exact supports $D_i^c$. Add words with exact support $D_i$ and a second fixed letter $b\ne a$ on $E_i$.

The finite tests range over all eight shifts and the displayed finite collections. They verify 24 distinct mutually intersecting four-supports, each meeting every $D_i$, and eight different triples with eight different complements. Each $D_i$ is disjoint from $E_i$, with union of size five. The deleted supports therefore cost $8q^3$ and the new words contribute $8q^3$. The new fibres are disjoint by distinct exact supports, and their rank separates them from the retained words. Thus the resulting size is $L$.

## 5. Agreement and transitivity

Retained supports intersect by the four-set test or because their sizes sum to more than eight. A retained support of size at least five disjoint from $D_i$ would have to equal its deleted complement. The four-set test handles the other retained supports. For any two shifts the kernel checks that their triples intersect or their prescribed second-letter sets intersect. In particular the disjoint triples at offset four have identical second-letter sets. Every pair of words thus agrees.

Translation sends a shifted set to the shift by the sum and commutes with complements. Both retained and added words are consequently closed under cyclic translation. Precomposing by the inverse translation moves supports forward. The reverse translation gives the membership biconditional, and the shifts act transitively.

## 6. Failure of a lift and the maximum

The constant $a$ word remains. Any putative generating family must supply a nonempty generator for it, since a generator intersects itself. So the distinguished letter must be $a$. Consider the word with $a$ on $D_0$ and $b$ everywhere else. It belongs. Change just position 2 to a third letter $c$. Membership in a lift with letter $a$ could not change. Yet the new word has support of size three, so it is not retained, and only shift zero could supply that support. The required $b$ at position 2 is missing. This is the contradiction that uses $k\ge3$.

Choose a largest admissible family by finiteness. If it is a lift, its size is at most $L$, so the exchanged family is also largest. Otherwise the chosen family itself suffices. This proves the length-eight theorem without assuming optimality of the exchange. Setting $k=3$ contradicts the universal assertion.
