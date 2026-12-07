# Five-edge rainbow paths in the five-dimensional cube

**Theorem.** A subgraph of the five-dimensional cube $Q_5$ that admits a proper edge colouring with no rainbow path of five edges has at most 64 edges. This bound is sharp. In fact, if the subgraph contains a vertex of degree five, it has at most 60 edges.

A proper edge colouring gives distinct colours to edges sharing a vertex; the palette need not be finite or fixed in advance. A path has distinct vertices and is rainbow if all its edges have distinct colours.

This is the five-edge path case in dimension five of Conjecture 2 of Crawford, King and Spiro, [*Rainbow Erdős–Sós Conjectures*](https://arxiv.org/abs/2502.00135). Their conjecture predicts that a $k$-edge tree has the same relative rainbow extremal number in $Q_n$ as the $k$-edge star. Adeogun, Hawranick, Ju and Zhan, [*On a Rainbow Extremal Number in the Hypercube*](https://www.ias.edu/sites/default/files/Adeogun_Hawranick_Ju_Zhan.pdf#page=24) (IAS/PCMI, July 2025, pp. 24–25), state the path conjecture $\operatorname{ex}^*(Q_n,P_{n+1})=(n-1)2^{n-1}$, where $P_{n+1}$ has $n+1$ vertices, and report it verified for $n=3,4$. We found no earlier proof of the 64-edge upper bound in dimension five; this is not a claim of priority.

## The full-degree case

Fix a properly coloured subgraph $H$ without a rainbow five-edge path. Include any omitted vertices as isolates. Suppose $H$ has a vertex $v$ of degree five. Represent cube vertices as subsets of $[5]=\{1,2,3,4,5\}$, where cube edges add or remove one element. Translating by symmetric difference with $v$, we may take $v=\varnothing$. Write $L_j$ for the layer of $j$-element sets. All five edges from $v$ to $L_1$ are present and have distinct colours.

**Root extension.** A rainbow four-edge path starting at $v$ must meet a second vertex of $L_1$. Otherwise, one of the five root colours is unused on the path, and its singleton endpoint is different from the first singleton. Prepending that root edge produces a simple rainbow five-edge path, a contradiction.

Let $X=\{x\in L_3:d_H(x)\ge4\}$. In every present three-edge geodesic $v,\{i\},z,x$ with $x\in X$, the first and third edge colours agree. Indeed, if the geodesic were rainbow, properness and $d_H(x)\ge4$ would give a fourth edge at $x$ with a colour not yet used. Its other endpoint belongs to $L_2$ or $L_4$ and is not $z$, since $xz$ already has a used colour. Thus appending the edge gives a rainbow four-edge path with only one singleton, contrary to root extension. Adjacent colours are distinct, so the only possible repeat in the geodesic is between the first and third edges.

For $z\in L_2$ let $t_z$ count its present edges to $L_1$ and $h_z$ count its present edges to $X$.

| $t_z$ | Upper bound on $h_z$ | Reason |
|---:|---:|---|
| 0 | 3 | A pair has only three cube neighbours in $L_3$. |
| 1 | 1 | Every counted edge must match the colour of the root edge to the unique present parent singleton. Properness permits this colour at most once at $z$. |
| 2 | 0 | A counted edge would have to match both root-edge colours to the two parent singletons, which are distinct. |

Let $A=\sum_{z\in L_2}(2-t_z)$ count the missing edges between $L_1$ and $L_2$, and let $I=\sum_{z\in L_2}h_z$ count the present edges from $L_2$ to $X$. In each row of the table $2h_z\le3(2-t_z)$, so

$$
2I\le3A. \tag{1}
$$

For $x\in X$, let $b_x$ count its present edges to $L_2$. A triple has at most two neighbours in $L_4$ and at most three in $L_2$, giving

$$
3(d_H(x)-3)\le3(b_x-1)\le2b_x.
$$

For $x\in L_3\setminus X$ the excess $d_H(x)-3$ is nonpositive. As there are ten triples and $\sum_{x\in X} b_x=I$, summation and (1) give

$$
\sum_{x\in L_3}d_H(x)\le30+\frac{2I}{3}\le30+A. \tag{2}
$$

The ten triples are incident with 50 distinct cube edges, since no cube edge joins vertices in the same layer. By (2) at least $20-A$ of these are missing. None is an edge between $L_1$ and $L_2$, so with those $A$ missing edges counted as well, at least 20 edges are missing. The whole cube has $32\cdot5/2=80$ edges; therefore $H$ has at most 60 edges in this case.

## The general bound and sharpness

If no vertex has degree five, then every degree is at most four, so the degree sum gives $|E(H)|\le32\cdot4/2=64$. The matching lower bound is the four-coordinate case of Crawford, King and Spiro's Proposition 1(2), using the coordinate matchings described in §3.2. Conversely, keep the edges in any four coordinate directions and assign each direction its own colour. Each direction contributes 16 edges, and the colouring is proper because a vertex meets at most one edge in a given direction. There are only four colours, so there is no rainbow five-edge path. This attains 64.
