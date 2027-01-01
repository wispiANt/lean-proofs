# Bounded critical subgraphs one color down

**Theorem** (`NR.nesetril_rodl`, with witnesses in `NR.examples`). For every integer $k\ge5$ there is a number $M_k$ such that for every order threshold $N$ some finite simple 4-connected $k$-critical graph of order at least $N$ has all its $(k-1)$-critical subgraphs of order at most $M_k$.

Write $p=k-2$, $q=p+1$, $d=10q^2$. The proof takes
$$
 M_k=\big[q+(d+1)(3+2p)\big]p^q.
$$
The constant is independent of the threshold. Taking the requested smaller graph size to be $M_k+1$ answers the [question](README.md) negatively in this range.

## Meaning of criticality

In `Critical.lean`, `Critical G k` requires a $k$-coloring, no $(k-1)$-coloring and a $(k-1)$-coloring of every proper subgraph. A subgraph has its own vertex set and any subset of the available edges there. We test it as a graph on its actual vertices. `FourConnected` requires at least five vertices and connectivity of the induced complement of every set of at most three vertices.

For a nonempty graph without isolates, `critical_of_edges` reduces the proof to obstructing $q$ colors and producing, for each edge, a $q$-coloring with conflicts allowed only on that unordered edge. Every proper subgraph omits an edge, since retaining every edge retains both endpoints and hence every vertex. Use the corresponding coloring on the subgraph. For the host, recolor one endpoint with one additional color.

## The graph

In `Chain.lean`, take $r>0$ steps indexed from zero. Step $i$ has distinct anchors $a_i,b_i$ with $a_i=b_{i+1}$ on successive steps. We specify the sequence below. The $q$ anchors form a clique. Each step has three terminals $x_i,z_i,y_i$ and two disjoint private cliques of size $p$. The type `X` distinguishes anchors from step-position pairs, and positions distinguish terminals from side-index pairs. Thus even repeated anchor pairs have fresh vertices.

The edge constructors `E` and their symmetric closure `graph` give the following remaining edges.

* Join each terminal to every anchor except its two primary anchors. Also join $x_0$ to $b_0$, $y_{r-1}$ to $a_{r-1}$ and $y_i$ to $x_{i+1}$ whenever defined.
* A half has boundary $(a,b;s,t)$. Use $(a_i,b_i;x_i,z_i)$ on the left and $(b_i,a_i;y_i,z_i)$ on the right. In its private clique distinguish $v,w$ and call all other vertices ordinary, with one designated $u$ available since $p\ge3$. The two contacts (`fst`, `snd`) are $(s,t)$ at $v$, $(s,b)$ at $w$, and $(a,b)$ at every ordinary vertex.

Every constructor has unequal endpoints. Adjacency is a proposition and has no multiplicities. In a subgraph, `mask` records exactly the retained private edges and contacts. `Fits` expresses their coloring constraints. Given the anchor and terminal assignments, `Legal` checks their edges and requires an extension for each half. `assemble` chooses these extensions independently and uses `paint` to combine them. Each edge constructor is checked in either orientation.

## With q colors

In `Critical.lean`, give the boundary colors $A,B,S,T$. Each full clique list excludes the colors of its two contacts. By `hall_failure`, failure of an injective assignment forces all lists to be identical of size $p-1$. Indeed a deficient nonempty subfamily has union at least $p-1$ by any one list. It must therefore contain all $p$ lists, and all attain that union.

In `high_extend` the ordinary list then forces $A\ne B$. At $w$ the omission of $A$ forces $S=A$, and at $v$ the omission of $B$ forces $T=B$. Conversely `blocked` counts the $p$ distinct colors needed outside $\{A,B\}$ in that case, where only $p-1$ exist. For `deleted_half` pick a site incident to the missing edge. Bijection assigns the other $p-1$ sites the colors outside $\{A,B\}$. Copy the other endpoint's color for a missing internal edge, or give the chosen site $A$ for a missing first contact and $B$ for a missing second contact. These assignments also work with further deletions.

In `Chain.bad` a putative coloring makes the anchor map bijective. Name each color by its anchor. The only terminal choices are first $a_i$ and second $b_i$. The left half excludes first at $x_i$ followed by second at $z_i$. The reversed right half excludes second at $y_i$ together with first at $z_i$. A link excludes first followed by second by the shared anchor. Induction from the initial restriction forces first at every right terminal, contradicting the final restriction.

## All single-edge deletions

The ranks of $x_i,z_i,y_i$ are $6i+2,6i+4,6i+6$. In `switch` use distinct anchor colors, first choices before a threshold, second choices after it and a specified color at equality. Constant choices on a link differ by the two successive distinct-anchor conditions. An intact half extends unless the forbidden transition occurs, in which case the proof requires a missing private edge or contact. The following choices discharge the conditions in `odd_switch`, `broken` and `omitted`.

* For a missing initial or final restriction use threshold $1$ or $6r+1$, respectively.
* For a missing link after step $i$ use $6i+7$. For a missing internal edge or contact of a left or right half use $6i+3$ or $6i+5$, respectively. The switch occurs only across the damaged constraint.
* For a missing ordinary terminal-anchor edge set the threshold to that terminal's rank and use that anchor's color there. It differs from both primary colors, so neither incident half can be blocked there. An adjacent link sees the previous first or next second color, one of the two primary colors. Any end restriction also holds.

For a missing anchor edge $xy$, `merged` maps $x$ to $y$ and leaves all other anchors fixed. Use spare color $x$ at every left and middle terminal and the last right terminal. At any earlier right terminal choose the image of $a_i$ if it lies outside the merged pair before mapping, otherwise the image of $b_i$. In the latter case any other preimage of that color can only be the other primary anchor. Thus ordinary contacts hold, links have distinct colors and both ends are legal. The spare middle color differs from every anchor image, so `high_extend` applies.

Every anchor has a clique neighbor, every terminal has an ordinary anchor neighbor, and every private vertex has a first contact (`neighbor`). In `critical` remove both orientations of the selected edge, apply `omitted` in its generating orientation and invoke the criticality criterion.

## Surviving three deletions

In `Connect.lean` some anchor survives since $q\ge4$. Fix it as root. A vertex satisfies the predicate used in `connected` if it is reachable whenever it survives. All anchors satisfy it. An adjacent surviving vertex with the property passes it to its neighbor. Hence a failed route to a vertex with the property must lose an intermediate vertex or its destination (`loss`, `path`). Four distinct losses contradict the budget (`four`).

For `terminals`, take two distinct ordinary anchor neighbors. An outer terminal has two more routes, via $v,u$ to its first anchor and via $w$ to its second. A middle terminal goes via $v,u$ in each half to the respective first anchors. The four routes share only their start.

For `privateReach`, take both direct contacts. From $v$ add routes via $u$ to $a$ and via $w$ to $b$. From $w$ add routes via $u$ to $a$ and via $v$ to $t$. From any ordinary site add routes via $w$ to $s$ and via $v$ to $t$. These again require four distinct losses to fail. Every surviving vertex therefore reaches the root. The injection of steps into middle terminals gives order at least $r$ (`order`), so $r\ge5$ suffices.

## With p colors and arbitrary deletions

In `reset_middle` suppose both anchors of a half have color $h$. Given any extension on its retained edges, we can prescribe any middle color different from $h$, keeping the outer color fixed.

* If the outer color is $h$, first pick a color avoiding $h$ and the current color at $v$ (`third`). Swapping that color with the requested color on the private clique preserves every fixed contact and gives the required inequality at $v$.
* Otherwise even the full half works. Give $v$ color $h$ and $w$ a color avoiding $h$ and the outer color. Starting with a bijection, two swaps implement these choices and leave the other colors for ordinary sites.

Let $H$ be a $q$-critical subgraph. For each vertex delete it and take a $p$-coloring, padding missing vertices arbitrarily over the host (`away_exists`). Only edges of $H$ avoiding the omission must be proper. Suppose two omissions lie in steps $l<j$ with identical anchor maps. Assume an intermediate step $i$ has equal primary colors $h$. Write $f$ for the coloring missing the earlier vertex and $g$ for the one missing the later vertex.

In `Bound.lean`, `splice` takes $g$ before $i$ and on its left terminal, and $f$ after $i$ and on its right terminal. Each link uses only one coloring. At the middle take its $g$ color if different from $h$, otherwise its $f$ color. This preserves all retained anchor contacts. Either the chosen color differs from $h$ or both already agree. The two halves have extensions from their respective sides by `localFit`. Impose the chosen color using the reset lemma when needed. All remaining halves keep the extension from their side. Assembly gives a $p$-coloring of $H$, impossible.

## Counting and choosing the walk

Assume `Covers d`, meaning that between step indices differing by more than $d$ every ordered pair of distinct anchors occurs strictly inside. In `bounded`, label each anchor separately and each other vertex by its position and step modulo $d+1$. Record also the entire padded anchor map of its deletion coloring. Distinct vertices with equal records must have different steps at distance at least $d+1$ by division with remainder. Two of the $q$ anchors agree by pigeonhole. Coverage provides the required intermediate step and splicing contradicts criticality. Thus the records are injective (`bound_of_splicing`). There are $q+(d+1)(3+2p)$ labels and $p^q$ maps, giving the stated bound.

For `point` enumerate all $q^2$ ordered pairs cyclically by a finite equivalence. For pair $(a,b)$ take $c=b$ if distinct and otherwise choose $c\ne a$. Write $o(x,y)$ for a color avoiding both. Each five-step excursion reads
$$
 0,\ o(0,a),\ a,\ c,\ o(c,0),\ 0.
$$
Consecutive entries differ, including across excursions (`consecutive`). Step $i$ takes its end as $a_i$ and its start as $b_i$ (`make`). For desired distinct primary anchors $(a,b)$ use pair $(b,a)$ in the next period after the period containing $l$. If its enumeration index is $t$ and $Q=\lfloor\lfloor l/5\rfloor/q^2\rfloor$, the step is $5(q^2(Q+1)+t)+2$. This lies strictly after $l$ and before any $j>l+10q^2$ (`coverage`). Only the prefix up to the requested length is needed.

Finally `Solution.lean` takes $r=N+5$, applies the order, connectivity, criticality and bound theorems, and packages the same $M_k$ for all $N$.
