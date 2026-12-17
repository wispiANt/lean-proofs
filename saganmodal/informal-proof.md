# Modal chains for bounded compositions

Fix positive caps $c_1,\ldots,c_k$. A vertex of length $i$ chooses an integer in $[1,c_j]$ at each position $1\le j\le i$. Length zero gives one vertex. Use right zero padding for comparison. Any strict comparison increases the sum, because at least one padded coordinate strictly increases. Thus comparable vertices one rank apart are a cover. In fact one can move toward any larger vertex by increasing a deficient existing part or, when all existing parts agree, appending 1.

Fix adjacent ranks $n,n+1$. We will match every vertex of the smaller rank along covers. We use rational masses. To check the resulting flows in Lean we test them against functions $f,g$ into $[0,1]$ with $f(x)\le g(y)$ along every allowed edge. A mass $w$ sent from $x$ to $y$ contributes $wf(x)\le wg(y)$. This lets us sum the flow inequalities without storing a matrix indexed by all pairs of lists.

## Transport within a fixed length

The full-length lists form a product of chains. Write $a(j)$ for its rank counts, extended by zero to all integers. We need

$$a(i)a(j+1)\le a(i+1)a(j)\qquad(i\le j).$$

The point at rank zero has this property. Adding a factor of height $h$ replaces $a(n)$ by $\sum_{r=1}^h a(n-r)$. To see preservation, put $A_r=a(j-r)$ and $B_r=a(j+1-r)$ for $r\ge1$. Then $B_r A_s\le A_r B_s$ for $r<s$. For prefix sums $U_p=\sum_{r\le p} A_r$ and $V_p=\sum_{r\le p} B_r$, summing over $r\le p<s\le q$ gives $V_p U_q\le U_p V_q$. Hence the first $h$ entries have a B-to-A ratio at most that of the first $j-i+h$ entries. Removing the first $j-i$ entries from the latter can only increase its ratio. This gives the desired inequality between windows. Use cross products throughout. If the longest A-total is zero, both A-windows vanish. This is `winLC`.

For a product ending in cap $h$, take $a$ from its prefix. Group the adjacent ranks by last part $r$. Source sizes are $A_r=a(n-r)$ and target capacities are $B_r=a(n+1-r)$ except that $B_1$ is multiplied by $\theta\in[0,1]$. Write $S,T$ for the two totals and $U_p,V_p$ for the respective prefix sums through $p$, starting at zero.

Send the following masses in units scaled by $ST$.

* From $p$ to $p+1$ send $U_p T-V_p S$. This is nonnegative by the cut inequality above, which still holds when the first target weight decreases. At $p=h$ it vanishes.
* From $p$ to $p$ send $V_p S-U_{p-1}T$. Using $V_p=\theta a(n)+U_{p-1}$, this equals $\theta a(n)(S-U_{p-1})+U_{p-1}A_h\ge0$.

Adding outgoing and incoming terms gives $A_p T$ and $B_p S$ respectively. Across slices copy the prefix. Within a slice use the induction hypothesis on the prefix with unchanged target weights. Each transfer uses uniform distributions on the relevant prefix ranks. Positive mass needs both endpoints, which follows from the marginals. Equivalently, multiply each transfer by the source and target test averages. Summing gives $T\sum f\le S\sum g$ with the reduced weight on the first target slice. Empty slices carry zero mass. The point product starts the induction. See `transport`, `internal` and `uniform`.

## Passing unused capacity to the next length

Let $A_i,B_i$ now count the two ranks at length $i$. At length zero $B_0=0$ and we leave $d_0=A_0$ unused. Append 1 to every unused fraction from length $i-1$. This fills the same fraction of every target ending in 1, since deleting that 1 is a bijection to the preceding sources. The remaining capacity is $R_i=B_i-d_{i-1}$. Scale the internal flow to transfer $\min(A_i,R_i)$, taking zero when either total is zero. The uniformly unused mass is

$$d_i=\max(0,A_i-R_i).$$

The length-$i$ product has doubled center $s_i=\sum_{j\le i}(c_j+1)$. Counts at $u\le v$ are ordered increasingly when $u+v\le s_i$ and decreasingly when $u+v\ge s_i$. For the window induction pair the term at $u-h$ with that at $v-1$ and apply the shorter window assertion to $u,v-1$ when $u<v$. This proves both directions starting at a point. Since the centers increase, positive differences $A_i-B_i$ precede negative ones. Thus $d_k=\max(0,\sum_i(A_i-B_i))$.

In `layers`, after each length the total source test minus the total target test is bounded above by the unused fraction times the current source test sum. The next append step absorbs that term, and `scaleFlow` bounds the new remainder. Consequently for rank sizes $A,B$ the full test difference is at most $\max(0,A-B)$.

If $A\le B$, test with a source subset and its upper neighborhood. If $A\ge B$, use the complements of the lower neighborhood and the target subset. Each time the subset has at least as many neighbors as elements. Hall’s theorem gives the required injection, including in a tie.

## One common rank

By [Sagan, Theorem 3.3, p. 6](https://arxiv.org/pdf/0707.1052v1#page=6), removing the first part gives the tail counts $u$ in a sliding sum with an extra point at zero. We give the unimodality argument. Ranks zero and one both have size one for nonempty caps. With first cap $h$, the difference from $n$ to $n+1$ for $n>0$ is $u(n)-u(n-h)$. Before a tail mode both arguments are on the increasing side. Once both are on the decreasing side the difference stays nonpositive. While they straddle the mode the difference is nonincreasing. Thus after any strict drop there can be no rise. The empty cap gives the point base case.

Choose a mode $m$. Use upward injections below it and downward injections above it. Label each vertex by the rank-$m$ endpoint reached by following its injections. Each rank maps injectively to rank $m$. Equal labels therefore give one vertex at most at each rank and all intervening cover steps toward the same endpoint. These fibers give the required partition. Taking all caps equal proves the rectangle assertion.
