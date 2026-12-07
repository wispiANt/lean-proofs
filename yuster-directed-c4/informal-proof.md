# A counterexample to the k = 4 case of Yuster’s directed cycle conjecture

R. Yuster’s Conjecture 1.5 in [*Packing and covering a given directed graph in a directed graph*](https://arxiv.org/abs/2312.01901) (SIAM Journal on Discrete Mathematics 38, 2024) predicts that for fixed $k\ge3$ and every sufficiently large digraph $D$, the minimum size of an arc cover of the directed $k$-cycles is at most $k/2$ times their maximum arc-disjoint packing size. We disprove the case $k=4$. We found no earlier disproof of this case; we make no claim of priority.

A directed 4-cycle has four distinct vertices. Write $\nu_4$ for the largest size of an arc-disjoint family of directed 4-cycles and $\tau_4$ for the smallest size of a set of arcs that meets every directed 4-cycle. Both orientations of an arc may be present, but there are no loops or parallel arcs in the same direction.

**Theorem.** There is a digraph on $N=2^{40}5^{72}$ vertices with
$$
\nu_4\le U=1099582152775N/4,
\qquad
\tau_4\ge 2U+\left\lceil\frac{326770591791365N}{945816454}\right\rceil>2U.
$$
These are bounds, not claims about the exact optimum values. The packing bound uses weights on arcs. The cover bound counts how many arcs can remain after deleting a cover, using the deleted closing arcs to account for certain retained paths and a mixing estimate for the rest.

## 1. Construction

Take an abstract finite field $F=\mathrm{GF}(5^6)$; no specific modulus or field arithmetic implementation is needed. Let $q=15625$ and let $\ell:F\to\mathbb F_5$ be linear over the prime field with $\ell(1)=1$. To construct it, extend $1$ to a prime-field basis and take the coordinate at $1$. Set $B=\ell^{-1}(1)$, of size $b=5^5=3125$: the other five coordinates are arbitrary. Fix an enumeration of $F^\times$, take the first $t=5208$ parameters as H and the next $2t$ as M. This uses $3t=15624=q-1$ parameters. The construction works for any such choices.

Write $X=F^{12}$, $n=|X|=q^{12}$, $s=2^{40}$, and $[s]=\{0,\ldots,s-1\}$. The vertex set is $X\times[s]$. A *cluster* fixes the base $x\in X$; a *layer* fixes the second coordinate. Write $v(a,c)=c(a,a^2,\ldots,a^{12})$. The outgoing arcs from $(x,j)$ are:

| Kind | Head | Allowed labels |
|---|---|---|
| L | $(x,k)$ | $k\ne j$ |
| M or H | $(x+v(a,c),j)$ | $a$ of the named type, $c\in B$ |
| Z2 | $(x-v(a,c)-v(a',c'),k)$ | two distinct parameters, at least one H; both scalars in $B$; $k\ne j$ |
| Z3 | $(x-v(a,c)-v(a',c')-v(a'',c''),j)$ | three distinct parameters, any types; all scalars in $B$ |

Treat closure labels as unordered sets of parameter–scalar pairs. Call L, M, H the positive arc kinds. Write $a_0=s-1$, $h=tb=16275000$, $m=2tb=32550000$.

**Label and degree facts.** For $r\le12$ distinct nonzero parameters $a_1,\dots,a_r$, the first $r$ coordinates of the columns $v(a_i,1)$ have determinant $\prod_i a_i\prod_{i<j}(a_j-a_i)\ne0$: factor $a_i$ from column $i$ and apply the Vandermonde formula. Thus those columns are independent. A nonempty sum of at most three generators with distinct parameters is nonzero since all its coefficients belong to $B$ and are nonzero. If two such positive sums agree, compare coefficients on the union of their supports (size at most six). A parameter cannot be present on only one side; where present on both, the scalars agree. If one positive sum equals the negative of another, their sum is zero but applying $\ell$ to the coefficient at any parameter in the union gives $1$ or $2$, a contradiction. Consequently all inter-cluster displacements are nonzero; labels are unique within each kind, and the five kinds are disjoint (L has zero displacement, and the two negative lengths have different support sizes). L has no loops because $k\ne j$. The ordered endpoint relation therefore gives a simple digraph. In each layer, M and H have both indegree and outdegree $m$ and $h$, respectively: for each label there is one head from a prescribed tail and one tail into a prescribed head, by addition and subtraction of its displacement; label uniqueness prevents duplicates. The exact positive count is $N(a_0+m+h)$, where $N=ns$. We do not need the total number of Z arcs.

## 2. Packing upper bound

Give L, M, H, Z2, Z3 weights $3/12,4/12,5/12,0,0$. In a closed walk of four arcs, expand the net base displacement using their labels, with positive signs for M/H and negative signs for Z2/Z3. L adds nothing. At most twelve distinct parameters occur. The net displacement is zero, so independence forces the signed aggregate coefficient at each parameter to vanish. Applying $\ell$ gives its signed occurrence count modulo five. No step uses a given parameter twice, so that integer count is in $[-4,4]$; the only multiple of five in that interval is zero.

In particular the number of M/H steps equals $2\#\mathrm{Z2}+3\#\mathrm{Z3}$, and the H occurrences on the forward and closing steps balance separately. With no closing step, all four arcs are L. With two or more closing steps, there would have to be at least four forward steps and at most two, impossible. With one Z2 there are two forward steps, including at least one H, and one L. With one Z3 there are three forward steps. The weight sums in these cases are $4(3/12)=1$, at least $(4+5+3)/12=1$, and at least $3(4/12)=1$, respectively. In particular this holds on every directed 4-cycle. Summing over any arc-disjoint family uses each arc weight at most once, giving

$$\nu_4\le U=N(3a_0+4m+5h)/12,\qquad 2U/N=a_0/2+13m/12.$$

## 3. Mixing in a layer

For a kind $J\in\{M,H\}$ let $d_J$ be its degree and $A_J$ its parameter set. Let $P,Q\subseteq X$ have fractions $p=|P|/n$, $r=|Q|/n$. Count directed arcs from $P$ to $Q$ in one original layer, without requiring the sets to be disjoint. We prove

$$|e_J(P,Q)-nd_Jpr|\le n\lambda\sqrt{p(1-p)r(1-r)}\le n\lambda/4.$$

Fix $\omega=\exp(2\pi i/5)$ and write $\chi_y(x)=\omega^{\ell(\sum_i y_i x_i)}$ for $x,y\in X$. These are additive characters: $\chi_y(x+z)=\chi_y(x)\chi_y(z)$ because the exponents add modulo five. If $y\ne0$, choose an index $i$ with $y_i\ne0$ and take $z$ supported there with $z_i=1/y_i$. Then $\chi_y(z)=\omega\ne1$. Translation by $z$ permutes $X$; the sum of $\chi_y$ over $X$ equals itself times $\omega$ and hence is zero. For $y\ne y'$ the inner product of the corresponding characters is the sum of the nontrivial character $\chi_{y'-y}$ (using $\langle f,g\rangle=\sum_x\overline{f(x)}g(x)$). For $y=y'$ it is $n$. The $n$ orthogonal nonzero vectors form a basis of $\mathbb C^X$.

Define $T_Jg(x)=\sum_{a\in A_J,c\in B}g(x+v(a,c))$. The eigenvalue on $\chi_y$ is

$$\mu_y=\sum_{a\in A_J}\sum_{c\in B}\omega^{\ell(cf_y(a))},\qquad f_y(T)=\sum_{i=1}^{12}y_iT^i.$$

For $y=0$, $\mu_y=d_J$. To evaluate the inner sum for $z=f_y(a)$, note that $B=1+\ker\ell$. If $z\in\mathbb F_5$, then $\ell(cz)=z\ell(c)=z$, giving $b\omega^z$. Conversely, if the functional $w\mapsto\ell(wz)$ vanishes on $\ker\ell$, then writing $w=\ell(w)\cdot1+(w-\ell(w)\cdot1)$ gives $\ell(wz)=\ell(w)\ell(z)$ for all $w$. Thus $\ell(w(z-\ell(z)))=0$ for all $w$. If $z-\ell(z)\ne0$, take its inverse as $w$ to get $\ell(1)=1$, a contradiction. So, for $z\notin\mathbb F_5$, there is $w\in\ker\ell$ with $\ell(wz)\ne0$. Translation by $w$ permutes $B$ and multiplies the sum by $\omega^{\ell(wz)}\ne1$, proving cancellation. For $y\ne0$, $f_y$ is a nonconstant polynomial of degree at most twelve. For each of the five values $z\in\mathbb F_5$, the nonzero polynomial $f_y-z$ has at most twelve roots (each distinct root contributes a linear factor). At most 60 parameters in $A_J$ can contribute. Each contributes modulus $b$, so $|\mu_y|\le60b=\lambda$ by the triangle inequality.

For $g$ of sum zero, its coefficient on $\chi_0=1$ is zero. Orthogonality then gives $\|T_Jg\|^2\le\lambda^2\|g\|^2$ by summing squared moduli of coefficients times $n$. Put $f=1_P-p$, $g=1_Q-r$. Both have sum zero and $T_Jg$ also has sum zero, since $T_J$ multiplies the sum of any function by $d_J$. Expanding $e_J(P,Q)=\langle 1_P,T_J1_Q\rangle$ leaves $nd_Jpr+\langle f,T_Jg\rangle$, since $T_J1=d_J1$ and the cross terms vanish. Now $\|f\|^2=n[p(1-p)^2+(1-p)p^2]=np(1-p)$; likewise $\|g\|^2=nr(1-r)$. Cauchy–Schwarz and $p(1-p),r(1-r)\le1/4$ prove both inequalities.

## 4. Integral-cover lower bound

Fix any cover $D\subseteq E$, where $E$ is the arc set of the constructed graph; call the arcs outside it *retained*, so they contain no directed 4-cycle. Call a vertex *dead* if it has no retained outgoing L arc and *live* otherwise. Write $\beta$ for the fraction of all vertices that are dead, $R_L$ and $R_{MH}$ for retained counts of the indicated kinds, and $D_Z$ for the number of deleted Z2 and Z3 arcs together. For each live vertex $u$, choose once and for all the head $\rho(u)$ of a retained outgoing L arc. This defines a function on the live vertices; it changes the layer and preserves the base. All cardinalities below are finite. Subtractions in numerical inequalities are in the integers or reals, not truncated natural-number subtraction.

### Internal arcs

**Lemma 4.1 (one removal).** In a cluster of the retained graph, fix any nonempty subset $S$ of vertices. Let $v\in S$ minimize mutual degree in $S$, where vertices are mutually adjacent if both arcs between them are retained. Let $d$ be this minimum degree and $c$ the number of $w\in S\setminus\{v\}$ such that $v,w$ are both live and neither direction between them is retained. Then $d\le c+2$.

If $d<2$, use $c\ge0$. Otherwise choose a mutual neighbor $u\in S$ of $v$, and a mutual neighbor $w\in S$ of $u$ different from $v$; the latter exists since $u$ has at least two mutual neighbors. There are at least $d-2$ mutual neighbors $z\in S$ of $w$ other than $v,u$, and $z\ne w$ by looplessness. Each $v,u,w,z$ is a simple three-edge mutual path. If $z\to v$ is retained, use the path in that order to make a 4-cycle; if $v\to z$ is retained, use the reversed path to make one. So both arcs are absent. The endpoints $v,z$ are live by their outgoing mutual arcs along the path, and distinct choices of $z$ give distinct pairs counted by $c$. Thus $c\ge d-2$.

**Lemma 4.2 (one cluster).** If the cluster at $x$ has $d_x$ dead vertices and $r_x$ retained L arcs, then $r_x+\binom{d_x}{2}\le\binom{s}{2}+2s$.

Remove vertices one at a time in the order of Lemma 4.1, taking $S$ to be the vertices still present. Liveness is fixed in the original retained graph, not recomputed after removals. Each mutual pair contributes to $d$ at exactly the removal of its first endpoint. Each missing live–live pair contributes to $c$ at exactly the removal of its first endpoint. Let $p,a$ be the two respective totals; summation gives $p\le a+2s$. Every dead–dead pair is missing, since an arc between its endpoints would make its tail live. Those $\binom{d_x}{2}$ pairs are disjoint from the $a$ pairs. If $z$ counts all missing pairs, $z\ge a+\binom{d_x}{2}$. Each pair contributes one arc, plus one if mutual, minus one if missing, so $r_x=\binom{s}{2}+p-z$. Substitution gives the result.

**Lemma 4.3 (sum over clusters).** $R_L/N\le a_0/2-a_0\beta^2/2+5/2$.

Here $\sum_xd_x=N\beta$, and $\sum_x(d_x-s\beta)^2\ge0$ gives $\sum_xd_x^2\ge ns^2\beta^2$. Thus $\sum_x\binom{d_x}{2}\ge(ns^2\beta^2-N\beta)/2$. Sum Lemma 4.2 over $x$ and divide by $N$ to get $R_L/N\le a_0/2+2-s\beta^2/2+\beta/2$. This is $a_0/2-a_0\beta^2/2+2+(\beta-\beta^2)/2$; since $0\le\beta\le1$, the last term $(\beta-\beta^2)/2$ is at most $1/2$.

### Live classes and charging

**Lemma 4.4 (low-degree bucket and partition).** Fix a layer $j$. Let $E_j^\ell$ be the retained M/H arcs with both endpoints live in this layer. Compute both degrees using the whole $E_j^\ell$, before partitioning. Set $K=2b+1=6251$. Define $U_0$ by indegree $<K$, $U_2$ by indegree $\ge K$ and outdegree $<K$, and $U_1$ by both degrees $\ge K$, in each case among live vertices only. Let $A_j$ contain the arcs of $E_j^\ell$ with head in $U_0$ or tail in $U_2$. Then

$$|A_j|\le(K-1)(|U_0|+|U_2|)\le(K-1)n.$$

Indeed, sum indegrees over $U_0$ and outdegrees over $U_2$; this counts every arc in the union at least once, with each summand at most $K-1$. The classes are disjoint subsets of the layer. Outside $A_j$ the tail class is 0 or 1, the head class 1 or 2, leaving exactly the possible class pairs $(0,1),(0,2),(1,1),(1,2)$. Use three disjoint buckets for those arcs: $C_j$ for all $(1,1)$ arcs; $H_j$ for the H arcs of $(0,1),(1,2)$; and $F_j$ for the rest (M on the three strictly forward class pairs, H only on $(0,2)$). In particular $|E_j^\ell|=|A_j|+|C_j|+|H_j|+|F_j|$.

**Lemma 4.5 (parameter exclusions).** For any vertex of layer $j$, in either incidence direction in $E_j^\ell$, forbidding a set of $r$ parameters removes at most $rb$ arcs. In the original graph each forbidden parameter has exactly $b$ choices of scalar, each giving at most one arc in the specified direction by translation or its inverse. Restriction to $E_j^\ell$ can only decrease the count. Summing over parameters proves the inequality.

**Lemma 4.6 (Z3 witness lower bound).** Let $W_{3,j}$ be the set of ordered three-edge walks in $E_j^\ell$ with central arc in $C_j$ and pairwise distinct parameters on the three edges. Then

$$|W_{3,j}|\ge (K-b)(K-2b)|C_j|.$$

For a fixed central arc $u\to v$, the vertex $u$ has indegree at least $K$ and $v$ has outdegree at least $K$. Choose a predecessor arc ending at $u$ with parameter unequal to the central one (at least $K-b$ choices by Lemma 4.5). For each, choose a successor arc starting at $v$ avoiding both selected parameters (at least $K-2b$ choices). Endpoints need only be live, not in any particular class. The choices recover the walk uniquely, and walks produced for different central arcs are different by their second edge. These facts give the product bound.

**Lemma 4.7 (Z3 fibre bound).** Let $D_{3,j}$ be the deleted Z3 arcs in layer $j$. There is a map from $W_{3,j}$ into $D_{3,j}$ with each fibre of size at most six. Consequently $|W_{3,j}|\le6|D_{3,j}|$ and $|C_j|\le|D_{3,j}|$.

For a walk $u_0\to u_1\to u_2\to u_3$ in $W_{3,j}$, send it to $u_3\to u_0$. This is a Z3, because the three distinct-parameter generators sum to the negative of its displacement and all vertices have layer $j$. Any two base vertices of the walk differ, in their order of appearance, by a nonempty consecutive sum of at most three distinct-parameter generators. Section 1 shows such sums are nonzero, so the four vertices are distinct. The three forward arcs are retained; hence the Z3 must be deleted, or the four arcs would form a retained cycle.

Fix a deleted Z3 arc. Its head fixes $u_0$ and its displacement fixes a unique unordered triple of labels by §1. After choosing a first label (three cases), the second must be one of the two remaining labels, and the third must be the remaining one. In each of the $3\cdot2\cdot1$ cases the ordered walk is uniquely reconstructed by successive additions from $u_0$ in layer $j$. It contributes one witness only if all three reconstructed arcs are in $E_j^\ell$ and the second is in $C_j$; no other position is marked. The fibre therefore has size at most six. Summing fibre sizes gives the claimed upper bound, and Lemma 4.6 with $(K-b)(K-2b)\ge6$ gives the last inequality.

**Lemma 4.8 (Z2 witness lower bound).** Let $W_{2,j}$ consist of ordered two-edge walks $u_0\to u_1\to u_2$ in $E_j^\ell$ with distinct parameters and one marked position, 1 or 2. Require that the marked arc is in $H_j$, that it has classes $(0,1)$ if marked in position 1, and that it has classes $(1,2)$ if marked in position 2. Then $|W_{2,j}|\ge(K-b)|H_j|$.

For an H arc $u\to v$ with classes $(0,1)$, place it first and mark it. Its head $v$ has outdegree at least $K$ in $E_j^\ell$, so at least $K-b$ successors avoid the parameter of the marked arc. For an H arc $u\to v$ of classes $(1,2)$, place it second and mark it. Its tail $u$ has indegree at least $K$, so at least $K-b$ predecessors avoid the marked parameter. For a fixed marked arc the chosen neighbor arc is recovered from the other position. Witness sets for different marked arcs are disjoint as the walk and the mark specify the charged arc. In particular, if two positions in the same walk qualify, the two marked witnesses are counted separately.

**Lemma 4.9 (Z2 fibre bound).** Let $D_{2,j}$ be the deleted Z2 arcs whose **head** is in layer $j$. There is a map from $W_{2,j}$ into $D_{2,j}$ with each fibre of size at most four. Consequently $|W_{2,j}|\le4|D_{2,j}|$ and $|H_j|\le|D_{2,j}|$.

For a marked walk, append $u_2\to\rho(u_2)$ and send the witness to $\rho(u_2)\to u_0$. The marked arc is H, the two parameters differ, and the appended L arc changes layer, so the closing arc has kind Z2 by construction. The three base vertices of the walk are distinct by the nonzero-sum fact for one or two generators; $\rho(u_2)$ has a different layer from all three vertices and so is a fourth vertex. All three arcs of the extended path are retained, so its Z2 is deleted. The Z2 has head $u_0$ in layer $j$, regardless of the layer of its tail.

To bound the fibre, fix a deleted Z2 arc $e$ with head $u_0$. Its displacement from tail to head determines a unique unordered pair of labels $\{A,B\}$ by §1 (take the negative displacement). The head determines the entire starting vertex and its layer. There are four candidate cases:

| Order from the head of $e$ | Mark | Conditions for this candidate to count (in addition to both arcs being in $E_j^\ell$) |
|---|---|---|
| $A,B$ | 1 | $A$ is H and first arc has classes $(0,1)$ |
| $A,B$ | 2 | $B$ is H and second arc has classes $(1,2)$ |
| $B,A$ | 1 | $B$ is H and first arc has classes $(0,1)$ |
| $B,A$ | 2 | $A$ is H and second arc has classes $(1,2)$ |

For each row, starting from the head, the two ordered additions reconstruct $u_1,u_2$ uniquely in layer $j$. If the reconstructed endpoint is not live or its chosen $\rho(u_2)$ is not the tail of $e$, that row contributes zero; if the endpoints, arcs, classes and tail match, that row specifies just one marked walk. There is no additional choice of L arc: $\rho$ was fixed before counting. These four cases exhaust the fibre. Summation and Lemma 4.8 with $K-b\ge4$ now give the asserted inequalities.

**Lemma 4.10 (live-class charging total).** For each layer,

$$|E_j^\ell|\le(K-1)n+|D_{3,j}|+|D_{2,j}|+|F_j|,\qquad \sum_j(|D_{3,j}|+|D_{2,j}|)=D_Z.$$

The inequality is Lemma 4.4's disjoint bucket identity with the bounds of Lemmas 4.4, 4.7 and 4.9. For the sum, each Z3 stays in one layer, each Z2 has a unique head layer, and the kinds are disjoint. Thus arc credits never count the same deleted arc in different layers or in both charging arguments.

### Four cuts, dead incidence and averaging

**Lemma 4.11 (forward bucket).** Write $x,y,z$ for the fractions of all $n$ vertices of layer $j$ in $U_0,U_1,U_2$, respectively, and $\eta=1-x-y-z$ for its dead fraction. Then $|F_j|\le n[(2m/5)(1-\eta)+\lambda]$.

Every arc in $F_j$ belongs to one of three M cuts $U_0\to U_1$, $U_1\to U_2$, $U_0\to U_2$, or the H cut $U_0\to U_2$. Identify each class with its base set in this layer. Retained cut counts are at most the original cut counts. Apply §3 to each cut and sum: the total bound divided by $n$ is $m(xy+yz+xz)+hxz+4\lambda/4=m(xy+yz+3xz/2)+\lambda$. Write $w=1-\eta$, $v=x+z$; then $y=w-v$ and $xz\le v^2/4$ by $(x-z)^2\ge0$. Therefore

$$xy+yz+3xz/2\le wv-5v^2/8=2w^2/5-(5/8)(v-4w/5)^2\le 2w/5,$$

using $0\le w\le1$ in the last inequality.

**Lemma 4.12 (dead incidence).** The layer has at most $3mn\eta$ retained M/H arcs with at least one dead endpoint. There are $n\eta$ dead vertices, and the original graph has $m+h$ arcs of these kinds into each and $m+h$ out of each. Adding these two degree sums bounds the incidence union even if an arc is counted twice. Use $2(m+h)=3m$.

**Lemma 4.13 (sum over layers).** $(R_{MH}-D_Z)/N\le 2m/5+(13m/5)\beta+\lambda+K-1$.

In each layer, the retained M/H arcs are partitioned into those with both endpoints live and those incident to dead vertices. Lemmas 4.10–4.12 bound their sum by

$$|D_{3,j}|+|D_{2,j}|+n\big[(K-1)+\lambda+(2m/5)(1-\eta)+3m\eta\big].$$

On summing, the deleted terms give $D_Z$, the constant terms accrue over $s$ layers, and $\sum_j n\eta=N\beta$ counts every dead vertex once. Divide by $N$ and use $3m-2m/5=13m/5$.

**Lemma 4.14 (cover assembly).** Every cover $D$ satisfies

$$\frac{|D|-2U}{N}\ge \frac{m}{60}-\lambda-(K-1)-\frac52-\frac{(13m)^2}{50a_0}.$$

The positive kinds are disjoint from the closing kinds and partition all arcs with them. Thus $|D|=N(a_0+m+h)-R_L-R_{MH}+D_Z$. Insert Lemmas 4.3 and 4.13, and subtract $2U/N=a_0/2+13m/12$. Since $h=m/2$, the constant degree term left over is $(3/2-2/5-13/12)m=m/60$. The remaining $\beta$-dependent term is

$$\frac{a_0}{2}\beta^2-\frac{13m}{5}\beta=\frac{a_0}{2}\left(\beta-\frac{13m}{5a_0}\right)^2-\frac{(13m)^2}{50a_0}\ge -\frac{(13m)^2}{50a_0},$$

because $a_0>0$. This proves the lemma for an arbitrary cover.

## 5. Exact arithmetic

Here $a_0=1099511627775$, $m=32550000$, $\lambda=187500$ and $K-1=6250$. The right hand side of Lemma 4.14 is

$$542500-187500-6250-\frac52-\frac{423150000^2}{50\cdot1099511627775}=\frac{326770591791365}{945816454}>0.$$

Because $4\mid N$, the number $U$ is integral. Rounding the lower bound up gives
$$\tau_4-2\nu_4\ge\left\lceil\frac{326770591791365N}{945816454}\right\rceil>0.$$
Adding isolated vertices changes neither optimum, so counterexamples exist at every order at least $N$. This also disproves the “sufficiently large” form of Conjecture 1.5 at $k=4$.
