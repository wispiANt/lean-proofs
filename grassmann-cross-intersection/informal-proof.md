# Cross-intersection on Grassmannians

We prove Frankl–Tokushige Conjecture 8.1 and determine equality. For two
families the proof is in Appendix B, including the second construction at
half rank. Sections 1–9 handle three or more families. Section 9 gives
the order of induction and the small boundary cases. All applications of
induction allow a new ambient dimension. Appendix A covers finite geometry and equal-rank equality. Appendix C gives the one-step shadow estimate and Appendix D the Gaussian normalization.

A dual member is the annihilator of a chosen primal member. The annihilator
of an intersection is the sum of the annihilators. Thus the hypothesis says
exactly that no dual transversal spans the dual space. This explains why
projection in §6 reduces the number of slots while preserving the hypothesis.

Let $V$ be an $n$-space over $\mathbb F_q$, $q\ge2$ a prime power. Let $r\ge3$, $1\le k_i<n$, $d_i=n-k_i$, $d=\min_i d_i$ and $n\le rd$. Suppose every transversal of $\mathcal F_i\subseteq G_{k_i}(V)$ has nonzero common intersection. Then
$$
 \prod_i |\mathcal F_i|\le \prod_i{n-1\brack k_i-1}_q .
$$
Equality requires full stars with one common center. These do attain equality. The dimension restriction is sharp as a uniform threshold since for equal ranks with $rd<n$ every transversal intersects.

Write $[z]=(q^z-1)/(q-1)$, $u_a=[n-a]/[n]$, and let $x_i$ be density divided by $u_{d_i}$. The latter is the density of a star, equivalently of all dual $d_i$-spaces in a hyperplane. We show $\prod_i x_i\le1$.

## 1. Three basic estimates

**Telescoping intersections.** Suppose all families are nonempty. Fix any partial transversal whose intersection has dimension $h$, allowing the empty transversal with $h=n$. Then
$$
                 \prod_{i\text{ remaining}} x_i\le [h].                 \tag{1}
$$
Indeed, from the current intersection of dimension $l$ choose the next member to minimize the new dimension $l'\ge1$. Every member of this next family contains at least $[l']$ points of the current intersection. Counting incidences with all $[l]$ points, each lying in at most a star's worth of members, gives $x_i\le [l]/[l']$. Multiply these inequalities. In particular, under $\prod_i x_i\ge1$, every pair of members from slots $s,i$ with intersection dimension $h$ gives $x_s x_i\ge 1/[h]$.

**Shadow bound used in Lean.** In `FT/Shadow.lean` the one-step odds inequality bounds the next ratio below by $\min(x,1)$. When the current ratio exceeds one, comparison with the star density gives at least one at the next level. For a ratio below one the same comparison gives at least the original ratio. Each extension contains a flag through the intervening ranks, so successive upper shadows give the full higher shadow. Iterating the minimum bound suffices even when equality occurs. The stronger estimate (2) below is optional.

**Alternative argument (not formalized)**

**Shadow.** Reducing dual rank $a$ to any positive $a'\le a$ by taking all contained $a'$-spaces is the same as taking all primal extensions of rank $n-a'$. It preserves the cross condition. If the original ratio is $x$, the new ratio is at least
$$
             \frac{x}{1+(u_{a'}-u_a)(x-1)/(1-u_a)}.             \tag{2}
$$
Appendix C proves this by iteration. Thus ratios at most one can be preserved or increased. Ratios strictly above one stay strictly above one.

**Rectangular disjointness.** For $a,b\ge1$, $a+b\le n$, average functions on $G_b(V)$ over those $b$-spaces disjoint from an input $a$-space. In uniform probability norms the resulting operator $T_{ab}$ off constants has norm at most
$$
     \lambda_{ab}=\sqrt{\frac{[a][b]}{([n]-[a])([n]-[b])}}.      \tag{3}
$$
Its adjoint is $T_{ba}$ by biregularity. As in Appendix A §1 use the filtration on each rank by the spans of containment indicators $f_S$ with $\dim S=j$. Up to $j\le\min(a,b)$, the leading coefficient of $T_{ab} f_S$ at the input rank is
$$
 m_{ab,j}=(-1)^j q^{\binom j2-aj}\prod_{t=0}^{j-1}
                       \frac{[b-t]}{[n-a-t]} .
$$
Indeed the quotient of a disjoint neighbor modulo the input must contain the image of $S$, and the linear lift agrees there with probability $q^{-aj}$. The disjointness indicator for $S$ has leading coefficient $(-1)^j q^{\binom j2}$ by Appendix A §1. On the smaller rank the composition returning to that rank is self-adjoint, acting by $m_{ab,j}m_{ba,j}$ on each layer perpendicular to its predecessor. This covers the entire smaller rank. The successive absolute ratios for the first factor are $q^{j-1-a}[b-j+1]/[n-a-j+1]<1$, and similarly for the second. The first nonconstant layer gives (3).

If $h=n-a-b\ge1$, then
$$
       \frac{\lambda_{ab}}{\sqrt{u_a u_b}}\le q^{-h}.             \tag{4}
$$
After squaring and removing $q^{-2h}$ the expression is
$$
  \frac{(1-q^{-a})(1-q^{-b})(1-q^{-n})^2}
       {(1-q^{-a-h})^2(1-q^{-b-h})^2}\le1
$$
because $(1-q^{-a-h})^2\ge1-q^{-a}$, and likewise for $b$. For families of densities $\alpha,\beta$ of ranks $a,b$ having no disjoint pair, centering the indicators and applying (3) gives
$$
           \alpha\beta\le\lambda_{ab}^2(1-\alpha)(1-\beta).     \tag{5}
$$
If every family is nonempty, a choice from any two slots extends to a full transversal. The two chosen members must therefore intersect. In particular, if $x_i,x_j>1$, then $k_i+k_j>n$. Otherwise the strict increase of the odds makes (5) impossible for these two primal ranks. Without nonemptiness, an empty third family would make the transversal condition vacuous.

## 2. A pair of slots attains the minimum possible positive intersection

Work under $\prod_i x_i\ge1$, which excludes empty families. For any $s$ with $x_s\le1$ and $i\ne s$, we claim
$$
     \min_{F_s,F_i}\dim(F_s\cap F_i)=\max(1,k_i-d_s).             \tag{6}
$$
Write $l$ for the minimum. If it exceeded the right side, put $a=k_i-l+1$, so $1\le a\le d_s$. Reduce dual slot $s$ to $a$ by (2), keeping at least ratio $x_s$. No such dual space is disjoint from a dual member of slot $i$. Their sum is contained in an original pair sum of dimension at most $n-l$, whereas $a+d_i=n-l+1$. Equations (4), (5) thus give
$$
           x_s x_i\le q^{-2(l-1)}<1/[l] ,
$$
contradicting (1), since $l\ge2$ and $[l]<q^l\le q^{2(l-1)}$. This proves (6). The same argument gives an auxiliary fact whenever a subfamily of slot $i$, with ratio $X'$, meets every member of slot $s$ in dimension at least two and $2\le k_i\le d_s+1$. In that case take $a=k_i-1$ to get
$$
                          x_s X'\le q^{-2}.                      \tag{7}
$$

Section 9 treats the case where all $x_i\ge1$. In §3 and §§6–8 assume there are ratios both below and above one.

## 3. Small ranks

Suppose $k_0=\min k_i\le d+1$, indexing this slot by 0. A slot $s\ne0$ with $x_s\le1$ has a pair meeting slot 0 in a line by (6). All remaining slots lie in stars through that line. If the only slot with ratio at most one were 0, take it as the first slot in (6). The pair with each other slot again has minimum intersection one because $k_0-d_i\le1$. This contradicts the strictly positive excess of every other slot, since $r\ge3$. Thus 0 is the sole slot with ratio $X=x_0>1$, and each other family lies in a star by applying (6) to a different slot and 0.

If each of those other families has common intersection of dimension at least two, its ratio is at most $[k_i-1]/[n-1]<q^{-d}$. Fixing a single member outside slot 0 and counting incidences over just slot 0 gives $X\le[n-d]$. This would give
$$
                \prod_i x_i < [n-d] q^{-(r-1)d}\le1.
$$
Hence some family $j\ne0$ has exactly one common point $P$. Choose $s\notin\{0,j\}$. The subfamily of slot 0 avoiding $P$ has ratio at least $X-1>0$. Each of its members meets every member of $s$ in dimension at least two. An intersection line would belong to every member of $j$ and differ from $P$. This already excludes $k_0=1$. Otherwise (7) gives $x_s(X-1)\le q^{-2}$. Since $x_s X\ge1$, this implies $x_s\ge1-q^{-2}\ge3/4$.

Fix $C$ in slot 0 avoiding $P$ and a point $R$ common to slot $s$. Choose a complement of $R$ and inside its intersection with $C$ choose a $(k_0-1)$-space $T$. If a star member through $R$ meets $C$ in dimension at least two, it meets $T$ nontrivially since $T$ has codimension one in $C$.

For the flag count in `FT/StarSmall.lean`, let $N_t$ count the $k_s$-spaces through $R$ disjoint from a fixed $t$-space $T_t$ missing $R$. By symmetry only $t$ matters. Count pairs of such members $A$ and points outside $T_t+A$. Each member contributes $[n]-[t+k_s]$ points. For each of the $[n]$ points the column is empty or its members avoid the enlarged $(t+1)$-space, so it has at most $N_{t+1}$ members. Hence
$$
 ([n]-[t+k_s])N_t\le [n]N_{t+1},\qquad
 N_t-N_{t+1}\le \frac{[t+k_s]}{[n]}N_t\le 2^{-(n-t-k_s)}N_t.
$$
Since $k_0-1\le d\le n-k_s$, the losses before the last step sum to less than $1/2$ by the finite geometric series beginning at $2^{-2}$. The last step retains at least half the survivors. Thus more than a quarter of the star avoids $T$, contrary to $x_s\ge3/4$.

## 4. Induction and the line boundary

Induct on $r$, starting from the mixed two-family inequality of [Suda–Tanaka, Theorem 1.1, p. 1](https://arxiv.org/pdf/1304.5466v1#page=1) for $n\ge2\max_i k_i$, proved here in Appendix B. If $n\le(r-1)d$, deleting each slot in turn and multiplying the bounds proves the claim. Equality in every deletion forces $x_i=1$ for every $i$, handled in §9. Hence assume
$$
                m=r-1,\qquad md<n\le(m+1)d.                       \tag{8}
$$
**Line boundary in Lean.** For a defective set of $j$ slots, the annihilator of their combined span is a common primal subspace of dimension at least $n-j+1$. In `FT/Line.lean` each internal family is shadowed up to hyperplanes. The ratio there is at most $[j-1]/[n-1]$, by dividing the number through this subspace by the number through a point. For $j<n$ this is strictly below one, so the minimum bound in §1 gives the same upper bound on the original ratio. Since $[j-1]/[n-1]\le q^{-(n-j)}$, multiplying and using (1) for the remaining slots gives the strict bound below. For $j=n$ the common subspace already contains a point.

**Alternative argument (not formalized)**

When $d=1$, we have $n=r$. On the dual side, take point shadows. An independent transversal would span the space. By the independent transversal lemma in Appendix A §5, a minimal defective set of $j\ge2$ slots has combined span of dimension at most $j-1$. Any $j-1$ of those slots admit independent point representatives. Thus the span has dimension exactly $j-1$, and those slots have a transversal of original dual members spanning it. The remaining ratios have product at most $[n-j+1]$ by (1) on the primal side. The $j$ internal slots each have ratio at most
$$
               {j-1\brack d_i}_q/{n-1\brack d_i}_q\le q^{-d_i(n-j)}.
$$
For $j<n$ the total product is at most $[n-j+1]q^{-j(n-j)}<1$. For $j=n$ all dual members lie in one hyperplane, proving the result.

Below take $d\ge2$ and $k_i\ge d+2$. Write $H=n-2d\ge2$. For $H=2$ apply the modification in §9 to §8. Elsewhere in §§5–8 assume $H\ge3$.

## 5. The weighted ball inequality

For $0<c_i<1$, $K=\sum_i c_i\le2$, suppose $\sum_i c_i w_i^2\le K$. Then
$$
                  \prod_i (1-c_i(w_i-1))\ge1.                    \tag{9}
$$
Every factor is positive since $c_i w_i\le\sqrt{2c_i}<1+c_i$. At a minimum on the compact ball all coordinates are nonnegative, and the constraint is tight by monotonicity. For a pair of coordinates $x,y$ with weights $a,b$, `FT/Ball.lean` uses the curve
$$
 \left(\frac{(1-abt^2)x+2byt}{1+abt^2},\frac{(1-abt^2)y-2axt}{1+abt^2}\right).
$$
Expansion preserves $ax^2+by^2$. The derivative of the product of the two factors at zero is $2ab[x(1-a(x-1))-y(1-b(y-1))]$. It vanishes at a minimum. Hence for all positive weights
$$
                     w_i(1-c_i(w_i-1))=D
$$
is constant. A zero coordinate would force every coordinate to vanish, contrary to tightness for a nonempty index set. If the coordinates are not all one, some are below and some above one. For $w_j=1-t_j<1$ one has
$1-D=(1-c_j)t_j+c_jt_j^2\ge t_j^2>0$.
For any $w_i>1$, writing $c=c_i$, the inequality $D<1$ forces $w_i=1/c+z$ for $z>0$, with
$$
        1-D=(1-c)z+cz^2\le (z+(1-c)/2)^2.
$$
Thus each shortfall $t_j$ is at most $z+(1-c)/2$. The weighted norm excess is at least
$$
 1/c-c+2z+cz^2-(2-c)(2z+1-c)
       =c\big(z-(1-c)/c\big)^2+c(1-c)>0.
$$
This contradiction proves (9) and shows equality requires all coordinates one.

## 6. Projecting from the smallest ratio

Index a slot of smallest $x_i$ by 0. Write $y=1/x_0>1$. In the dual space, take shadows down to rank $d$ of every family with $x_i\le1$. Leave the families with $x_i>1$ at their original ranks. Write $b_i$ for each resulting rank, $b_0=d$. The support families retain the property that no transversal spans. By (2) we may equip each family with a function $f_i$ between zero and one, constant on its support and zero outside, of mean exactly $u_{b_i}x_i$. This just scales the indicator by a factor at most one. Write
$$
 u=u_d,\quad s=u/y,\quad v_i=u_{b_i},\quad
 \delta_i=v_i x_i,\quad h_i=n-d-b_i,\quad B_i=\frac{[h_i]}{[n-d]}
 \qquad(i\ne0).
$$
Thus $h_i=H$ for $x_i\le1$ and $h_i=k_i-d$ otherwise. In all cases $2\le h_i\le H$. The original pair minima (6) have dimension at most $h_i$, as both ranks were only decreased on the dual side. By (1),
$$
       y/x_i\le[h_i].
$$
Moreover
$$
                        h_i+h_j>H\qquad(i\ne j,\ i,j\ne0),      \tag{10}
$$
since if both $x_i,x_j>1$ we have $k_i+k_j>n$ by (5), and otherwise one of the $h$'s equals $H$.

For any $A$ in the support of $f_0$, project all support members in each other slot disjoint from $A$ into the quotient by $A$, retaining distinct images. The density of the resulting rank-$b_i$ family is at least $p_i(A)=T_{d b_i}f_i(A)$. In primal coordinates the projection is intersection with the pivot space. Automorphisms of the pivot extend to the ambient space by fixing a complement. They carry each fiber bijectively onto any other fiber of the same rank. Thus the full preimage of the projected family has exactly its density in the admissible domain. The original weights are bounded by one and vanish outside that preimage. This proves the density comparison in `FT/Projection.lean` without evaluating the fiber size. No projected transversal spans the quotient since otherwise any retained lifts together with $A$ would span. As $n-d\le md$ and $b_i\ge d$, induction on the $m$ projected slots after annihilators gives
$$
                      \prod_{i\ne0}p_i(A)\le\prod_{i\ne0} B_i.  \tag{11}
$$
The primal ranks in the child are precisely $h_i$.

Let $\lambda_i=\lambda_{d b_i}$ and put
$$
 L_i=\lambda_i\sqrt{\frac{(1-s)(1-\delta_i)}{s\delta_i}},
 \quad l_i=\lambda_i\sqrt{\frac{(1-u)(1-v_i)}{uv_i}}
           =1-B_i/v_i,
 \quad c_i=\frac{L_i}{(1-s)(1-L_i)}.
$$
The identity for $l_i$ follows from the definitions. We show in §7 that $L_i<1/2$ and $\sum c_i\le2$. Terms with $L_i=0$ have $f_i=p_i=1$ and are omitted in (9).

For each $L_i>0$, define random variables on uniform rank-$d$ spaces by
$$
             Z_i=(1-p_i/\delta_i)/L_i,\qquad W_i=s+(1-s)Z_i.
$$
By (3) and $\mathrm{Var}(f_i)\le\delta_i(1-\delta_i)$ we have $\mathbb E Z_i=0$, $\mathbb E Z_i^2\le s/(1-s)$. Hence $\mathbb E W_i^2\le s^2+s(1-s)=s$. Put $R=\sum c_i W_i^2$ and $K=\sum c_i$. If the normalized product $\prod_i(1-c_i(W_i-1))$ is at most one everywhere on the support of $f_0$, (9) and its equality criterion force $R\ge K$ there. Everywhere else $R\ge0$, so $R\ge Kf_0$. But $\mathbb E R\le Ks=K\mathbb E f_0$. This is a finite uniform average, hence equality holds at every point. For $K>0$, $f_0$ is then Boolean and $W_i=f_0$ for every positive coefficient. In particular some point of the support has normalized product at least one, whether the product exceeds one somewhere or equals one throughout the support. This is the argument in `FT/Moment.lean`.

The identity
$p_i/\delta_i=(1-L_i)(1-c_i(W_i-1))$ and (9), (11) give
$$
       1\ge\prod_{i\ne0} x_i\frac{1-L_i}{1-l_i}
        \ge y \prod_{i\ne0}\frac{1-L_i}{1-l_i}.                  \tag{12}
$$

## 7. Coefficients of the ball

**Constants in the formal argument.** `FT/NumericBall.lean` bounds $(L/(1-s))^2$ by $(q^h-1)/q^{2h}$. Inserting this into the coefficient formula gives $c\le4/5$, and for $h\ge3$ the bound $c\le(3/4)^{h-3}/2$. When $m=H=3$, the separate check for $h=2$ gives $c\le2/3$. For $m\ge4$ and a minimum $h\le m-2$, (10) and $H\ge2m-3$ force every other $h$ to be at least $m$. At $m=4$ the sum is at most $4/5+3\cdot3/8<2$. Otherwise all $h\ge m-1$ and the bound starts at $4/2=2$. The geometric decay offsets the increase in the number of terms in both bounds.

**Alternative argument (not formalized)**

For all $i\ne0$ we claim
$$
                  L_i/(1-s)\le q^{-h_i}\sqrt{[h_i]}.            \tag{13}
$$
Write $h=h_i$. Indeed the square on the left is
$$
             \frac{\lambda_i^2}{uv_i}\frac{y}{x_i}
                    \frac{1-\delta_i}{1-u/y}.
$$
For $x_i\le1$ we have $\delta_i\ge s$ by minimality of $x_0$, so use (4) and $y/x_i\le[h]$. For $x_i>1$ we have $y/x_i\le\min(y,[h])$. The ratio $\min(y,[h])/(1-u/y)$ is largest at $y=[h]$ since $y\ge1>2u$. In (4), the factor involving rank $d$ can be bounded more sharply by
$$
 \frac{1-q^{-d}}{(1-q^{-d-h})^2}
 \le 1-q^{-d}(1-2q^{-h})\le1-u/[h].
$$
The first inequality follows on multiplying out, and the second uses $h\ge2$ and $u<q^{-d}$. This cancels the extra denominator, proving (13).

Define $C_h=\sqrt{2^h-1}/(2^h-\sqrt{2^h-1})$. Since $[h]\le q^h-1$ and $\sqrt{z-1}/z$ decreases for $z\ge2$, (13) gives
$$
 L_i<1/2,\quad c_i\le C_{h_i},\qquad
 C_2<0.77,\quad C_3<1/2,\quad C_4<0.32.
$$
Also $C_{h+1}/C_h\le\frac12\sqrt{(2^{h+1}-1)/(2^h-1)}<3/4$ for $h\ge3$. We verify $\sum c_i\le2$.

* If $m=2$, use $2C_2<2$. If $m=3$ and $H\ge4$, at most one $h_i=2$ by (10), so $C_2+2C_3<2$.
* If $m=3,\ H=3$, then $d=2,\ n=7$ by (8). For $q\ge3$, (13) bounds each $c_i$ by $\sqrt8/(9-\sqrt8)<1/2$. For $q=2$ we need only address $h_i=2$, hence $b_i=3,\ x_i>1$. By the argument for (13), with $u=31/127,\ v_i=15/127,\ \lambda_i^2=21/(124\cdot120)$,
$$
 \left(\frac{L_i}{1-s}\right)^2
     \le \frac{3\lambda_i^2}{uv_i(1-u/3)}
      =\frac{6145149}{38440000}<\frac4{25}.
$$
Thus $c_i<2/3$, sufficient for all three indices.
* If $m\ge4$, then $H\ge2m-3$. If some $h_i\le m-2$, all others are at least $m$ by (10), giving $C_2+(m-1)C_m\le C_2+3C_4<2$. Otherwise use $m C_{m-1}\le4C_3<2$. Both comparisons follow from the successive ratio bound.

## 8. Relative losses and the final comparison

Again write $h=h_i,\ b=b_i,\ v=v_i$. Put
$$
  D_i=\frac{L_i-l_i}{1-l_i},\qquad
  R_i=\frac{l_i}{1-l_i}=\frac{q^h[d][b]}{[n][h]},
  \qquad \frac{R_i}{1-u}=\frac{1-q^{-b}}{q^h-1}.
$$
These identities follow from $1-l_i=B_i/v$. The next bounds measure the relative loss exactly at $y=1$.

* For $x_i\le1$ we have $v=u,\ h=H$. With $z=1/x_i\le y$, the geometric mean is bounded by the arithmetic mean in
$$
  \sqrt{(y-u)(z-u)}\le\sqrt{yz}-u,
$$
as follows by squaring and using $y+z\ge2\sqrt{yz}$. Since $\sqrt{yz}\le\min(y,\sqrt{[h]})$, this gives
$$
 D_i=R_i\left(\frac{\sqrt{(y-u)(z-u)}}{1-u}-1\right)
       \le\frac{\min(y,\sqrt{[h]})-1}{q^h-1}.                    \tag{14}
$$
* For $x_i>1$ write $z=1/x_i<1$. Then $(z-v)/(1-v)\le z$. Consequently
$$
 D_i=R_i\left(\sqrt{\frac{(y-u)(z-v)}{(1-u)(1-v)}}-1\right)
 \le\frac{R_i}{1-u}
       \big(\sqrt{(1-u)(y-u)z}-(1-u)\big).
$$
Using $z\le1$ and $\sqrt{(1-u)(y-u)}\le\sqrt y-u$ gives a first upper bound $(\sqrt y-1)/(q^h-1)$. Also $yz\le[h]$, so for $V_h=\max(2,\sqrt{[h]})$,
$$
 \sqrt{(1-u)(y-u)z}\le V_h\sqrt{1-u}\le V_h-u .
$$
Combining these estimates gives
$$
                   D_i\le\frac{\min(\sqrt y,V_h)-1}{q^h-1}.     \tag{15}
$$

**Chord comparison in Lean.** `FT/NumericChord.lean` takes $b=q^h-1$, $W_h=\max(2,\sqrt b)$, and slope $p=3/5$ at $h=2$, $3/10$ at $h=3$, and $(3/4)^{h-4}/5$ thereafter. The convex function $b\exp(-pt)+\exp(t)$ equals $b+1$ at zero. It is at most $b+1$ at $t=\log W_h$ by the endpoint estimates. For the high-rank estimate the proof uses $W_h\ge(49/47)^{32}$ and $\log W_h\ge64/49$ via $\log z\ge1-1/z$. The chord therefore gives $1-(e^t-1)/b\ge e^{-pt}$ on the segment. A cap of $\sqrt y$ instead of $y$ halves the exponent. In particular at $H=2$, one of the two slots gets the half exponent, and $3/5+3/10<1$.

Here is the formal summation in `FT/Numeric.lean`. For $H\ge3$ every exponent is at most $3/10$. Indeed, if $h_i=2$, then $x_i>1$ because $x_i\le1$ would imply $h_i=H$. Thus for $m\le3$ the sum is at most $9/10$. For $m\ge4$ choose an index minimizing $h_i$. Each other $h_j$ satisfies $2h_j>H\ge2m-3$ by (10), hence $h_j\ge m-1$. If $x_j\le1$ then $h_j=H\ge m$. Otherwise halve the slope, so even at $h_j=m-1$ its contribution is at most $(3/4)^{m-4}/5$, including $m=4$. Consequently the sum is at most $3/10+(m-1)(3/4)^{m-4}/5\le9/10$, since the second term is nonincreasing from $m=4$. Multiplying the chord bounds contradicts (12) for $y>1$.

**Alternative argument (not formalized)**

For the numerical comparison let $V_h=\max(2,\sqrt{[h]})$ for all $h\ge2$ and put
$$
   A_h=\frac{-\log(1-(V_h-1)/(q^h-1))}{\log V_h}.
$$
The function $t\mapsto-\log(1-(e^t-1)/(q^h-1))$ is convex on $[0,\log V_h]$ and vanishes at zero, so lies below the chord there. With the caps in (14), (15) this yields
$$
 \frac{1-L_i}{1-l_i}=1-D_i\ge y^{-\eta_i},\qquad
 \eta_i=\begin{cases}
           A_H&x_i\le1,\\
           A_{h_i}/2&x_i>1 .
        \end{cases}                                             \tag{16}
$$
Here $H\ge3$ ensures $V_H=\sqrt{[H]}$.

The following elementary bounds suffice for every $q$.
$$
    A_2/2<0.30,\qquad A_3<0.30,\qquad
    A_h\le \frac15(3/4)^{h-4}\quad(h\ge4).                        \tag{17}
$$
For $h=2$ we have $q^2-1\ge3 V_2^2/4$, hence $(V_2-1)/(q^2-1)\le1/3$ and the result follows from $(3/2)^5<2^3$. For $h=3$, $V_3\ge\sqrt7$, $q^3-1\ge V_3^2$ and $(V_3-1)/V_3^2\le1/4$. Use $(4/3)^{20}<7^3$. For $h\ge4$, the estimate $-\log(1-t)\le t/(1-t)$ gives
$$
 A_h\le\frac{V_h-1}{(V_h^2-V_h+1)\log V_h}
       <\frac1{V_h\log V_h}.
$$
Here $V_4\ge\sqrt{15}$, with $\sqrt{15}\log\sqrt{15}>5$, and $V_{h+1}>\sqrt2 V_h$. For an elementary check of the logarithm, $\log 2>56/81$ by integrating the first two terms of $2/(1-t^2)$ up to $1/3$. Thus $\log 15=4\log 2-\log(16/15)>4(56/81)-1/15>8/3$, and $\sqrt{15}>15/4$.

If $m\le3$, (17) gives $\sum_{i\ne0}\eta_i<0.90$. If $m\ge4$, all but at most one $h_i$ are at least $m-1$ by (10) and $H\ge2m-3$. For those indices, $x_i\le1$ gives $h_i=H\ge m$, while $x_i>1$ permits the factor $1/2$ in (16). In either case their exponents are at most $\frac15(3/4)^{m-4}$, also for $m=4$. Thus
$$
     \sum_{i\ne0}\eta_i\le0.30+\frac{m-1}{5}(3/4)^{m-4}
                      \le0.90<1 .
$$
Equations (12) and (16) would now force $1\ge y^{1-\sum\eta_i}>1$. This rules out the final case, proving the proposed result including the common-star equality classification for $r\ge3$.

## 9. Closing the induction

**Order of induction.** First handle deletions as in §4. Equality implies all $x_i=1$.

**Alternative argument (not formalized)**

For $r\ge4$, the deletion tuples are full common stars by induction, whose unique centers agree by overlap. For $r=3$ take rank-$d$ dual shadows as in §1. Every pair of resulting primal families has equal rank $k=n-d$ and ratios at least one. By Appendix A §3, all three families coincide and are either a full star or all $k$-spaces of a common hyperplane in dimension $n=2k$. For $k\ge2$ the latter contradicts triple intersection by Appendix A §4, and for $k=1$ it is already a star. Recover the original full stars since each original dual member is spanned by its rank-$d$ subspaces.

Next treat $d=1$ by §4, independently of the ratios.

The formal proof in `FT/Delete.lean` works directly with the mixed ranks. Deleting a slot of ratio at most one leaves product at least one, so induction forces all surviving ratios to equal one. If a ratio exceeded one, every other ratio would be at least one. Deleting the exceptional slot would then force all the others to equal one. Deleting one of those slots contradicts the exceptional ratio. Thus every deletion is extremal. After excluding the hyperplane exception, the overlapping stars identify the same center even when their levels differ. To handle a surviving exceptional pair of full half-rank levels in a hyperplane, fix a surviving member $B$ and a member $A$ of the deleted slot. Then $A\cap B$ must meet every half-rank space in that hyperplane. A proper subspace of $B$ has a disjoint half-rank space, so $B\le A$. The deleted family has ratio one and therefore cannot have a common subspace larger than a line. Thus $B$ is a line and the exceptional construction is itself a star.

**All ratios at least one in the narrow interval.** Let $d\ge2$, $md<n\le(m+1)d$, and $H=n-2d\ge1$. Take rank-$d$ dual shadows of all slots. By (2) all their densities are at least $u=u_d$. Scale each shadow indicator to have mean exactly $u$. Apply §6 with $s=\delta_i=u$, $b_i=d$, $h_i=H$, $B_i=B=[H]/[n-d]$. No estimates from (10), §7 or §8 are needed. Indeed
$$
  L_i=l_i=1-B/u\in(0,1),\qquad
  c_i=\frac{1-q^{-d}}{q^H-1}\in(0,1),\qquad \sum_i c_i\le2 .
$$
For the last inequality use $m=2$ or $H\ge2m-3$ when $m\ge3$. Thus (9) applies. The all-one choice of the $W_i$'s gives $p_i=B$, so (11) forces $\sum_i c_iW_i^2\ge\sum_i c_i$ at every member of the first support, by strictness of (9). The pointwise equality argument of §6 gives $W_i=f_0$ and makes $f_0$ Boolean. Substituting $Z_i=(f_0-u)/(1-u)$ into the shift formula gives, for $T=T_{dd}$,
$$
          T(f_i-u)=-\frac{L_i u}{1-u}(f_0-u)
                    =-\lambda_{dd}(f_0-u).
$$
Since $\mathrm{Var}(f_i)\le u(1-u)=\mathrm{Var}(f_0)$, the centered norm bound is attained. Appendix A §1 gives $T(f_i-u)=-\lambda_{dd}(f_i-u)$ with $f_i$ in the point-indicator span. Thus all functions are one Boolean function $f$. All shadows have density exactly $u$.

For each member $A$ of this common family, $Tf(A)=B\in(0,1)$. All projected families in §6 are identical and have density at least $B$, hence exactly $B$ by induction. Equality in counting lifts means membership is constant on each disjoint projection fiber. Appendix A §2 now gives all $d$-spaces of a hyperplane, since the positive disjoint mean excludes a star in the dual. Since each original dual member is spanned by its rank-$d$ subspaces, all original members lie in that dual hyperplane and the original families have full size there.

**Ratios on both sides of one.** Section 3 covers $k_{\min}\le d+1$, including $H=1$. If $H=2$ remains, then $m=2$ and both $h_i=2$. The formal chord estimate of §8 uses $W_2=\max(2,\sqrt{q^2-1})$. At least one slot has ratio above one, so the two exponents sum to at most $3/5+3/10<1$.

**Alternative argument (not formalized)**

Sections 5–8 go through with just one change. For $x_i\le1$ use the cap $\sqrt{[2]}$ in (14), giving the exponent
$$
 -\frac{\log(1-(\sqrt{[2]}-1)/(q^2-1))}{\log\sqrt{[2]}}
 \le\frac{\log(4/3)}{\log\sqrt3}<0.60.
$$
Here $(v-1)/v^2\le1/4$ and $(4/3)^{10}<3^3$. At least one of the two slots has $x_i>1$, so (17) contributes an exponent below $0.30$ there. Their sum is again below one. This completes the induction.

## 10. Consequences

For a line $P$, every choice from the full stars contains $P$, and
quotienting by $P$ gives the stated size in each slot. At $r=2,n=2k$,
two $k$-spaces in a hyperplane intersect in dimension at least
$2k-(2k-1)=1$. Their level has size
${2k-1\brack k}_q={2k-1\brack k-1}_q$ by duality. These descriptions
coincide for $k=1$ at this boundary.

Set $k_i=k$ while keeping the families independent. The hypothesis becomes
$rk\le(r-1)n$ and the right side becomes ${n-1\brack k-1}_q^r$.
The two alternatives above give exactly Shimizu–Tokushige Conjecture 2.
If a rank is zero and all families are nonempty, any transversal meets in
zero, a contradiction. Thus the product vanishes in that separate convention.

# Appendix A. Finite geometry and equality at equal ranks

## Conventions and point counts

Let $V$ be an $n$-space over a field of order $q\ge2$, and write $G_j(V)$ for its $j$-subspaces. A point is a one-dimensional linear subspace. Write $[j]=(q^j-1)/(q-1)$. A $j$-space has $[j]$ points by counting nonzero vectors and $[j]$ hyperplanes by taking annihilators. All averages use counting probability. When a subspace is chosen uniformly, all configurations of the same dimensions and inclusions are equinumerous whenever a basis change takes one configuration to another.

Double-count incident pairs to see that the density in $G_l(V)$ of a star is $[l]/[n]$, and that the density of the full family in a hyperplane is $[n-l]/[n]$. Indeed $[n-l]$ hyperplanes contain each $l$-space by passage to its quotient. The size of a star is $|G_{l-1}(V/P)|$ for its center $P$. Annihilators give $|G_i(W)|=|G_{\dim W-i}(W^*)|$. These statements suffice throughout, without the product formula for Gaussian coefficients.

## 1. The disjoint spectrum, also at the two-family boundary

Take $1\le l$ and $n\ge2l$. On real functions on $G_l(V)$, let $T$ average over the $l$-spaces disjoint from its input. The neighbor count is positive and constant by extension of bases. Hence $T$ is self-adjoint, preserves constants and preserves the mean. Set
$$
   \lambda=\frac{[l]}{[n]-[l]}=q^{-l}\frac{[l]}{[n-l]}.
$$
For a mean-zero function $g$,
$$
     \|Tg\|_2\le\lambda\|g\|_2.
$$
Equality implies $Tg=-\lambda g$ and $g$ belongs to the real linear span of point-containment indicators. Here is a derivation using only line counts.

For any $j$-space $S$, $0\le j\le l$, put
$$
   f_S(K)=1_{S\le K},\qquad D_S(K)=1_{S\cap K=0}.
$$
Write $M_j$ for the span of the $f_S$ at level $j$. The spaces are nested since for $\dim R=j-1$ the sum of $f_S$ over all $j$-spaces through $R$ equals $[l-j+1]f_R$. We have $M_0$ the constants and $M_l$ the whole function space.

First, $Tf_S=c_j D_S$, since the probability for a disjoint neighbor of $K$ to contain $S$ depends only on $j$ when $S\cap K=0$, and is zero otherwise. Here $c_0=1$. For $j\ge1$, fix $R$ of dimension $j-1$ disjoint from $K$. For a uniform neighbor $B$ of $K$, count the points $P$ outside $K+R$ with $R+P\le B$. If $R\le B$, their number is $[l]-[j-1]$ since $B\cap(K+R)=R$. Otherwise it is zero. Summing probabilities over $P$ gives
$$
  ([n]-[l+j-1])c_j=([l]-[j-1])c_{j-1}.
$$
All coefficients are positive.

Second, put $e_0=1$, $e_j=-q^{j-1} e_{j-1}$. Then $D_S-e_j f_S\in M_{j-1}$ for $j\ge1$. In fact for a hyperplane $R<S$,
$$
    D_S=D_R\left(1-\sum_{P\le S,\ P\not\le R}f_P\right).
$$
If $K\cap R=0$, then $K\cap S$ has dimension at most one, proving the identity. Start with $D_0=f_0=1$. Multiplication by $f_P$ sends $f_U$ to $f_{U+P}$, raising the level by at most one. Only the leading term $e_{j-1}f_R$ in $D_R$ contributes at level $j$, once with a minus sign for each of the $q^{j-1}$ points in the sum.

It follows that $(T-\mu_j I)M_j\subseteq M_{j-1}$, with $\mu_j=e_j c_j$ and $\mu_0=1$. In particular $\mu_1=-\lambda$, and
$$
 \frac{|\mu_j|}{|\mu_{j-1}|}
 =q^{j-1-l}\frac{[l-j+1]}{[n-l-j+1]}\le q^{-1}
 \qquad(1\le j\le l).
$$
By self-adjointness and invariance of $M_{j-1}$, the restriction to $M_j\cap M_{j-1}^{\perp}$ is exactly scalar multiplication by $\mu_j$. Orthogonally splitting the nested spaces gives the estimate and its equality statement, even if some layers vanish. Constants already belong to $M_1$, so a function whose centered version attains equality is itself in $M_1$.

For the dual boundary $l=d,n=rd$, the formula gives $\lambda=(q^d-1)/(q^d(q^{(r-1)d}-1))$ as required. This proof also covers $n=2l$, with no Möbius inversion.

## 2. A shared equality lemma

Here $n\ge2l$ and $l\ge2$. For a nonempty family $\mathcal F\subseteq G_l(V)$, suppose

1. $f=1_{\mathcal F}\in M_1$, so $f(K)=w(K):=\sum_{P\le K}w_P$ for real point weights $w_P$. We use $w(U)$ for this point sum at any rank.
2. For each $A\in\mathcal F$, whenever $B,B'$ are disjoint from $A$ and have the same image in $V/A$, one has $f(B)=f(B')$.
3. For each $A\in\mathcal F$, some $l$-space disjoint from $A$ is outside $\mathcal F$.

Then either $\mathcal F$ is a full star or $\mathcal F=G_l(D)$ for some hyperplane $D<V$. In the star case the disjoint-neighbor mean at each member is zero. In particular positive such means exclude that case.

### Hyperplane exchange

Let $P,Q$ be distinct points of a space $C$. If $w(H)$ has one common value for all hyperplanes $H<C$ containing exactly one of $P,Q$, then $w_P=w_Q$.

Write $t=\dim C$. Compare the sum over hyperplanes containing $P$ but avoiding $Q$ and the reverse sum. Both collections have size $[t-1]-[t-2]>0$ by counting hyperplanes through a subspace. No point of $P+Q$ other than $P,Q$ occurs in any summand. Each point $R\not\le P+Q$ occurs $[t-2]-[t-3]$ times on either side, since $P,Q,R$ span a 3-space. The difference is thus $([t-1]-[t-2])(w_P-w_Q)$.

### Weights in quotient fibers

Fix $A\in\mathcal F$ and write $\pi:V\to V/A$. For points $P\not\le A$, the weight $w_P$ depends only on the quotient point $\pi P$. To see this, take distinct $P,Q$ with $\pi P=\pi Q$. The plane $P+Q$ meets $A$ in a point $L$ distinct from both. Extend $P$ to a disjoint $l$-space $B$ by extending its image in $V/A$ and lifting a basis. Set $C=B+L$, of dimension $l+1$, containing $P+Q$ and meeting $A$ in $L$. Every hyperplane of $C$ containing exactly one of $P,Q$ avoids $L$, hence is disjoint from $A$ and projects onto $\pi C$. Hypothesis 2 makes all of their $w$-sums equal. Apply hyperplane exchange.

Denote these outside weights by $c_X$ for $X\in G_1(V/A)$. For each hyperplane $H<A$ and point $P\not\le A$ with $\pi P=X$,
$$
    f(H+P)=w(H)+q^{l-1}c_X\in\{0,1\}.                  \tag{E}
$$
Indeed the $[l]-[l-1]=q^{l-1}$ points of $H+P$ outside $H$ all project to $X$.

If all $c_X$ are equal, they vanish by hypothesis 3. For every point $L\le A$, choose an $l$-space meeting $A$ in exactly $L$, possible since $n-l\ge l$. Its indicator is $w_L\in\{0,1\}$. The weights on $A$ sum to 1, so exactly one is 1. This gives a full star.

Otherwise choose $X,Y$ with $c_X>c_Y$. For every $H$ the two entries of (E) are necessarily 1 and 0 in this order. Hence $w(H)$ is constant for all hyperplanes of $A$. By hyperplane exchange inside $A$ all its point weights equal $1/[l]$.

### Closure of covered points

Unless the family is already a star, the last conclusion holds for every member. Every point belonging to any member thus has weight $1/[l]$. Given two such points $P,Q$, take a member $A$ through $P$. If $Q\not\le A$, choose a hyperplane $H<A$ through $P$, possible since $l\ge2$. Equation (E) gives
$$
   f(H+Q)=\frac{[l-1]+q^{l-1}}{[l]}=1.
$$
Thus every two covered points lie together in a member. The union $D$ of the vectors in all members is a subspace, since it is closed under scalar multiplication and every two vectors belong to a common member. Every $l$-space in $D$ has weight sum 1, proving $\mathcal F=G_l(D)$.

By hypothesis 3, $D\ne V$. Every point $R$ outside $D$ has the same negative weight
$$
       w_R=-\frac{[l-1]}{q^{l-1}[l]}.
$$
Indeed take any $A\in\mathcal F$ and hyperplane $H<A$, then use $f(H+R)=0$ in (E). If $D$ has codimension at least two, choose an $l$-space $K$ meeting $D$ in dimension $l-2$ by adjoining two independent directions modulo $D$ to an $(l-2)$-space of $D$. Compared with $H+R$, the space $K$ contains fewer positive-weight points and more negative-weight points. This gives $f(K)<f(H+R)=0$, impossible. Thus $D$ is a hyperplane.

## 3. Two cross-intersecting families

The formal argument uses the same two centered-indicator estimates for equal and unequal ranks. Appendix B gives the inequalities. At equal ranks $U=V$, the equality conditions eliminate the orthogonal remainder and force zero self-disjoint count. At rank one, any two intersecting lines coincide. Each nonempty family is therefore the same singleton, a full star (`FT.self_cross_lines` in `FT/BaseGeometry.lean`). For $k\ge2$ apply the rigidity argument in §2, as in `self_classify` in `FT/Base.lean`.

**Alternative argument (not formalized)**

Take $l=k$, $n\ge2k$, and write $p=[k]/[n]=\lambda/(1+\lambda)$. If either family is empty the product bound is strict. Otherwise write $f,g$ for their indicators and $\alpha,\beta$ for their densities. Cross-intersection gives $\langle f,Tg\rangle=0$. With $f_0=f-\alpha, g_0=g-\beta$, Section 1 gives
$$
  \alpha\beta=-\langle f_0,Tg_0\rangle
   \le \lambda\sqrt{\alpha\beta(1-\alpha)(1-\beta)}.
$$
Hence
$$
 \sqrt{\alpha\beta}\le\lambda\sqrt{(1-\alpha)(1-\beta)}
 \le\lambda(1-\sqrt{\alpha\beta}),
$$
so $\alpha\beta\le p^2$.

Equality forces $\alpha=\beta=p$ by arithmetic-geometric mean. Then
$$
 \|Tg_0+\lambda f_0\|_2^2
 \le 2\lambda^2 p(1-p)-2\lambda p^2=0.
$$
Consequently $Tg_0=-\lambda f_0$. As the centered indicators have equal norms, Section 1 yields $Tg_0=-\lambda g_0$ and $g\in M_1$. The two families coincide, and the common family is intersecting.

For $k=1$, any nonempty cross-intersecting pair is the same singleton, a full star. For $k\ge2$, the remaining hypotheses of Section 2 hold because all disjoint neighbors of members have indicator zero. In the hyperplane case the density is $[n-k]/[n]$, so equality with $p$ forces $n=2k$. Conversely a common star is admissible and has the required size, and any two $k$-spaces in a $(2k-1)$-space meet nontrivially. This proves precisely the two-family case required by Conjecture 2.

## 4. Removing the repeated-family theorem in the induction

The formal deletion argument, including the possible hyperplane exception, is in §9 and `FT/Delete.lean`.

**Alternative argument (not formalized)**

**Deleting one slot at equal ranks.** If $n\le(r-1)d$, equality in the product of deletion bounds forces equality in every deletion. For $r\ge4$, each deletion gives a common star and the overlaps identify a single family. For $r=3$, equality in each pair makes all three families identical. The only extra case is $n=2k$ with all $k$-spaces in a fixed hyperplane $H$. For $k=1$ this is already a star. For $k\ge2$ decompose $H=U\oplus W\oplus L$ with dimensions $k-1,k-1,1$. The members $U+L,W+L$ intersect in $L$, and an arbitrary $k$-space inside $U+W$ avoids it. This contradicts triple intersection.

## 5. The independent transversal step for $d=1$

Here is the special case of Rado's theorem used in §4. For a finite collection of point families $\mathcal L_i$, let $U_I$ be the span of all points in the families indexed by $I$. There is an independent choice of one point from each family if $\dim U_I\ge |I|$ for every subset $I$.

Induct on the number of families. Zero or one family is immediate. If some nonempty proper $I$ has $\dim U_I=|I|$, use induction to select an independent transversal there, hence a basis of $U_I$ upon choosing nonzero representatives. Project the remaining families modulo $U_I$, discarding zero images. For any set $J$ of remaining indices the dimension of their projected span is
$$
        \dim U_{I\cup J}-\dim U_I\ge |J|.
$$
Choose independently by induction in the quotient and lift the choices, which together with the first choices are independent. If no such $I$ exists, choose one point arbitrarily from one family and quotient by it, discarding zero images in every other family. Every nonempty subset $J$ of the remaining indices originally had span dimension at least $|J|+1$, so the quotient again satisfies the induction hypothesis. Lifting gives the desired choice.

# Appendix B. The mixed two-family theorem

Use uniform probability inner products. Let $M_j^{(a)}$ be the span of rank-$j$ containment indicators on $G_a$. The sum over extensions of a fixed $(j-1)$-space proves nesting. For the rectangular disjoint average $T_{ab}$ and $j\le\min(a,b)$, the conditional probability $C_j$ of containing a specified $j$-space disjoint from the input satisfies
$$
 ([n]-[a+j-1])C_j=([b]-[j-1])C_{j-1},\qquad C_0=1.
$$
Indeed count points outside the sum of the input and a fixed disjoint $(j-1)$-space that extend the latter inside the neighbor. Appendix A §1's disjointness indicator argument gives leading coefficient $(-1)^jq^{\binom j2}$. Thus the single-operator multipliers are precisely $m_{ab,j}$ of §1, with absolute successive ratio at most $q^{-1}$. Biregularity identifies the adjoint with $T_{ba}$. The composition on the smaller rank is scalar $m_{ab,j}m_{ba,j}$ on each orthogonal layer. These layers exhaust that rank. The adjoint has the same norm, so extra dimensions of the larger rank cannot increase it. In particular the centered bound is $\lambda_{ab}$, and on the orthogonal complement of $M_1$ the bound is $\lambda_{ab}/q$. Both operators preserve the decomposition into constants, centered point span and its orthogonal complement. For equal ranks the first nonconstant multiplier is negative and all later magnitudes strictly smaller. This sign is needed for equality.

**Equality argument in Lean.** Order the ranks with the larger first. Let $U,V$ be the two star densities, $H_0=U/(1-U)$ and $G_0=V/(1-V)$. Write $\alpha,\beta$ for the family densities. Split the first centered indicator into its component in the point span and its orthogonal remainder, with squared norms $P,Q$. Then $P+Q=\alpha(1-\alpha)$. The centered self-disjoint average is at most $-H_0P+H_0Q/2$. The uncentered count is nonnegative, and Cauchy–Schwarz for the cross term gives
$$
 0\le\alpha^2-H_0P+H_0Q/2,\qquad
 (\alpha\beta)^2\le H_0G_0(P+Q/4)\beta(1-\beta).
$$
For positive densities put $w=1-V/U$ and $t=3(1-wH_0)/4>0$, since $0<V\le U<1/2$. Adding $w$ times the diagonal inequality to the norm identity gives
$$
 (1+wH_0)(P+Q/4)+tQ\le\alpha(1-V\alpha/U).
$$
Multiply the cross inequality by $(1-V)^2$, use $(1-V)^2H_0G_0=UV(1+wH_0)$ and divide by $\alpha\beta$. After rearranging, as in `FT/BaseScalar.lean`,
$$
 (1-2V)(\alpha\beta-UV)+V(V\alpha+U\beta-2UV)+UVtQ(1-\beta)/\alpha\le0.
$$
If $\alpha\beta\ge UV$, the arithmetic–geometric mean inequality makes every term nonnegative. Hence $\alpha\beta=UV$, $V\alpha=U\beta$ and thus $\alpha=U,\ \beta=V,\ Q=0$. Zero densities give strict inequality. The self count then vanishes. Apply the intersecting-family classification to the first family. Cross-intersection and the prescribed second density determine the partner. The hyperplane case requires both ranks to equal half the dimension. See `FT/BaseEstimate.lean` and `FT/Base.lean`.

**Alternative argument (not formalized)**

We prove the two-family bound and classify equality. Let $k\ge l$, $n\ge2k$,
$$
 U=[k]/[n],\quad V=[l]/[n],\quad
 H_0=U/(1-U),\quad G_0=V/(1-V),\quad
 p=\sqrt{UV},\quad a=p(1-V/U),\quad c=1-V .
$$
For functions $F,G$ at the two ranks,
$$
 p(\|F\|^2+\|G\|^2)-a\langle F,T_{kk}F\rangle
 -2(\mathbb EF)(\mathbb EG)+2c\langle F,T_{kl}G\rangle\ \ge\ 0.
$$
On constants the determinant is $p(p-a)-V^2=0$. On the centered point layer use $T_{kk}=-H_0 I$ and $p(p+aH_0)=c^2 H_0G_0$. On higher layers the diagonal product is at least $p(p-aH_0/q)$, while the squared cross coefficient is at most $c^2H_0G_0/q^2$. Dividing by $p^2$, the former is at least $1-H_0/q\ge3/4$ and the latter at most $(1+H_0)/q^2\le3/8$, since $H_0\le q^{-k}$. All blocks are therefore positive semidefinite.

Take indicators divided by square roots of positive densities $\alpha,\beta$. The cross term vanishes and the within-family disjoint count is nonnegative. This gives $\sqrt{\alpha\beta}\le p$. Equality in the constants block forces $\alpha=U,\beta=V$ using the product. When $k>l$, $a>0$ so the first family is intersecting. Apply Appendix A §3 to it twice. A $k$-space inside the exceptional hyperplane disjoint from any specified $l$-space exists since $2k-1-l\ge k$. Thus the first family must be a full star. A member of the second family missing the center admits a disjoint $k$-space through that center, forcing the same star. Equal-rank equality follows directly from Appendix A §§1–3, including the usual hyperplane exception.

# Appendix C. Upper shadows

For the iterated bound used by Lean, see §1 and `FT/Shadow.lean`. The following derives the stronger quantitative version.

**Alternative argument (not formalized)**

Here are details of the shadow estimate. For a family of $k$-spaces of density $\delta$ in the original $n$-space, let $\delta^+$ be the density of its upper shadow among $(k+1)$-spaces. Put $p=[k+1]/[n]$ and $u=[k]/[n]$. Averaging a function over $k$-spaces inside a uniform $(k+1)$-space gives an operator $U$. Its squared norm on mean-zero functions, with uniform probability norms, is at most
$$
 \frac{[k]}{[k+1]}\left(1-\frac{1}{[n-k]}\right)
 =\frac{u(1-p)}{p(1-u)}.
$$
Indeed, filter the function space by spans of $f_S(A)=1_{S\le A}$ for $j$-spaces $S$, in order $0\le j\le k$. These spans are nested by counting extensions. On the $j$-th successive quotient the self-adjoint operator $U^*U$ acts by
$$
  \frac{[k+1-j]}{[k+1]}\left(1-\frac{[j]}{[n-k]}\right).
$$
Given $A$, the probability a random $(k+1)$-extension contains $S$ is $1$ if $S\le A$, $1/[n-k]$ if $\dim(S\cap A)=j-1$, and zero otherwise. Subtract $1/[n-k]$ times the sum of $f_T$ over the hyperplanes $T<S$ to obtain the displayed coefficient before the factor $[k+1-j]/[k+1]$ for returning to rank $k$. Positive coefficients for $j\ge1$ are bounded by the first. Cauchy–Schwarz on the support of the averaged indicator gives
$$
 \delta^+\ge\frac{\delta}{\delta+(1-\delta)u(1-p)/(p(1-u))}.
$$
In odds form, the shadow's odds increase by at least the factor by which star odds increase. Lean instead iterates only $\min(x,1)\le x^+$ for the successive ratios up to $h<n$ (`FT.ratio_le_shadow`).

**Alternative argument (not formalized)**

Iteration of the odds bound gives the same bound for any higher rank $h$, with $p=[h]/[n]$, including $h=n$ directly.

Taking $\delta=u x$ and dividing the bound by $p$ gives (2).
An empty family satisfies (2) directly.

# Appendix D. Gaussian normalization

The coefficient ${n\brack k}_q$ counts the members of $G_k(V)$.
For $1\le k\le n$, counting pairs of a line and a containing
$k$-space in either order gives

$$
{n\brack k}_q [k]=[n]{n-1\brack k-1}_q .
$$

For a specified line the second count uses the quotient by that line.
Starting from ${n-k\brack 0}_q=1$ and clearing the common factors of
$q-1$ at each step gives the identity checked by `FT.gaussian_product`,

$$
{n\brack k}_q\prod_{j=0}^{k-1}(q^{k-j}-1)
=\prod_{j=0}^{k-1}(q^{n-j}-1).
$$

## Width and weighted products

The following modules are in [Width](Width). For a nonempty family of
positive rank, a numerical width is a witness in the rank-to-dimension interval with the
required Gaussian count. Existence follows by continuity between the two
endpoint counts, and strict increase gives uniqueness. This lets the
independent Challenge define width by classical choice.

1. `Gaussian`, `Log` and `Cost` derive the count, Pascal identities,
   supporting line and chords. The supporting line follows from two uses
   of log t ≤ t−1.
2. `Fibers` counts hyperplanes avoiding a fixed kernel line. `Shadow`
   applies this to links in the line quotient, then sums point degrees
   to prove the Chowdhury–Patkós lower-shadow inequality
   ([Frankl–Tokushige, Theorem 8.2, p. 25](https://real.mtak.hu/44164/1/jcta50_survey_u.pdf#page=25)).
   `Reduction` takes lower shadows to the minimum rank d, then lifts through
   successive line projections to dimension rd. Each lift increases width by at least one.
3. On the boundary $n=rd$, suppose the sum of widths reaches $r(n-1)$. At rank one a defective set of slots has all its lines in dimension below its size. Bounding the remaining widths by $n$ forces that set to contain all slots. For two higher ranks a strict deficit from $n-1$ in one width requires at least the same surplus in the other. At $n-1\pm t$, $0<t\le1$, the relative densities $x,y$ satisfy $(q^d-1)xy+x+y>q^d+1$ by `Width/Pair.lean`, contradicting the cross-odds bound.
4. For longer tuples take a slot of minimum width $x$. If $x\ge n-1$, every dual ratio is at least one. The product bound forces equality, and `Width/Projection.lean` applies the equality criterion on this rectangle already. If $x<n-1$, write $m=r-1$, $D$ for level size divided by the full level size, $s=D(x)$, $a=D(n-1)$ and $\delta_i=D(w_i)$ for the remaining slots. In the regular case set $X=q^{n-2d}$, $v=\sqrt{5X/4}$ and $\theta=1/6$. The long chord for $\log D$ from $n-r$ to $n$ gives $s\prod\delta_i\ge D(n-r)\ge(a/v)^2$. The shorter chord comparison gives $\prod(\delta_i/a)\ge(a/s)^{1-\theta}$.
5. Put $L(z)=\ell(z/a-1)$ for the spectral parameter $\ell$ of `Width/Compare.lean` and $G(z)=(1-L(z))/(1-L(1))$. The regular estimate $(\ell/a)(X-1)<1-L(1)$ and $3(v-1)<X-1$ give $G(v)>2/3$. With $X\ge8$ and $X\ge4^{m-1}$, `Width/Regular.lean` bounds $(m+2)\ell v/a\le2$ and gives $m\log G(v)>-(1-\theta)\log v$. Concavity of $t\mapsto\log G(e^t)$ interpolates from zero to $\log v$. At $u=\min(a/s,v)$ this yields $G(u)^m>(s/a)^{1-\theta}$. The long chord and minimality bound the losses by the common loss $L(u)$. Multiplying the short-chord bound by $G(u)^m$ now gives a product strictly above one, contradicting projection and the shifted moment estimate.
6. For the binary triple $q=2,d=2,n=6$, `Binary` splits at minimum width four. Above
   four the short chord with θ = 1/12 already gives the product floor
   by using the pivot lower bound. Below four the direct endpoint bound
   uses θ = 1/6.
7. Descend numerical equality through the lifts and shadows. On the original tuple,
   `Width.equality` in `Width/Dual.lean` again uses
   `FT.frankl_tokushige` on the annihilators. This avoids
   assuming a lower bound on the product from the width sum alone.
   `Main` and `Width.lean` assemble the results.

For the product step let $a=n-1$ and let $c_j$ be the positive derivative of $\log_q B_j$ at $a$, as in the [statement](README.md#mixed-rank-width). For each nonempty family,
the tangent inequality in `Width.Log` gives

$$
\frac{\log |F_i|-\log B_{j_i}(a)}{c_{j_i}}
\le (w_i-a)\log q.
$$

Summation bounds the logarithm of the normalized product by zero.
If the product is one, the sum bound is tight, hence the tuple is extremal.
Conversely every extremal tuple has each width equal to $a$, so each
factor is one. A zero count gives a zero factor since the exponent is
positive. For cross-intersection take annihilators of ranks $n-k_i$.
They preserve counts and turn a positive common intersection into a
proper sum. Gaussian symmetry gives the star denominators. The equality
test then uses the original FT classification and its individual ratios.

For a fixed empty slot, each remaining width is at most $n$, with equality
only on a full level. The difference $(r-1)n-r(n-1)=r-n$ accounts for the
three regimes. One empty slot and all other levels full always satisfy
cross-union vacuously, attaining the conditional bound even when it exceeds
the nonempty bound.
