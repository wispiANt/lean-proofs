# Judicious bipartitions of simple five-uniform hypergraphs

## 1. Rounding probabilities

Let $E$ consist of $m$ distinct five-element sets. For red probabilities $p_i$ write
$R(p)=\sum_{e\in E}\prod_{i\in e}p_i$ and $B(p)=R(1-p)$.
These polynomials count internal edges at integral assignments. We only need to round on the finite union of the edges. Any unused vertices can take either color.

The coefficient of $p_i$ in $R$ with other coordinates fixed is a nonnegative number $a_i$. Write $-b_i$ for its coefficient in $B$. For two fractional coordinates choose the order so that $a_i b_j\le a_j b_i$. Increase $p_i$ by $u$ and decrease $p_j$ by $v$ until the first boundary, taking $u a_i=v a_j$ if $a_i>0$. This ensures $v b_j\le u b_i$. If $a_i=0$, simply set $p_i=1$. The mixed term in either change is nonpositive because it is $-uv$ times a nonnegative coefficient. Iteration leaves at most one fractional coordinate on any chosen finite set without increasing either polynomial.

For the last coordinate $x=p_i$, rounding up costs at most $(1-x)a_i$ in red and rounding down costs at most $xb_i$ in blue. Each incident edge contributes at most one to $a_i+b_i$, by looking at just one other vertex. The smaller cost is at most their weighted average $x(1-x)(a_i+b_i)\le\deg(i)/4$. This is the rounding principle of Yang and Zeng, Lemma 2.1. See **Rounding.lean**, particularly ordered_step, round_except and round_one.

Starting at $p_i=1/2$, we can instead minimize the sum at the last coordinate by choosing the better endpoint of an affine function. Both counts are then at most $m/16$. This suffices for $m\le64^5$, including zero.

## 2. Choosing high-degree vertices

Suppose $m>64^5$. Call vertices of degree greater than $(31/2)m^{4/5}$ hubs. The degree sum bounds their number by $(10/31)m^{1/5}$. If there are at most 26, enlarge the hub set $H$ to 26 using vertices from the support, take $K=H$ and put $D=0$. There are enough vertices by simplicity. In this case we will have no exceptional hub.

Otherwise take $H$ to be the actual hubs. Simplicity gives at most $\binom{|H|}{5}\le m/32000$ edges within $H$, so the sum of the degrees in $H$ is at most $4m+m/32000$. Order by decreasing degree. Use the first 16 vertices for $K$ if the 17th degree is at most $0.14m$, and the first 26 otherwise. Let $D$ be the next degree. In the second case the degree sum bounds $27D$. In either case $D\le0.15\rho m$ for $\rho=0.999$.

Delete the $B_0$ edges inside $K$. Put $\rho\tau=(D-B_0)_+/m$ and choose $0\le L\le0.1$ with
$$L(1-L)^2=(18/5)\tau^2.$$
This is possible by continuity since $0\le\tau\le0.15$. Normalize each retained edge to weight $1/m$ and add $B_0/m$ at the empty intersection with $K$. Let $w_h$ be the mass with intersection size $h$, $F=w_0$ and $s=\sum h w_h$. Only sizes zero through four occur. The incidence total $ms$ is the sum of the original degrees in $K$ less $5B_0$. When $\tau>0$, for size 16 this gives $s\ge16\rho\tau$ and $\rho\tau\le0.14$. For size 26 the first 17 degrees exceed $0.14m$ and the other nine are at least $D$, giving $s\ge2.38+9\rho\tau$. See **Hubs.lean**, hubs and margin.

## 3. Paying for the exceptional hub

We seek an integral coloring of $K$ and one common probability $P$ elsewhere, with both counts multiplied by $32/m$ at most $1-L$. For a given coloring let $r_h,b_h$ be the masses of intersections entirely red or blue. The red load is
$$32(FP^5+\sum_{h=1}^4 r_h P^{5-h}),$$
and the blue expression uses $b_h$ and $1-P$. The functions cross by continuity. We can swap the colors and take $P\le1/2$ at a crossing.

**Balanced choices.** For $k=|K|$, average over all choices of $k/2$ red vertices. A given $h$-set lies on a specified side with probability $\binom{k-h}{k/2-h}/\binom{k}{k/2}$. The proof counts the two colors separately in **Initial.lean**. At a crossing a weighted mean of the loads equals their common value. Write $x=1-2P$ and give red weight $t/2$. The coefficients for $r_h,b_h$ are $2^{h-1}$ times $t(1-x)^{5-h}$ and $(2-t)(1+x)^{5-h}$. The tables in **Prefix.lean** choose $t$ to bound both by the same row of constants before averaging. The free term is bounded by $F$, with a strengthened row trading some slack there for a smaller fourth coefficient.

Put $g=[t(1-x)^5+(2-t)(1+x)^5]/2$, so the free contribution is $Fg$. The following rows bound both coefficients after removing $2^{h-1}$, in order $h=1,2,3,4$.

$$
\begin{aligned}
I&=(1,2029/2000,43/40,39/32),\\
II&=(647/500,11/10,1,111/100),\\
III&=(1019/1000,1401/1400,849/800,2483/2000).
\end{aligned}
$$

Use $t=2-(1+x)^{-4}$ for I and $t_0=(1+x)^2/(1+x^2)$ for II. For III take the maximum of $t_0$ and the four numbers $2-III_j/(1+x)^{5-j}$. This enforces all blue bounds. For red check the base value and, for each ordered pair $h,j$, check
$$III_h(1+x)^{5-j}+III_j(1-x)^{5-h}\ge2(1-x)^{5-h}(1+x)^{5-j}.$$
In I the first pair of bounds gives $g\le1$. For II substitute $2-t_0=(1-x)^2/(1+x^2)$ and use $(1-x^2)^2(1+3x^2)\le 1+x^2$. Increasing $t$ for III can only decrease $g$. In I the fourth bound can also be replaced by $117/100+(7/16)(1-g)$. For $F\ge7/9$ the extra contribution is at most $(7/2)(1-F)(1-g)\le F(1-g)$, so one can use $117/100$ with free term $F$.

The combined red and blue frequencies $f_h$ are $(1,7/15,1/5,1/13)$ for 16 and $(1,12/25,11/50,11/115)$ for 26. Thus a row $C$ guarantees a choice saving at least
$$\sum_{h=1}^4 (1-2^{h-1}f_h C_h)w_h$$
below one. Suppose every choice fails. All these savings must be less than $L$. Row I forces $L>0$, hence $\tau>0$.

**Scalar comparisons.** For 26 the savings from I and II are at least $0.022(s-1)$ and $0.147s-0.441$, respectively, by comparing coefficients and using $\sum w_h=1$. Substituting $s\ge2.38+9\rho\tau$ gives at least $L$ from I for $L\le0.04$ and from II for $L\ge0.04$. For 16 row I gives
$$0.053w_2+0.14w_3+0.25w_4<L.$$
When $F\ge7/9$ we may use $0.28$ in place of $0.25$ with weak inequality. Also $F>(1-L)/32$, since otherwise taking all of $K$ red and $P=0$ works. Here $\rho\tau\le0.14$ forces $L\le0.085$. For $L\ge0.05$ row III saves at least $0.085s-0.104(1-F)\ge L$.

To verify the scalar inequalities, compare an affine expression $A(L)$ with $16\rho\tau$. The squared gap
$$G_A(L)=(640/9)\rho^2 L(1-L)^2-A(L)^2$$
is concave on $[0,0.1]$ by its second derivative. The following substitutions give positive gaps by direct evaluation at both endpoints, except for zero gaps at $L=0$, already excluded. Thus $A(L)<16\rho\tau$ throughout each required range.

| Range | $A(L)$ | Application |
| --- | --- | --- |
| $[0,0.04]$ | $(16/9)(1/0.022-1.38/0.04)L$ | I for 26, using $1.38\ge1.38L/0.04$ |
| $[0.04,0.1]$ | $(16/9)(0.62+L/0.147)$ | II for 26 |
| $[0.085,0.1]$ | $16(0.14)$ | excludes larger $L$ for 16 |
| $[0.05,0.085]$ | $[L+0.104(1-(1-L)/32)]/0.085$ | III for 16 |
| $[0,0.05]$ | $4L$ | gives $L<4\rho\tau$ |

**All-red choice.** For 16 with $0<L\le0.05$, we have $4(1-F)\ge s\ge16\rho\tau>4L$. Thus $F<1-L<32F$. Choose $0<v<1$ with $F(1+v)^5=1-L$ and put $P=(1-v)/2$. With $K$ entirely red the blue load equals $1-L$. Suppose red exceeds this value. Write
$$d=(1-v)^4(1+v)^4,\quad D=((1-v)^4+(1+v)^4)/2-d,\quad T=D(1-L).$$
Here $D=v^2(10-5v^2+4v^4-v^6)>0$. Use $(g_2,g_3,g_4)=(0.053,0.14,0.25)$, replacing $0.25$ by $0.28$ for $v\le1/25$ since $F\ge0.95/(1.04)^5\ge7/9$. Put
$$V_h=d+[2^{h-1}(1-v)^{5-h}(1+v)^4-d]/g_h.$$
Multiplying the red inequality by $(1+v)^4/2$, eliminating $w_1$ by total mass and using $F(1+v)^5=1-L$ gives
$$T\le dL+\sum_{h=2}^4(V_h-d)g_hw_h.$$
We have $d<V_2<V_4$ and $V_3<V_4$ for either choice. Since $\sum g_hw_h\le L$, we get $T\le V_4L$, i.e. $L\ge e_4$ where $e_h=D/(D+V_h)$.

Write $W=w_2+2w_3+3w_4$ and $B=1000/53$. Always $W\le BL$. In the ordinary case $v\ge1/25$ use also the line of slope $-k$ through $(V_2,B)$ and $(V_4,12)$, with $k=(B-12)/(V_4-V_2)$. The point $(V_3,200/14)$ lies below it, since $k(V_3-V_2)\le B-200/14$. Multiply the three line bounds by $g_hw_h$ and allow unused mass at $(d,0)$ to get
$$W\le BL-k(T-V_2L).$$
Use this bound up to $e_2$, then the flat bound $BL$.

Put $b=1-(1+v)^{-5}$. Then $s=1-F+W=b(1-L)+L+W$. Replace $W$ by the indicated bound to obtain an affine upper bound $A(L)$ on each piece. We show $G_A>0$ and hence $s<16\rho\tau$, a contradiction. By concavity it suffices to check these endpoints.

- At $e_h$ write $A(e_h)=b(1-e_h)+(1+C)e_h$. For the strengthened case use $(h,C)=(4,B)$. In the ordinary case use $(4,12)$ and, if $e_2\le0.05$, $(2,B)$. An endpoint $e_h\le0.05$ requires $19D\le V_h$. In the ordinary case $19D>V_4$ for $v\ge0.8$ and $19D>V_2$ for $v\ge0.38$, so the respective ranges end at $0.8$ and $0.38$. Multiplying the gap by $(1+v)^2(D+V_h)^3$ gives the positive polynomial
$$\frac{640}{9}\rho^2 V_h^2 D(1+v)^2-(D+V_h)\left[(1+C)(1+v)D+((1+v)^5-1)\frac{V_h}{(1+v)^4}\right]^2.$$
- At $L=0.05$ it suffices that $0\le20A(L)\le35.7$. For $v\le0.4$, the upper bound follows from $19b+1+B\le35.7$. For $0.4\le v\le0.8$ only the sloped bound can apply. The upper bound follows by expanding the positive polynomial
$$(1+v)[(35.7-1-19b-B)(V_4-V_2)+(B-12)(19D-V_2)].$$
The sloped value is nonnegative since $19D\le V_4$.

Thus some choice succeeds. Removing the artificial mass can only help.

**Checking the polynomial signs.** Here are reproducible rational checks for the inequalities above. For each polynomial $Q$ of degree $n$ on $[a,b]$, expand
$$ (1+z)^n Q((a+bz)/(1+z)). $$
The coefficients are nonnegative on the pieces listed below. Equivalently the coefficient at $i$ is the coefficient of $z^i$ in $\sum_j Q_j(a+bz)^j(1+z)^{n-j}$ for $Q(x)=\sum_j Q_jx^j$. Substituting $z=(x-a)/(b-x)$ and taking the leading coefficient at $b$ verifies the sign. This is the homogeneous expansion in **Rows.lean** and **Signs.lean**.

- For I clear $(1+x)^4$ in the red inequalities on $[0,1]$, splitting entries 2, 3, 4 and strengthened 4 at $0.0305,0.09,0.175,0.15$ respectively. Blue follows from the first entry. For II subtract $(1-x)^2(1+x)^{5-h}$ for $h=1,2,3$ and $(1+x)^2(1-x)$ for $h=4$ from $II_h(1+x^2)$, splitting entries 1, 2, 4 at $0.26,0.2,0.21$. The other sides follow from entry 3 and $1-x\le1+x$. For III split pairs $(2,1),(3,1),(3,2),(4,1),(4,2)$ at $0.05,0.09,0.1,0.2,0.2$ respectively. All unlisted checks use the whole interval.
- For the all-red comparisons check $V_4-V_2,V_4-V_3$ with strengthened $V_4$ on $[0,1]$ and $(B-200/14)(V_4-V_2)-(B-12)(V_3-V_2)$ with ordinary $V_4$ on $[0.04,1]$, first cancelling $(1-v)(1+v)^4$. The ordinary $V_4$ is at least the strengthened one. Check $19D-V_h$ from the indicated cutoffs to 1 and the sloped upper bound on $[0.4,0.8]$. Check the three endpoint polynomials on $[0,0.04],[0.04,0.8],[0.04,0.38]$ respectively. For these all-red checks subtract $10^{-6}$ before expanding, except for the first endpoint polynomial, whose leading transformed coefficient is positive and where $v>0$.

## 4. Rounding the remaining hubs

Apply pair rounding on $H\setminus K$ while keeping the outside probability fixed. If all hubs are integral we already have the required loads. Otherwise let $i$ be the remaining fractional hub. Temporarily delete all hub-only edges through $i$, at most $\binom{|H|}{4}$ by erasing $i$ from each. Also mark $\min(B_0,\deg(i))$ of the original incident edges for deletion, allowing overlap. Since the original degree is at most $D$, the remaining degree is at most $(D-B_0)_+$. Both loads can only decrease. This reduction adapts Case 2 of the proof of Yang and Zeng, Lemma 2.2.

Write $x$ for the probability at $i$, $p$ for the outside probability and $q=1-p$. Subtract $1-\rho$ from each normalized load and divide by $\rho$. The results have the form
$$R(p)+x a(p),\qquad S(q)+(1-x)b(q).$$
The constant terms of $R,S$ are nonpositive by the hub-only bound. Every other coefficient is nonnegative and the degrees are at most five. The slopes $a,b$ have zero constant term. For $0<p<1$,
$$a(p)/p+b(q)/q\le32\tau.$$
On each remaining incident edge choose an outside vertex $j$, which exists after the deletions. Its factors $p,q$ cancel the respective denominators. After removing $i,j$ three vertices remain. Choose any one, say $\ell$. Each product is bounded by its factor at $\ell$, and the two factors sum to one. Summing over the edges and multiplying by $32/(\rho m)$ gives the inequality. See budget and rebias in **Assembly.lean**.

Let $M$ be the larger adjusted load. Initially $M\le1-L$. Suppose neither endpoint $x=0,1$ allows $M\le1$ at any $p$. Then $M>1$ on the entire boundary of the unit square, by monotonicity in $x$ on the other two sides. Its minimum $d$ satisfies $2/5<d\le1-L$. Otherwise, at a minimizer both $(1-x)a$ and $xb$ exceed $3/5$. Since
$$1/((1-x)p)+1/(xq)\ge8,$$
the slope budget would exceed $24/5$.

Choose $c$ strictly between one and the boundary minimum. Minimize $D(x)M(x,p)$ for $D(x)=d+4(c-d)x(1-x)$. Its value is at most $cd$ at a minimum of $M$, and exceeds $cd$ on the boundary. At the interior minimizer the two loads coincide at a value $f\ge d$. Otherwise a small change of $p$ would decrease the larger one, whose derivative in its own probability is positive.

Here **Crossing.lean** uses a local quadratic path. Let $A,C$ be the derivatives of the loads in their own probabilities and $U,T$ their second derivatives. Vary $x$ by $h$ and $p$ by $vh+uh^2/2$. Take
$$v=-(a+b)/(A+C),\qquad u=((T-U)v^2+2(b'-a')v)/(A+C).$$
Then the loads agree through second order. Their common first derivative is $F_1=a+Av$, and their common second derivative is $G=Uv^2+2a'v+Au$. The derivative test applied to the two products with $D$ forces
$$D'f+DF_1=0,\qquad -8(c-d)f+2D'F_1+DG\ge0.$$
Indeed, a nonzero common first derivative would lower both in one direction, and a negative common second derivative at zero first derivative would lower both locally.

The key estimate in curvature is
$$fG-2F_1^2\le(9/320)(a/p+b/q)^2\le(144/5)\tau^2.$$
For each positive exponent $j\le5$, $j(j-1)\le5(j-1)$, so $p^2U\le5(pA-f)$ and $q^2T\le5(qC-f)$. Also $pa'\ge a$ and $qb'\ge b$. Average the two formulas for $G$ with weights $w=C/(A+C)$ and $z=A/(A+C)$ to cancel the acceleration. Substituting these bounds, with $V=-fv/(pq)$, reduces the left side to at most
$$5(wz(a+b)-(wq^2+zp^2)V)V-2(waq+zbp)V-2(wa-zb)^2.$$
Put $J=zq+wp$, $N=2(wq-zp)J+3wz(q-p)$, $Y=wzpq$, $Z=a/p+b/q$ and $H=wq^2+zp^2$. Since $F_1=wa-zb$, the last expression equals
$$(3YZ-NF_1)V/J-5HV^2-2F_1^2.$$
Using $p+q=w+z=1$, expansion gives the determinant identity
$$
\begin{aligned}
20HJ^2-N^2/2-320Y^2
&=18(w^2-z^2)^2p^2q^2+30Y(wq-zp)^2\\
&\quad+20Ypq(w-z)^2+10Y(wp-zq)^2\\
&\quad+20wz(wp^2-zq^2)^2+\tfrac{15}2w^2z^2(q^2-p^2)^2\\
&\quad+40w^2z^2pq(q-p)^2\ge0.
\end{aligned}
$$
Indeed, $J^2$ times the difference between $9Z^2/320$ and the preceding upper bound is
$$\frac{(4JF_1+NV)^2}{8}+\frac{(160YV-3JZ)^2}{320}+\frac{V^2}{4}(20HJ^2-N^2/2-320Y^2).$$

The derivative test now gives
$$8(c-d)d^2\le D(fG-2F_1^2)\le c(144/5)\tau^2\le8cd^2(1-d).$$
The last step uses $d^2(1-d)\ge(18/5)\tau^2$, as follows. If $2/5<d\le9/10$, then
$$d^2(1-d)-81/1000=(9/10-d)(d^2-d/10-9/100)\ge0,$$
and $(18/5)\tau^2\le81/1000$. If $9/10<d\le1-L$, then
$$d^2(1-d)-L(1-L)^2=(1-L-d)(d^2-Ld-L(1-L))\ge0,$$
since $L\le0.1$. Dividing the resulting chain by $8d^2$ gives $c-d\le c(1-d)$, impossible for $d>0$ and $c>1$. Thus an endpoint works and each remaining expected count is at most $m/32$.

## 5. Final count and sharpness

Round all remaining vertices using section 1. The cost to each side is at most $(31/8)m^{4/5}$. Restoring the deleted edges costs at most
$$2B_0+\binom{|H|}{4}\le 2\binom{26}{5}+m^{4/5}/24\le m^{4/5}/8,$$
since $|H|\le m^{1/5}$ even after enlargement and $m^{1/5}>64$. This proves the explicit bound. Dividing the error by $m$ gives $4m^{-1/5}\to0$.

In the complete family on $n$ vertices some class contains at least $\lceil n/2\rceil$ vertices. It spans at least $\binom{\lceil n/2\rceil}{5}$ edges. This count is zero for $n<5$. For $n\ge8$ it is at least $(1/2-4/n)^5\binom n5$, by bounding the factors in the two falling factorials. The coefficient tends to $1/32$ and $\binom n5$ tends to infinity. Given any smaller $a$, take half the gap as a tolerance. Eventually the lower coefficient exceeds $a$ plus this tolerance, while the absolute sublinear correction per edge is below the tolerance. See explicit in **Assembly.lean** and asymptotic and sharp in **Rounding.lean**.
