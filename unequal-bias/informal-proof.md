# Why a common block suffices

## 1. Statement and examples

**Statement 1.** Let $r\ge3$, $1\le t\le n$, $0<p_i<1$, $q_i=1-p_i$ and $\sum_i q_i\ge5/2$. Require $|\bigcap_i X_i|\ge t$ whenever $X_i\in\mathcal F_i\subseteq 2^{[n]}$, allowing repeated sets. Write

$$
\mu_p(\mathcal F)=\sum_{X\in\mathcal F}p^{|X|}(1-p)^{n-|X|},
\quad w_i=q_i/p_i,\quad S_i(m,k)=\sum_{j=0}^k\binom mj w_i^j.
$$

The maximum of $\prod_i\mu_{p_i}(\mathcal F_i)$ is

$$
\max_{\substack{t\le m\le n,\ a_i\ge0\\\sum a_i=m-t}}\prod_i p_i^m S_i(m,a_i),
$$

over integers. Equality holds precisely when for some maximizing data and one $m$-set $C$ every $\mathcal F_i$ consists of all $X$ with $|C\setminus X|\le a_i$. Indeed these systems omit at most $m-t$ labels of $C$ in total. Counting the omitted labels in the block gives the displayed factors since labels outside it are free. The finite maximum exists because $m=t$ with zero caps is allowed. This proves attainment for every tie.

## 2. Passing to omissions

Complement each set. Every union of one omission set per row has size at most $u=n-t$. Give a set of size $j$ in row $i$ weight $w_i^j$ and write $N_i$ for the row's total. The original product is $\prod_i p_i^n N_i$. A model now consists of balls $|X\cap C|\le a_i$ with weights $(1+w_i)^{n-m}S_i(m,a_i)$.

[Cover](Unequal/Cover.lean) and [Induction](Unequal/Induction.lean) prove by induction on $n$ that if no model beats the product then the rows lie in such balls. This forces equality with every covering ball by positivity. The star model has positive weight, so every competing row is nonempty. An empty row makes the intersection constraint vacuous and the product zero. At $n=t$ only empty omissions are possible in a nonempty system.

Take downward closures and simultaneous right shifts. Closure preserves the union bound and can only increase weights. Each shift moves one label to a larger one when the destination set is absent. This preserves layer sizes, downward closure and the union bound. A sum of label positions increases at every effective shift, so the procedure stops. It suffices to cover the shifted rows. They must then equal the balls. [Reversal](Many/Reversal.lean) recovers a common block before each shift. The ambiguous case exchanges one block label and one outside label. At the cap layer, disjoint choices in any two rows must agree on the orientation, since otherwise filling the other caps would exceed the union bound. A third row and exchanges of adjacent cap sets force a common orientation. Downward closure recovers either the block or its swap. Finally a cover of the downward closures covers the original system.

## 3. The last label and the frequency bounds

Let $z$ be the largest ratio of present to absent section weights after deleting the last label. Downward closure gives $z\le1$. Take the present section in a maximizing row and absent sections elsewhere. Their union budget drops by one. Induction bounds the section product by a model on $n-1$ labels. Adding a free label to that model multiplies it by $\prod_i(1+w_i)$. Comparing with $\prod_iN_i$ and cancelling absent weights gives

$$
z\prod_i(1+w_i)\le\prod_i(1+zw_i),\qquad z\le g(z)=\prod_i(1-q_i+zq_i).
$$

At $z=1$ equality forces both sections to coincide in every row. Lift the inductive cover with a free label. Otherwise $z\le x$, where $g(x)=x$ and $0<x<0.108$. Indeed $g(0)>0$, $g(0.108)\le e^{-2.23}<0.108$, and convexity with $g(1)=1$ puts the graph below the diagonal between the small root and 1.

The weighted frequency of the last label is at most $A_i=xw_i/(1+xw_i)$. By shifting this bounds all frequencies. Put $B=\sum_i A_i$ and choose the integer $b_i$ so that $(b_i+1)(B-A_i)\le0.54<(b_i+2)(B-A_i)$. [Estimates](Unequal/Estimates.lean) proves

$$
 B<0.27,\quad A_i<0.224,\quad b_i\ge1,\quad
 w_i\le3(b_i+2),\quad w_i\le1.3b_i\ \text{if } b_i\le5. \tag{1}
$$

Here is how the estimates remain uniform in the number of rows. With $y=1-x$, the product $P$ over rows other than $i$ of $1-yq_j$ is at most $e^{-1.5y}\le x+y e^{-1.5}$. Since $P=x+yA_i$, this gives the individual bound. Also $P<0.263$, so $1-yq_i\le p_i/0.737$. The probability of exactly one success with parameters $yq_j$ for these other rows is $y(B-A_i)/(1-yq_i)\le1$, giving the coarse odds bound.

[Section](Unequal/Section.lean) treats all rows together or deletes a single row of omission probability $q$ (use $q=0$ when deleting none). Write $J$ for retained rows, $m_0=2.5-q$, $z_j=-\log(1-yq_j)$ and $L=\sum_J z_j$. Put $\ell(v)=v-1+e^{-v}$ and $h(v)=e^v-1-v$. Then $\sum_J\ell(z_j)\le L-ym_0$. Choose $v$ with $\ell(v)=L-ym_0$ in $[0,-\log x]$ by monotonicity and continuity. By continuity choose $0\le v'\le v$ with $\ell(v')=\sum_J\ell(z_j)$. Each $z_j\le v'$ since $\ell$ is strictly increasing on the nonnegative axis and the summands are nonnegative. If $v'=0$, all the terms vanish. Otherwise differentiation shows that $h/\ell$ increases on the positive axis. Sum $h(z_j)\ell(v')\le h(v')\ell(z_j)$, valid also at $z_j=0$, and divide by $\ell(v')>0$ to get $\sum_J h(z_j)\le h(v')\le h(v)$. Setting $1-yf=e^{-v}$ gives $0\le f\le1$ and

$$
x=(1-yq)(1-yf)e^{-y(m_0-f)},\qquad
\sum_J A_j\le (1-yq)e^{-y(m_0-f)}[f+(m_0-f)(1-yf)]. \tag{2}
$$

The rational certificate covers $f\in[0,1]$ by closed intervals. Starting at $y\ge223/250$, the identity improves this lower bound three times with downward rounding to multiples of $10^{-4}$. A reciprocal Taylor sum through degree ten bounds $e^{-z}$ from above for nonnegative $z$. Monotonicity and the maximum of the quadratic bracket at an endpoint bound the right side on each box. The kernel checks 200 intervals at $q=0$ for $B<0.27$. This implies $b_i\ge1$. For each $b=1,\ldots,5$, 40 intervals with $q\ge13b/(10+13b)$ give $\sum_J A_j<0.54/(b+2)$, impossible for $b=b_i$. This proves the remaining odds bound.

## 4. Using the entire union budget

Let $h_i=\min(A_i/0.54,0.30)$, so $\sum h_i\le1/2$. Call a set thin at rate $h$ if each nonempty suffix of length $j$ contains fewer than $hj$ of its labels. Let $k_i$ be the largest size of such a row member at rate $h_i$. The empty set qualifies and $k_i<nh_i$.

[Prefix](Many/Prefix.lean) gives a suffix of length $j\ge0$ for each tuple such that $j$ plus the sum of counts outside that suffix is at most $u$. The proof enlarges the union by moving a duplicate rightward when possible. Above the greatest unused label the suffix is already filled. If there is no duplicate outside it, that suffix works directly. The cut inequalities transfer back through the moves. For thin witnesses with rates summing to at most one this implies $\sum_i k_i\le u$.

[Rates](Unequal/Rates.lean) compares a row to the full ball of radius $k_i$. If no member above that rank is thin at rate $H\ge h_i$, those higher layers use the last label with frequency at least $H$. Group sets by their longest suffix of density at least $H$. Right shifts within that suffix preserve the group when moving to the last label, so its degree dominates the suffix average. In lower layers the last-label frequency is at least rank divided by $n$. Subtract the weight using that label divided by $H$ from total weight. Bounding the positive contributions by full layers yields, with $v_i$ the ball's last-label frequency,

$$
\frac{N_i}{S_i(n,k_i)}\le\frac{H-v_i}{H-A_i}.
$$

[Budget](Unequal/Budget.lean) first disposes of $k_i=0$. The comparison gives $N_i\le4$, and a singleton would force last-label frequency at least $w_i/4>A_i$. Thus the row is trivial. Some cap is positive because at $n>t$ the star beats unit weight.

If $d=u-\sum k_i>0$, increase the test rates to $H_i=h_i+1/(2(d+1))$. At most $d$ rows have a larger thin witness at the increased rate. Otherwise choose $d+1$ of them, keeping the old witnesses elsewhere. Their total rate is at most one and their sizes exceed the budget. Select as many positive caps as possible up to $d$, including every exceptional row, and raise those caps by one.

For a selected row the successive ball comparison and the rate estimate at $h_i$ give

$$
\frac{N_i}{S_i(n,k_i+1)}
\le\frac{2v_i(h_i-v_i)}{(h_i-A_i)w_i(1-v_i)}<0.30.
$$

The final quadratic estimate splits according to which term defines $h_i$, using $A_i=xw_i(1-A_i)$ and (1). If all positive caps were selected, the other ratios are one. Otherwise exactly $d$ were selected and the remaining ratios are at most $\exp(2(d+1)A_i)$ by the increased rate test. Their combined product with the selected ratios is below $0.30^d e^{0.54(d+1)}<1$. Either way the raised balls beat the rows, impossible since unused budget can be assigned to any row to obtain admissible data at $m=n$. Thus $\sum_i k_i=u$.

## 5. Controlling sets above the caps

Fix row $i$ and abbreviate $A=A_i$, $w=w_i$, $b=b_i$, $k=k_i$, $Q=k/(n-k)$. Write $E_s$ for the number of members at rank $k+s$, $s\ge1$. The other thin witnesses have combined rate at most $1/(b+1)$ by (1). The suffix test applied with a member of rank $k+s$ forces some suffix of length $j$ in which its count exceeds $s+bj/(b+1)$. Thus $j>(b+1)s$ and twice the count minus $j$ exceeds $(b+1)s$. Toggle the shortest suffix where this happens. The excess there is exactly $(b+1)s+1$, and the first opposite hit recovers the suffix. This injects the layer into rank $k-bs-1$. If $k\le bs$ the layer is empty. By successive binomial ratios,

$$
 e_s=\frac{w^sE_s}{\binom nk}\le Q(wQ^b)^s.
$$

[Numbers](Unequal/Numbers.lean) uses $k<nh_i$ and (1) to show $Q\le10h_i/7$, $Q/w\le0.24$ and $wQ^b\le0.31$. For the last bound check $1\le b\le5$ separately and use decay of $3(b+2)(3/7)^b$ thereafter. Let $f_i=N_i/S_i(n,k_i)$. Summing the reflection bound gives $f_i\le \exp(31Q/69)$. Since $\sum h_i\le1/2$, the product of the other ratios is at most $1.38$. The full product is at least one by model comparison.

For $k\ge2$, the mean rank is at most $nA$ by the frequency bound. Summing the positive distances below $k$ over the full ball bounds the deficit, with mean distance at most $Q/(w-Q)$ by successive weight ratios. Since $1/f_i\le1.38$, we get $k-nA\le1.38Q/(w-Q)$ and hence $k\le1.28nA$. For $k=1$ there are no extras, and the last singleton gives $w\le A(1+nw)$, enough because $A/w\le0.108$. The bound is immediate at zero.

Let $\delta_j$ be the missing fraction at rank $k_j$ and $D_i=\sum_{j\ne i}\delta_j$. For $k\ge2$ take disjoint blocks of the other cap sizes. [Tuples](Unequal/Tuples.lean) applies four independent uniform permutations to this tuple. The expected uncovered fraction is $(1-S)^4$, where $S=\sum_{j\ne i} k_j/n$. With $R=(k+1)/n$, the probability that at least $k+1$ points remain is at least $((1-S)^4-R)/(1-R)$. This is at least $0.15$ by $S\le1.28(0.27-A)$, $R\le1.92A$ and the tangent to the fourth power at $0.7$.

On success choose a $(k+1)$-subset of the uncovered part. By symmetry the sampled set is uniform on that layer. If it belongs to the row then every tuple has a missing member, since otherwise the union exceeds $u$. The probability of four such failures is at most $D_i^4$ by the union bound and independence. Lean expresses this argument by finite sums invariant under a common permutation. Downward closure and the local LYM inequality make higher layer densities no larger. Comparing binomial coefficients upwards yields

$$
e_s\le (D_i^4/0.15)(w/Q)^s.
$$

[Transfer](Unequal/Transfer.lean) sums these competing geometric bounds. Put $X=wQ^b$, $Y=\min(X,Q/w)$, $U=QX$, $V=(D_i^4/0.15)(w/Q)$ and $C=(1-X)2.2A D_i$. Then $e_{j+1}\le\min(UX^j,V/Y^j)$. The improved rank bound gives $Q\le1.28A/(1-1.28A)$. With $A\le0.27b/(b+2)$ from (1), one checks

$$
X^3\le Y,\qquad U^3V\le C^4,\qquad (1+Y)^4(UX)^3V/Y\le C^4.
$$

Lean checks the five small lengths separately and uses $Q\le0.402$, $Q\le1.8A$ and the geometric decay of the fourth-power bounds for $b\ge6$. The [geometric lemma](Many/WeightedGeometric.lean) now bounds $(1-X)\sum_s e_s$ by $C$. It sums the decreasing tail outright, carrying the increasing terms forward until the bounds cross. Convexity of a fourth power on that interval reduces the check to its two endpoints. This argument includes $D_i=0$. The extra weight divided by the ball weight is therefore at most $2.2A_iD_i$. For $k\le1$ reflection already rules out extras.

## 6. Equality and the maximum

[Excess](Unequal/Excess.lean) charges missing sets against this gain. The top layer accounts for at least $1-Q/w\ge0.76$ of each ball. With $D=\sum_i\delta_i$, the arithmetic–geometric mean inequality gives

$$
r\le\sum_i f_i\le r-0.76D+2.2BD.
$$

Since $2.2B<0.594$, all deficits vanish. The extra-weight bounds then rule out every member above its cap. This supplies the desired full-block cover. The free-label step, shift reversal and positivity from §§2–3 give exact equality in the original rows when no model beats them. Otherwise a model strictly improves their product. Finally [Main](Unequal/Main.lean) restores the positive normalization, chooses a maximizing pair of block size and caps, and combines the upper bound with the examples in §1.
