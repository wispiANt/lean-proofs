# Maximum products at positive drift

## 1. Statements

Let $r\ge2$, $1\le t\le n$ and $0<p_i<1$ for $1\le i\le r$. Write $q_i=1-p_i$, $w_i=q_i/p_i$ and

$$
\mu_p(\mathcal F)=\sum_{X\in\mathcal F}p^{|X|}(1-p)^{n-|X|},\qquad
S_i(m,k)=\sum_{j=0}^k\binom mj w_i^j .
$$

Families $\mathcal F_1,\ldots,\mathcal F_r\subseteq2^{[n]}$ are cross-$t$-intersecting if $|\bigcap_iX_i|\ge t$ for every choice $X_i\in\mathcal F_i$. Suppose the **drift** $\delta=\sum_iq_i-1$ satisfies $\delta\ge\varepsilon>0$ and put

$$
H=\left\lceil\frac{100r^5}{\min(\varepsilon,1)^2}\right\rceil .
$$

A **block** is given by an $m$-set $C$ with $t\le m\le n$ and integer caps $a_i\ge0$ of sum $m-t$. Its row $i$ consists of all $X$ with $|C\setminus X|\le a_i$. At most $m-t$ labels of $C$ are omitted in total, so a block is admissible. Its product is $\prod_ip_i^mS_i(m,a_i)$. The **support** of a tuple is the set of labels whose insertion changes membership in some row. A **maximizer** is an admissible tuple of largest product.

**Statement 1** (`CrossMany.formula`). The maximum is the largest value on a list consisting of the blocks and the table entries on at most $H^{102}$ labels. The maximizers are exactly the listed tuples of that value. A table entry on $s$ labels, $t\le s\le n$, is a tuple of nonempty families $\mathcal A_i\subseteq2^{[s]}$ of omitted sets. The first $r-1$ are closed under subsets, and $\mathcal A_r$ consists of all sets whose union with every choice from the others has size at most $s-t$. Its value is $\prod_i\sum_{X\in\mathcal A_i}q_i^{|X|}p_i^{s-|X|}$. Embed the $s$ labels in $[n]$ and leave all other labels free.

**Statement 2** (`CrossMany.theorem_one`). Every maximizer has support at most $H\max(H^5,Ht)$. A maximizer that is not a block has support at most $H^{102}$. If $t\ge H^{100}$, the maximum is the largest block value and the maximizers are exactly the blocks of that value.

**Statement 3** (`CrossMany.window`). Let $\theta\in(0,1)$ satisfy $\theta=\prod_i(p_i+q_i\theta)$ and put

$$
A_i=\frac{q_i\theta}{p_i+q_i\theta},\qquad B=\sum_iA_i .
$$

If a block of length $m$ has the largest value among blocks, then $m\le t/(1-B)+H^6$, and either $m=n$ or $m\ge t/(1-B)-H^6$. At a fixed length $m$ and total $m-t$, caps $a$ are optimal exactly when each ratio $S_j(m,v)/S_j(m,v-1)$ with $a_j<v\le m$ is at most each ratio $S_i(m,u)/S_i(m,u-1)$ with $1\le u\le a_i$.

**Statement 4** (`CrossMany.proposition14`). There is exactly one such $\theta$, and $B<1$. If a maximizer has support of size $s$, then

$$
s<\frac{t+r/(1-\theta)}{1-B}\le\frac{1+\delta}{\delta}\left(t+r\Bigl(1+\frac1{2\delta}\Bigr)\right).
$$

Moreover, let $a_i$ be the least $k$ for which a binomial variable with parameters $s,q_i$, conditioned to be at most $k$, has mean above $sA_i$. These exist, $1\le a_i\le s$, and $\sum_ia_i>s-t$. No lower bound on the drift beyond positivity is needed here.

**Example.** Blocks alone do not suffice for small $t$. Take $r=2$, $t=1$, $n=3$, $p=(2/5,59/100)$, so $\delta=1/100$. Let $\mathcal F_1$ be the sets that contain label 1 or have at least two labels and $\mathcal F_2$ those that contain label 1 and have at least two labels. They are cross-intersecting with product $0.496\cdot0.490821=0.243447216$. Up to relabeling the common set, the six choices of length and caps give products $0.236$ at $m=1$, $0.222784$ and $0.133104$ at $m=2$, and $0.161017136$, $0.223006784$ and $0.059589056$ at $m=3$.

The proof of Statements 3 and 4 is short and occupies §§2–4. Statement 1 follows from Statement 2 in §5. The rest proves the block classification for $t\ge H^{100}$.

## 2. The root and the rates

Put $g(x)=\prod_i(p_i+q_ix)=\prod_i(1-(1-x)q_i)$. Then $g(0)>0$, and at $x=1-h$ with $h=\delta/(2(1+\delta))$ the bound $g(x)\le e^{-h(1+\delta)}$ gives $g(x)<x$. Continuity supplies a root $\theta$. [Root](CrossMany/Root.lean) shows that $z<1$ and $z\le g(z)$ imply $z\le\theta$. Indeed, for $z>\theta$ write $1-z=\lambda(1-\theta)$ with $0<\lambda<1$. The product over the rows other than one lies on or below its chord, and multiplying by the remaining linear factor makes the comparison strict because $r\ge2$. Uniqueness follows. From $\theta\le e^{-(1-\theta)(1+\delta)}$ and $x\le\sinh x$ at $x=-\log\theta$,

$$
\frac1{1-\theta}\le1+\frac1{2\delta}.
$$

To bound $B$, put $h=1-\theta$, $b_i=1-hq_i$, $U_i=\prod_{j<i}b_j$ and $V_i=\prod_{j>i}b_j$. Telescoping gives $\sum q_iU_i=\sum q_iV_i=(1-\theta)/h=1$, while $A_i=q_iU_iV_i$. Since $U$ decreases and $V$ increases, [Covariance](CrossMany/Covariance.lean) obtains

$$
(1+\delta)B=\Bigl(\sum q_i\Bigr)\Bigl(\sum q_iU_iV_i\Bigr)\le1 .
$$

So $B<1$ and $1/(1-B)\le(1+\delta)/\delta$. In particular $r$, $1/(1-\theta)$ and $1/(1-B)$ are at most $H$. [Gaps](CrossMany/Gaps.lean) also proves

$$
B\le1-\frac{10r}H,\qquad A_i\le\Bigl(1-\frac{10r}H\Bigr)q_i,\qquad \sum_{j\ne i}A_j\le p_i. \tag{1}
$$

The last inequality says that the probability of at most one success among independent trials with failure probabilities $b_j$, $j\ne i$, is at most one. Here $H\ge3200$ and $H\ge100r^5$.

## 3. Bounded support

**Sections.** Adding all supersets keeps a tuple admissible, and each added set has positive measure. Hence each row of a maximizer is closed under supersets. Taking just the full set in each row gives positive product, so every maximizing row is nonempty. Fix a label $x$ of the support and a row $i$. Replace row $i$ by $\{X:X\setminus x\in\mathcal F_i\}$ and every other row by $\{X:X\cup x\in\mathcal F_j\}$. This tuple is admissible. Write $E_i,L_i$ for the measures of the upper and lower sections, respectively, and $Z$ for the maximum product divided by $\prod_i E_i$. Each such competitor gives $L_i/E_i\le Z$. At a support label at least one upper section strictly increases the corresponding row measure, so $Z<1$. Splitting each measure gives $Z=\prod_i(p_i+q_i L_i/E_i)\le g(Z)$. Thus $Z\le\theta$, and [Sections](CrossMany/Sections.lean) concludes

$$
\mu_{p_i}\{X\in\mathcal F_i:x\notin X\}\le A_i\,\mu_{p_i}(\mathcal F_i). \tag{2}
$$

**Comparison with a ball.** Let $C$ be the support, $s=|C|$, and let $W_k$ be the measure of $\{X:|C\setminus X|\le k\}$. Since $k\le|C\setminus X|+\#\{j<k:|C\setminus X|\le j\}$, summing over $\mathcal F_i$ and using (2) yields

$$
(k-sA_i)\,\mu_{p_i}(\mathcal F_i)\le\sum_{j<k}W_j=(k-\operatorname{mean}_k)W_k,
$$

where $\operatorname{mean}_k$ is the conditional mean in Statement 4. If it exceeds $sA_i$, then $\mu_{p_i}(\mathcal F_i)<W_k$ strictly ([Comparison](CrossMany/Comparison.lean)). The mean at $k=s$ is $sq_i>sA_i$ and at $k=0$ is zero, so the least crossing $a_i$ exists and lies in $[1,s]$. If $\sum a_i\le s-t$, the balls with radii $a_i$ on $C$ would be admissible and beat every row. So $\sum a_i>s-t$. Here $s\ge t\ge1$, since $X_i\cap C\in\mathcal F_i$ whenever $X_i\in\mathcal F_i$.

**Overshoot.** While the conditional mean at $k$ is at most $sA_i$, consecutive partial sums satisfy $S_i(s,k-1)\le\theta S_i(s,k)$. Their geometric sum shows $k+1\le sA_i+1/(1-\theta)$ ([Tails](CrossMany/Tails.lean)). Hence $a_i\le sA_i+1/(1-\theta)$, and

$$
s-t<\sum_ia_i\le sB+\frac r{1-\theta}.
$$

[Practical](CrossMany/Practical.lean) rearranges this and inserts §2, which proves Statement 4. It also gives $s<Ht$, hence the first bound of Statement 2.

## 4. Lengths and caps of the best blocks

For a block on $m$ labels let $v_i(m,a)$ be the frequency with which row $i$ omits a fixed block label. It equals the conditional mean divided by $m$, so $\sum_iv_i(m,a)\,m\le\sum a_i$. For a vector $A$ of numbers in $[0,1)$ put $\sigma_i(A)=A_i\prod_{j\ne i}(1-A_j)$, the probability of a single success in place $i$. Pascal's rule shows that raising $m$ by one and cap $i$ from $a_i$ to $b_i=a_i+1$ changes the block value by the factor

$$
\frac{\sigma_i(A)}{\sigma_i(v(m+1,b))}. \tag{3}
$$

**Contraction lemma.** If $e\ge0$, $0\le A_i<1$, $\sum A_i\le1$, $v_i<1$ and $\sigma_i(A)\le(v_i+e)\prod_{j\ne i}(1-v_j)$ for all $i$, then $(1-\sum A_i)\sum_i(A_i-v_i)^+\le re$. To see this, write $d_i=(A_i-v_i)^+$. Then $\prod_{j\ne i}(1-A_j)/(1-v_j)\ge1-\sum_{j\ne i}d_j/(1-A_j)$, so $d_i\le e+A_i\sum_{j\ne i}d_j/(1-A_j)$. Sum over $i$ ([Contraction](CrossMany/Contraction.lean)).

Let $(m,a)$ be best among all blocks. Removing one label and one unit from a positive cap cannot increase the value, so (3) gives $\sigma_i(v)\le\sigma_i(A)$. This is trivial for a zero cap. The lemma with $e=0$ gives $v_i\le A_i$ for every $i$. The overshoot estimate of §3 then bounds $m-t=\sum a_i$ by $mB+r/(1-\theta)$ and yields the upper bound on $m$. If $m<n$, adding one label and one unit to cap $i$ cannot increase the value, and that frequency at the new cap is at most $v_i(m+1,a)+1/(m+1)$. The lemma with the roles exchanged gives

$$
(1-B)\bigl((m+1)B-(m-t)\bigr)\le r,
$$

the lower bound ([Marginal](CrossMany/Marginal.lean), [Window](CrossMany/Window.lean)).

For fixed $m$, the ratios $S_i(m,j)/S_i(m,j-1)$ strictly decrease for $1\le j\le m$. Moving one unit between rows shows that optimal caps are ordered as in Statement 3. Conversely, if caps are ordered, choose a number $R$ between the ratios used and those not used. Every other vector of the same total then has product at most that of $a$, because each used ratio is at least $R$ and each unused one at most $R$. All ties are included ([Prices](CrossMany/Prices.lean)).

## 5. The list and the reduction to large $t$

Embed the support of a maximizer as $[s]$ and take complements within it. All other labels are free, so the measures agree. The resulting rows are closed under subsets, their unions have size at most $s-t$, and the last row contains every compatible set since otherwise it could be enlarged. This is a table entry. Conversely every entry and every block is admissible with the stated value. Tuples on $[n]$ are finite in number, so a maximizer exists. This proves Statement 1 from Statement 2 ([Table](CrossMany/Table.lean)).

Suppose every maximizer is a block when $t\ge H^{100}$. Then Statement 2 holds: attainment and both directions of equality follow because each block is admissible with its stated value. For $t<H^{100}$ the bound $s<Ht$ of §3 gives $s\le H^{101}\le H^{102}$ ([Reduction](CrossMany/Reduction.lean)).

It remains to treat $t\ge H^{100}$. Complement all sets, so that every union of one set per row has size at most $n-t$, and give a set of size $j$ in row $i$ weight $w_i^j$. Blocks become balls $\{X:|X\cap C|\le a_i\}$. We prove by induction on $n$ that a tuple whose product is at least that of every block lies in the balls of one block. Positivity of the weights then gives equality.

At $n=t$ only the empty set can occur. In general pass to closures under subsets and then apply simultaneous right shifts, which replace a label by a larger one whenever the result is absent. These steps preserve the union bound and do not decrease any row weight. [Reversal](Many/Reversal.lean) recovers a common block before each shift. Although reversal also admits a three-row argument, [Induction](CrossMany/Induction.lean) uses $t\ge2$ for every $r\ge2$. The spare label connects the possible orientations for two rows. Agreement then propagates to every row.

Assume the claim fails and take the least dimension. We obtain an **obstruction**: a tuple $G$ of nonempty, right-shifted families closed under subsets on $M=n+1$ labels. The claim holds on $n\ge t$ labels, unions in $G$ have size at most $M-t$, the product of its weights is at least that of every block, and no block contains it. From here to §13 we derive a contradiction from $M>t\ge H^{100}$. Write $N_i$ for the weight of $G_i$ and $S_i(k)=S_i(M,k)$.

## 6. The last label and sparse caps

Let $\alpha_i$ be the frequency of the last label in $G_i$. Take the section of row $i$ containing the last label and the sections of the other rows avoiding it. Their union budget drops by one, so induction bounds their product by a block on $n$ labels. Here the largest ratio $z$ of present to absent section weights over all rows satisfies $z\le g(z)$. If $z=1$, the cover on $n$ labels lifts with a free label, against the choice of $G$. Therefore $\alpha_i\le A_i$. Compare the same sections with a best block on $n$ labels, use (3) and apply the contraction lemma. This gives ([Last](CrossMany/Last.lean))

$$
M\sum_i\alpha_i\le M-t+rH. \tag{4}
$$

Call a set **thin** at slope $c$ if each nonempty final segment of length $j$ contains fewer than $cj$ of its labels. Put $\ell_i=A_i+1/H$, so $\sum\ell_i\le1-9r/H$ by (1). Let $a_i$ be the largest size of a member of $G_i$ that is thin at slope $\ell_i$. The empty set qualifies. For right-shifted families, thin members with slopes summing to at most one have total size at most $M-t$ ([Prefix](Many/Prefix.lean), [Rates](Unequal/Rates.lean)). So $\sum a_i\le M-t$ and $a_i<\ell_iM$.

Write $R_i=N_i/S_i(a_i)$, and let $v_i$ be the last-label frequency in the ball of radius $a_i$. Members above $a_i$ are not thin. Group them by their longest segment of density at least $\ell_i$. Right shifts inside that segment preserve the group, so such members use the last label with frequency at least $\ell_i$. In a lower layer $j$ the frequency is at least $j/M$. [Shadow](CrossMany/Shadow.lean) keeps the weight $h_i$ missing from layer $a_i$ and obtains

$$
R_i(\ell_i-\alpha_i)+\frac{h_i}{S_i(a_i)}\Bigl(\ell_i-\frac{a_i}M\Bigr)\le\ell_i-v_i. \tag{5}
$$

Consequently $R_i\le H$. The balls of radii $a_i$ on all labels are a block after adding any unused budget to one cap, so $\prod_iR_i\ge1$ and $R_i\ge H^{-(r-1)}$ ([Sparse](CrossMany/Sparse.lean)).

## 7. The caps are nearly exact

Some row $b$ has $A_b+10/H\le q_b$, since otherwise $\sum q_i<B+10r/H\le1$. For this row $S_b(k)\le(1-1/H)S_b(k+1)$ at all $k<a_b+H^3$. Adding unused budget to $a_b$, or moving $H^3$ units from another cap to $a_b$, cannot give a block of larger product than $G$. Since $2H^r\cdot H^r(1-1/H)^{H^3}<1$, this proves

$$
M-t-\sum a_i<H^3,\qquad a_i-Mv_i\le2H^3,\qquad a_i\le M\alpha_i+2H^3
$$

([Trade](CrossMany/Trade.lean), [Deficit](CrossMany/Deficit.lean), [Crude](CrossMany/Crude.lean)). With (4), $M(\alpha_i-v_i)\le H^5$. Now (5) and $\ell_i-\alpha_i\ge1/H$ give $R_i\le1+H^6/M$. Together with $\prod R_i\ge1$,

$$
\prod_iR_i\le1+\frac{2H^7}M,\qquad R_i\ge1-\frac{2H^7}M .
$$

Repeating the exchange with a single unit makes the budget exact. [Near](CrossMany/Near.lean) and [Relative](CrossMany/Relative.lean) conclude

$$
\sum_ia_i=M-t,\qquad S_i(a_i)\le2H\binom M{a_i}w_i^{a_i},\qquad \ell_i-\frac{a_i}M\ge\frac1{2H},\qquad t\ge\frac MH,
$$

$$
\sum_{j\ne i}\frac{a_j}M\le p_i\Bigl(1+\frac{H^6}M\Bigr). \tag{6}
$$

The factor $p_i$ in (6) comes from the last part of (1), with an exchange that raises cap $i$ and lowers cap $j$ to control the error relative to $p_i$. By (5) the fraction of $a_i$-sets missing from $G_i$ is at most $H^{11}/M$.

Let $\mathrm{loss}_i$ be the weight of sets of size at most $a_i$ missing from $G_i$, divided by $S_i(a_i)$, and $\mathrm{gain}_i$ the weight of members larger than $a_i$, divided by $S_i(a_i)$. Then $R_i=1+\mathrm{gain}_i-\mathrm{loss}_i$. From $\sum\log R_i\ge0$ we get $\sum\mathrm{loss}_i\le\sum\mathrm{gain}_i$. Put $T=\sum_i(\mathrm{gain}_i+\mathrm{loss}_i)$. It is positive, for otherwise $G$ lies in the balls. [Mass](CrossMany/Mass.lean) proves

$$
0<T\le\frac{H^{14}}M .
$$

The missing fraction of layer $a_i$ is at most $2H\,\mathrm{loss}_i$. Call a set of size $a_i+t$ **bad** for row $i$ if it contains a member of $G_i$ of size $a_i+1$, and let $\eta_i$ be the fraction of bad sets. The complement of a bad set has $\sum_{j\ne i}a_j$ labels. Split it uniformly into sets of sizes $a_j$. If all of them belonged to their rows, the union would have size at least $M-t+1$. Thus ([Bad](CrossMany/Bad.lean))

$$
\eta_i\le2HT\quad\text{and}\quad\eta_i\le H^{-10}. \tag{7}
$$

## 8. An estimate for members above the cap

Fix a row, drop its index and write $d=a+t$ and $\omega=1-d/M$, the density of the complement of a $d$-set. If $\omega=0$, any member above the cap makes the only $d$-set bad, contrary to (7). Otherwise put $c=(1+H^{-2})\omega$.

**Random sets.** The complement of a uniform $d$-set is thin at slope $c$ with probability at least $1/(H^2+1)$. In fact the sets of size $M-d$ that are not thin use the last label with frequency at least $c$, whereas the whole layer does so with frequency $\omega$ ([Ballot](CrossMany/Ballot.lean)). When the complement is thin, the $d$-set has more than $(1-c)s$ labels in every nonempty final segment of length $s$.

**Domination.** Let $X\in G_i$ with $|X|>a$ and let $Y$ be a set such that

$$
|X\cap I|+a+1\le|Y\cap I|+|X|
$$

for every nonempty final segment $I$. Then $Y$ contains a member of size $a+1$. While $|X|>a+1$ delete its largest label. At $|X|=a+1$ move labels of $X\setminus Y$ to the right into $Y$. Both operations stay in the family ([Dominance](CrossMany/Dominance.lean)).

**Last crossing.** Write $I_s$ for the final segment of length $s$. Take the largest $k\ge1$ with $|X\cap I_k|+a+1\ge (1-c)k+|X|$. Without such a crossing every $d$-set with thin complement would be bad, contradicting (7). The full length is excluded by $a+1<(1-c)M$. Strict inequality in the opposite direction at $k+1$ gives $j+a+1=z+|X|$ for $j=|X\cap I_k|$ and $z=\lceil(1-c)k\rceil$.

For each $d$-set $Y$ with thin complement choose a $j$-subset of $I_k$ nested with $Y\cap I_k$. Permute the two sets together within $I_k$. The chosen subset is now uniform and has at most $j-z$ labels outside the permuted $Y$, since $j\ge z$ and $|Y\cap I_k|\ge z$. If it is a pattern of a member with last crossing $k$, this gives domination on every shorter segment for the corresponding member. Longer segments are unchanged and satisfy domination by the choice of $k$. Thus the permuted $Y$ is bad. Averaging over uniform $Y$ and permutations, the chance of a thin complement times the fraction of occurring patterns is at most $\eta$. [Inside](CrossMany/Inside.lean) and [Coupling](CrossMany/Coupling.lean) deduce that at most $(H^2+1)\eta\binom kj$ patterns of $j$ labels occur for members with last crossing $k$. The size of $X$ is determined by $k$ and $j$, and $X$ has $b=a+1-\lceil(1-c)k\rceil$ labels outside. So the members with last crossing $k$ have weight at most

$$
(H^2+1)\,\eta\binom{M-k}bw^b(1+w)^k. \tag{8}
$$

**Interior crossings.** We have $1<z<k$. If $z=k$, the full pattern occurs, contradicting $(H^2+1)\eta<1$. If $z=1$, then $k\le2H$ since $1-c\ge1/(2H)$. For a $Y$ with thin complement, sending one specified label of $Y\cap I_k$ to the last position gives domination on all shorter nonempty segments, since $|X|-a-1=j-1$. This event has probability $1/k$, forcing $1\le (H^2+1)\eta k$, again impossible. Hence $a\ge z-1\ge1$ and $ck\ge1$ ([Interior](CrossMany/Interior.lean)).

**Summing over the crossings.** All these members have more than $a$ labels. By (6), $w$ is at most $Q/(1-Q)$, where $1-Q=\omega/(1+H^6/M)$, so first raise $w$ to $Q/(1-Q)$ in the actual family weight divided by $w^a$. Each exponent is positive. Only then use (8) at these raised odds and compare with $\binom Maw^a$. Put $\beta=a/(M-1)$ and $z=\lceil(1-c)k\rceil$. The inequalities $\binom{M-k}b\binom{k-1}j\le\binom{M-1}{b+j}$ and the mode of a binomial variable with success probability $\beta$ bound the quotient by $(H^2+1)\eta\,k(1+w)$ times

$$
\Bigl(\frac\beta Q\Bigr)^{z-1}\Bigl(\frac{1-\beta}{1-Q}\Bigr)^{k-z}.
$$

By $t\ge M/H$ we have $Q-\beta\ge99/(100H)$. For $k\ge H^3$ the quotient $(z-1)/(k-1)$ is close enough to $Q$ for the last expression to be at most $e^{-k/(4H^2)}$. For $k<H^3$ and $a/M\le H^{-40}$ it is at most $H^{-36}$ ([Tilt](CrossMany/Tilt.lean), [Bias](CrossMany/Bias.lean), [Short](CrossMany/Short.lean)). The crossing satisfies $k\ge H^3$ in each of these cases: $|X|>a+H^3$, or $\eta\le2^{-2H^3}$, or $\omega\le H^{-4}$. The first holds since $|X|\le a+k$, the second since at least one pattern occurs among at most $(H^2+1)\eta2^k$, the third since $ck\ge1$. Since $c\le2(1-Q)$ and $ck\ge1$, the raised $1+w$ is at most $2k$. The prefactor apart from $\eta$ is at most $4H^2k^2$. After factoring out $\eta$, the short terms cost at most $4/H^{28}$ each in the small-cap regime and the long terms at most $\exp(-k/(8H^2))$ each. Summing over $k$ gives the following conclusion ([Summation](CrossMany/Summation.lean), [Suffix](CrossMany/Suffix.lean)).

**Suffix estimate.** The members with $|X|>a$ for which $|X|>a+H^3$, or $\eta\le2^{-2H^3}$, or $a/M\le H^{-40}$, or $\omega\le H^{-4}$, have total weight at most $H^{-20}\eta\binom Maw^a$.

By (7) all such members together contribute at most $T/H^{17}$ to $\sum\mathrm{gain}_i$ ([Discard](CrossMany/Discard.lean)). Since the gains are at least $T/2$, this has three consequences.

* $T>2^{-3H^3}$, as otherwise the second case applies in every row.
* Call row $i$ **active** if $a_i/M>H^{-40}$. Some active row has $\sum_{j\ne i}a_j/M>H^{-4}$. Hence $p_i\ge1/(2H^{40})$ for every $i$ by (6).
* Up to $T/H^{17}$ the gains come from members of active rows of size at most $a_i+H^3$.

These are proved in [Discard](CrossMany/Discard.lean) and [Working](CrossMany/Working.lean).

## 9. A local product model

For a cap $a_i\ge1$ put $u_i=S_i(a_i-1)/S_i(a_i)$, and $u_i=0$ if $a_i=0$. Let $\kappa=\min(\theta,\max_iu_i)$, $\lambda=-\log\kappa$ and

$$
\beta_i=\frac{q_i\kappa}{p_i+q_i\kappa}.
$$

Then $0<\kappa\le\theta$ and $1-\kappa\ge1/(2H)$. Exchanging one unit between two caps shows that the numbers $u_i$ and their successors nearly agree. More precisely $\min(\theta,u_i)\le\kappa\le(1+2H^7/M)S_i(a_i)/S_i(a_i+1)$. Since $\kappa\le\theta$, continuity and uniqueness of the root give $\kappa\le g(\kappa)$, which is equivalent to

$$
\prod_i\bigl(1+\beta_i(e^\lambda-1)\bigr)\le e^\lambda. \tag{9}
$$

[Parameter](CrossMany/Parameter.lean), [Backward](CrossMany/Backward.lean) and [Beta](CrossMany/Beta.lean) also show $|\beta_i-a_i/M|\le H^9/M$. For active rows $\beta_i\ge1/(2H^{40})$ and $1-\beta_i\ge1/(2H)$, and the share of layer $a_i$ in $S_i(a_i)$ is $(1-\kappa)(1+O(H^{55}/M))$.

Let $k\le H^{18}$ and consider the last $k$ labels. Fix a pattern of $b$ labels there and a size $j$ with $|j-a_i|\le H^{18}$. For an active row the sets with this pattern and size have weight, divided by $S_i(a_i)$,

$$
\binom{M-k}{j-b}\frac{w_i^j}{S_i(a_i)}
=\bigl(1+\vartheta\bigr)\,\beta_i^b(1-\beta_i)^{k-b}(1-e^{-\lambda})e^{\lambda(j-a_i)},\qquad|\vartheta|\le H^{-10}. \tag{10}
$$

[LogAtom](CrossMany/LogAtom.lean) compares logarithms of factorials near $M\beta_i$ and $M(1-\beta_i)$, and [Calibration](CrossMany/Calibration.lean) checks its hypotheses using $M\ge H^{100}$. Summing (10) over consecutive sizes telescopes. If $D$ is an integer function of the pattern with $|D|\le H^{18}$, then the sets of size in $(a_i,a_i+D]$ have weight at most $1+H^{-10}$ times $U$, and those of size in $(a_i+D,a_i]$ at least $1-H^{-10}$ times $V$, where

$$
U=\mathbb E_{\beta_i}(e^{\lambda D}-1)^+,\qquad V=\mathbb E_{\beta_i}(1-e^{\lambda D})^+ .
$$

The expectation includes each of the $k$ labels independently with probability $\beta_i$ ([Segment](CrossMany/Segment.lean)).

## 10. Height functions

Fix $k<H^{18}$ and let $I$ be the last $k$ labels. Call a set **slim** in row $i$ if, once $I$ is removed, it is thin at slope $\ell_i$ on the remaining labels. For an active row and $x\subseteq I$ let $D_i(x)$ be the largest value of $|X|-a_i$ over slim members with $|X|\le a_i+H^3$ and $X\cap I=x$, or $-rH^3$ if that is larger or there are none. For the other rows put $D_i=0$. [Proposal](CrossMany/Proposal.lean) proves two properties.

* Adding a label to $x$ does not decrease $D_i$ and raises it by at most one. For the first part shift a label from outside $I$ to the new one. For the second delete the new label.
* If $x_1,\ldots,x_r\subseteq I$ are pairwise disjoint, then $\sum_iD_i(x_i)\le0$.

For the second property, a row at the floor $-rH^3$ outweighs all others. Otherwise choose slim members attaining the values. An inactive row has a slim member of size $a_i$ that avoids $I$, because $a_i/M\le H^{-40}$ and only a few sets of that size are missing ([Inactive](CrossMany/Inactive.lean)). The argument for thin sets in §6, started at the cut before $I$, shows that the sizes sum to at most $M-t=\sum a_i$ ([Band](CrossMany/Band.lean)).

Members of an active row with $a_i+D_i(X\cap I)<|X|\le a_i+H^3$ are **leaks**. The remaining accounting is exact: a retained member above the cap is counted by $U_i$ or is a leak, and a set counted by $V_i$ is missing or a leak.

**Few leaks for some $k$.** Reveal the labels from the last one backwards. Whether a set of size $j$ would be a leak at $k$ depends only on the $k$ labels already seen. A leak is not slim, so grouping by longest heavy segments as in §6 shows that the next label is present in at least a fraction $\ell_i$ of the leaks. In the full layer $j\le a_i+H^3$ its conditional frequency is at most $j/(M-k)\le\ell_i-1/(2H)$. Start with capital one and, whenever the seen pattern permits a leak, multiply the capital by $1+\tfrac1{8H}(\mathbf 1-\ell_i+\tfrac1{2H})$, where $\mathbf 1$ indicates the next label. Its average over the layer never exceeds one, while its logarithm grows by at least $2/(8H)^2$ on average over the leaks at $k$. Using $\log y\le e^{-B}y+B-1$, [Reveal](CrossMany/Reveal.lean) and [Leak](CrossMany/Leak.lean) obtain for every $B$

$$
\frac2{(8H)^2}\sum_{k<H^{18}}\#\{\text{leaks of size }j\text{ at }k\}\le e^{-B}\binom Mj+(B-1)\,\#\{X\in G_i:|X|=j\}.
$$

Take $B=0$ for $j\le a_i$, which leaves only missing sets, and $B=H^5$ for $j>a_i$. The resulting term $e^{-H^5}S_i(a_i+H^3)/S_i(a_i)$ is at most $T/H^4$ because $T>2^{-3H^3}$ ([LeakCost](CrossMany/LeakCost.lean)). Summing over sizes and rows and averaging over $k$ gives some $k<H^{18}$ at which all leaks together weigh at most $T/H^{10}$ relative to the $S_i(a_i)$ ([Common](CrossMany/Common.lean)). Fix this $k$. With $U_i$ and $V_i$ as in §9 for $D=D_i$, [GainLoss](CrossMany/GainLoss.lean) gives

$$
\sum\mathrm{gain}_i\le(1+H^{-10})\sum U_i+2TH^{-10},\qquad
(1-H^{-10})\sum V_i\le\sum\mathrm{loss}_i+TH^{-10}. \tag{11}
$$

## 11. An inequality for height functions

Let $0<\beta<1$, $\lambda\ge1/(2H)$ and $\gamma=\lambda^{-1}\log(1-\beta+\beta e^\lambda)$. Let $D$ be an integer function on the subsets of a finite set such that adding a label raises $D$ by zero or one. Then

$$
\log\mathbb E_\beta e^{\lambda D}+H^{-2}\,\tau\bigl(\mathbb E_\beta|e^{\lambda D}-1|\bigr)\le\lambda\,\mathbb E_\gamma D, \tag{12}
$$

where $\tau(x)=\max(0,\min(x,2h-x))$ and $h=\min(\beta,1-\beta)/H^3$.

The proof is by induction on the number of labels. For no labels $D$ is one integer, the first and last terms agree, and $|e^{\lambda D}-1|$ is zero or at least $2h$. For the step split by one label and write $f_0\le f_1\le e^\lambda f_0$ for the two exponential averages. The function $x\mapsto\log(1-\beta+\beta e^x)$ is convex and vanishes at zero. So on $[0,\lambda]$ it lies below its chord of slope $\gamma$, giving

$$
\log((1-\beta)f_0+\beta f_1)\le(1-\gamma)\log f_0+\gamma\log f_1 .
$$

If the new deviation is at most $2h$, then $f_1/f_0$ is within $1/(24H)$ of one. There the strict gap $\gamma-\beta\ge\beta(1-\beta)/(12H)$ pays for the change of $\tau$, which is Lipschitz. Above $2h$ the term $\tau$ vanishes ([Chord](CrossMany/Chord.lean), [Tent](CrossMany/Tent.lean), [Expectation](CrossMany/Expectation.lean), [Height](CrossMany/Height.lean)).

For numbers $\gamma_i\ge0$ with $\sum\gamma_i\le1$ and functions satisfying $\sum D_i(x_i)\le0$ on disjoint sets, also $\sum_i\mathbb E_{\gamma_i}D_i\le0$. Remove one label. The averages without it sum to at most zero, and so do those in which any single row $j$ contains it. Weighting the increments by $\gamma_j$ preserves the sign because $\sum\gamma_j\le1$.

By (9) the $\gamma_i$ belonging to $\beta_i$ satisfy $\sum\gamma_i\le1$. Since $\mathbb E_{\beta_i}e^{\lambda D_i}=1+U_i-V_i$ and the deviation is $U_i+V_i$, [Disjoint](CrossMany/Disjoint.lean) sums (12) to

$$
\sum_i\log(1+U_i-V_i)+H^{-2}\sum_i\tau_i(U_i+V_i)\le0. \tag{13}
$$

## 12. The contradiction

By (11) and $\sum\mathrm{loss}_i\le T$ we have $\sum V_i\le2T$. The first sum in (13) is at most zero, so $U_i+V_i\le12T$ for every $i$. Since $T\le H^{14}/M\le1/(100H^{43})$, this is within the range $[0,h_i]$ where $\tau_i(x)=x$ for active rows. For the others both sides are zero. Expanding the logarithms in (13), [Strict](CrossMany/Strict.lean) gets

$$
\sum U_i-\sum V_i\le\Bigl(24T-\frac1{H^2}\Bigr)\Bigl(\sum U_i+\sum V_i\Bigr).
$$

So the losses in the model exceed the gains by a fixed proportion. But the actual losses are at most the actual gains, and (11) differs from the model by proportions $H^{-10}$ and errors $T/H^{10}$. As $24T+20H^{-10}<H^{-2}$ and $T>0$, these are incompatible. This rules out every obstruction for $t\ge H^{100}$ ([Finish](CrossMany/Finish.lean)).

## 13. Conclusion and equality

The induction of §5 now shows that every maximizer with $t\ge H^{100}$ is a block. Conversely, every block with the largest block value is a maximizer, including all choices of the common $m$-set and all ties among lengths and caps. This proves Statement 2 and then Statement 1. For smaller $t$ the blocks can fail to be optimal, as the example in §1 shows, and the finite table is needed. No claim is made that $H^{100}$ or $H^{102}$ is close to best possible, or that the table can be enumerated in practice.

If some row is empty, the intersection condition is vacuous and the product is zero. Such tuples are admissible but never maximizers. At $n=t$ the only block is the family $\{[n]\}$ in every row. The hypotheses exclude $\delta\le0$.
