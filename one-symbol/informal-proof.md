# Proof of the growing-alphabet one-symbol comparison

Fix $h,D_0>0$ and take $k$ sufficiently large with $|k^2\log k/n-h|≤h/2$. Write $N=n/k$, $u=1/k$ and $D=-\log(|F|/k^n)≤D_0N$. The input is nonempty. The probability of a particular set $Z$ at bias $u$ is $u^{|Z|}(1-u)^{n-|Z|}$. All logarithms are natural.

## Moments and the square-zero ideal

Work over the fraction field of the rational polynomial ring with a variable for every site and every letter except two. The generic site function $v_i$ takes values $0,1$ on those two letters and the corresponding variable on each other letter. For a vector $w$ of weights on the input words and arbitrary site functions $z_i$, put

$$M(w,V,z)=\sum_{y∈F} w_y\prod_{i∈V}z_i(y_i).$$

Call $w$ low at $d$ if all moments of order $|V|<d$ vanish. Define $E$ in the square-free coefficient space by requiring that for each $d$ there be such a $w$ with $f(V^c)=M(w,V,v)$ whenever $|V|=d$. This is a linear space, closed under taking homogeneous components. We use coefficient convolution, summing over partitions of each monomial. This realizes multiplication with each variable squaring to zero.

Multiplication by the monomial at site $i$ acts by shifting coefficients, giving zero at sets omitting $i$. To produce the new order-$d$ moments, start from the old order $d+1$ and multiply the word weights by $v_i(y_i)$. The new weights are low at $d$ because the extra factor uses at most one more site. On a set $V$ of size $d$ containing $i$, combine both factors at $i$. The old vanishing condition makes the result zero. Otherwise this is the old moment on $V∪\{i\}$. Iteration gives closure under all monomial shifts.

For any two words $y,z$ the product $\prod_i(v_i(y_i)-v_i(z_i))$ vanishes by agreement. Expanding and summing against two vectors of weights gives a signed sum over complementary site sets. For weights low at $d$ and $n-d$, respectively, only terms with first set size $d$ survive. Their common sign is $(-1)^{n-d}$. Summing the unsigned equalities over degrees gives zero top coefficient for every product in $E$. A shift by the complementary monomial reads any desired coefficient at the top. Hence $E^2=0$.

A site permutation preserving $F$ permutes the word weights and renames the site variables by a field automorphism. Pulling back arbitrary site functions preserves the low condition. The generic functions transform into themselves after this simultaneous renaming, so translated coefficient witnesses remain available.

## Counting labelled blocks

For each set $A$ with one of the $k-2$ variable letters marked at every site of $A$, replace $v_i$ there by the indicator of its marked letter. The block indexed by $(d,A,\text{marks})$ takes the corresponding moments on all $V$ of size $d$, placing them at $V^c$ and setting all other coefficients to zero. The blocks jointly separate word weights. Indeed, the constant function, the generic function and the $k-2$ indicators span every single-site function by interpolation at the two special letters. Applying this successively gives arbitrary product tests, including the indicator of an individual word.

Order blocks by $d(n+1)+|A|$. Suppose all earlier blocks vanish on $w$. Interpolation makes $w$ low at $d$. A nonzero entry must have $A⊆V$, since a mark outside $V$ could be dropped. Thus the output lives on subsets of $U=A^c$.

To see membership in $E$, remove a mark at $i$ and differentiate the resulting vanishing equations in the variable for that mark. The quotient rule is well-defined by differentiating the cross-multiplied identity of representatives. For a vanishing row $Mw=0$, we have $(∂M)w=-M(∂w)$. A row derivative is zero or adds one mark. Thus $∂w$ kills every block earlier than the one with the mark removed. Where $i∈V$, differentiating the row restores precisely the omitted mark. Elsewhere the required entry already vanishes. Induction on the number of marks realizes the entire current block by generic moments of another vector low at $d$.

Project every block onto the corresponding homogeneous part of $E[U]$, the subspace supported on subsets of $U$. The first nonzero block survives unchanged. The projections together are therefore injective. Different degrees have disjoint coordinates, so their dimensions sum to at most $\dim E[U]$. Counting the labellings gives

$$|F|≤\sum_U (k-2)^{n-|U|}\dim E[U].$$

Call $S_0$ visible in $U$ if some member of $E[U]$ has nonzero coefficient there. Reading those positions is injective, so at least $\dim E[U]$ positions are visible. Each admits a homogeneous witness.

## Record law

Draw $S_0$ at bias $u$ and independently draw $X$ at bias $t=1/(k-1)$. Put $U=S_0∪X$. Each site belongs to $S_0$, to $X∖S_0$, or to neither with probabilities $u,u,1-2u$. For fixed $S_0⊆U$ the resulting mass is $u^{|U|}(1-2u)^{n-|U|}$. Dividing the dimension inequality by $k^n$ shows that $S_0$ is visible in $U$ with probability at least $e^{-D}$.

## Spread

For an $R$-spread probability weight on subsets of size at most $m≥2$, the mass of sets containing any nonempty $H$ is at most $R^{-|H|}$. The empty test is automatic by normalization. We use the second-moment argument of [Mossel, Niles-Weed, Sun and Zadik, Theorem 1.2](https://arxiv.org/pdf/2209.11347v2#page=2), following Patel's finite coupling proof.

Plant a random support set $A$ in independent noise $V$ and resample $B$ from the posterior given their union. The posterior denominator is a likelihood ratio. Under the planted law the chance it is below a threshold is at most that threshold. Above the threshold, the large-overlap contribution reduces to a second moment of two independent support sets, with each intersection of size $j$ weighted by $q^{-j}$. Spread bounds each possible intersection by $R^{-j}$. Summing gives a one-round expected residual ratio at most $6c$ when $c>0$, $3c^2≤1/2$ and $c^3 qR≥1$.

Conditioning on the noise, the residual $B∖V$ remains spread because it lies in the original set. Iterate for $2(L+1)$ rounds with $L=1+⌊\log_2 m⌋$. On failure the product of successive size ratios is at least $1/m$, so at most $L$ ratios can be below one half. The sum of ratios then bounds the failure indicator and gives failure at most $24c$. The union of independent rounds is product noise. Additional independent bits can raise its bias to the desired rate.

Take $c=1/240$ and $q=240^3/R$. The round count is at most $6\log(m)/\log 2$. For $p≤1$ at least $6·240^3\log(m)/(R\log 2)$, we have $q≤1$ and the union bias is at most $p$ by Bernoulli's inequality. Failure has probability at most $1/10$.

## Isolating a coefficient

A witness for $S$ with auxiliary set $C$ is a homogeneous element of $E$ supported on subsets of $S∪C$ and nonzero at $S$. Assume $S$ and $C$ are disjoint.

Fix $A⊆S$ and a positive integer $L$ before seeing the other polynomial. Maximize an integer $r≥0$ for which some $J⊆C$ with $|J|≤Lr$ forces every nonzero term avoiding $J$ to meet $A$ in at least $r$ sites. The term $S$ survives, so $r≤|A|$ and $|J|≤L|A|$. If a further block of at most $L$ sites hit every minimum, adjoining it would certify $r+1$. Thus some minimizing term avoids that block.

For disjoint visible sets $S,T$ and disjoint auxiliary sets $C,D'$, take $S∩D'⊆A⊆S$ and block $C∩T$ within the permitted size and outside the exclusions. The chosen term $M$ avoids $T$. In a different partition of $M∪T$ the second polynomial's homogeneity forces it to take a site of $M$. Every such site belongs to $A$, while all sites gained by the first term lie outside $A$. This contradicts minimality. The coefficient at $M∪T$ is nonzero.

## Exclusions against a random opponent

Use an integer $L≥10$ and a sampling rate $p$ as specified below. Given a witness with visible term $S$ and auxiliary set $C$, draw $V$ at bias $p$. Apply the exclusion argument with $A=S∩V$ when $|A|≤L$. Put $J(V)=∅$ otherwise. In all cases $|J(V)|≤L^2$. Let $H$ consist of the sites of $C$ whose inclusion probability in $J(V)$ exceeds $1/L^2$. By summing these probabilities, $|H|≤L^4$.

If $T$ avoids $S∪H$ and $|C∩T|≤L$, the expected size of $C∩T∩J(V)$ is at most $1/L≤1/10$. Whenever this count is below one and $|S∩V|≤L$, no opposing witness for $T$ with auxiliary set $D'$ can satisfy both $C∩D'=∅$ and $S∩D'⊆V$. Such a witness would give a nonzero product in $E$. We call this the protection property. Enlarging $H$ preserves it.

## Two extractions

Write $x=\log k/100$, $A_0=(D_0+2)N$ and use

$$R=e^{99x},\qquad r=e^{98x},\qquad p=e^{-97x},\qquad L=\lceil e^{8x}\rceil,$$
$$b=4A_0,\qquad m=2A_0/x,\qquad ε=e^{-A_0}.$$

The following elementary extraction works with arbitrary nonnegative weights of positive total mass. For a set-valued record $C$, maximize the weight above a core $I$ times $R^{|I|}$. The empty competitor gives positive selected mass. Conditional on containing $I$, the law of $C∖I$ is $R$-spread. Compare with the core $I∪T$ for any test $T$ disjoint from $I$. Tests meeting the core have zero residual probability.

A candidate output $Z=S∪P$ must satisfy $p|S|≤L/10$ and $p|P|≤1/10$. Require two properties.

1. With failure probability at most $1/10$, a bias-$p$ set $W$ admits some $C⊆P∪W$ with protection for $S,C,P$.
2. With failure probability at most $1/10$, a bias-$p(1-p)$ set $Y$ admits some $C⊆P∪Y$ and a witness for $S$ with auxiliary set $C$.

The second property persists under translations, as product noise is invariant and the ideal transports witnesses. We retain only candidates of size at most $b+2m$.

Fix $S_0$ of size at most $b$. A record reaches $Z$ if $S_0⊆Z⊆S_0∪X$ and $|Z∖S_0|≤2m$. Restrict the conditional law of $X$ to visible records that reach no retained candidate. Suppose their unnormalized mass is at least $ε$.

First extract a core $I$ from $X∖S_0$ with multiplier $R$. The original law bounds the selected mass by $t^{|I|}$, so $ε≤(tR)^{|I|}$ and $|I|≤m$. Shift the witness by $I$. Each residual $C$ now has a witness for the same $S=S_0∪I$ with auxiliary set $C$, and the residual law is $R$-spread.

Choose the heavy set $H$ for each residual. Some common value has mass at least $(1/(n+1))^{L^4+1}$. Indeed, an auxiliary bias-$1/(n+1)$ sample assigns every possible value at least this probability by Bernoulli's inequality. Averaging the class masses against that law gives the claim. Restrict to such a class without renormalizing and extract $K$ from $C∖H$ with multiplier $r$. The mass above $K$ is at most $R^{-|K|}$ by the preceding spread bound. Hence

$$(1/(n+1))^{L^4+1} R^{|K|}≤r^{|K|}.$$

Set $P=H∪K$. The estimates below give $|P|≤m$ and $p|P|≤1/10$. Also $p|S|≤p(b+m)≤L/10$. Every support member of the new residual law comes from a record with the original shifted witness and with protection for $S,C,P$. The spread lemma applied at both sampling rates gives the two candidate properties, since $C⊆P∪(C∖P)$. The selected class is nonempty, and each selected record reaches this candidate. This contradicts the restriction. Therefore the conditional missed mass is at most $ε$.

## Disjoint translates are impossible

By applying a common inverse permutation, it suffices to compare a first candidate $S∪P$ against a translate $T∪Q$ of another. Suppose they are disjoint. Take independent bias-$p$ samples $W,V$. Use $W$ for the first piece and $V∖W$ for the second. The second region has product law at rate $p(1-p)$, by complementing the union of independent product samples.

For each property use a nonnegative cost of mean at most $1/10$ whose value below one guarantees success. The spread argument supplies the indicator of missing every support member. Write $f$ and $g$ for these costs. For fixed $W$ let $r(W)$ be the mean of $g(V∖W)$ over $V$. Its mean over $W$ is at most $1/10$. Choose $W$ so the first property succeeds, $r(W)<1/2$, $|T∩W|≤L$ and $Q∩W=∅$. Indeed the sum of $f(W)$, $2r(W)$, $|T∩W|/L$ and $|Q∩W|$ has mean at most $1/2$. Now fix the resulting $C⊆P∪W$. Then $C∩T⊆W∩T$.

The exclusion cost for this fixed opponent has mean at most $1/10$ over $V$. Add $g(V∖W)$ and the costs $|S∩V|/L$ and $|P∩V|$. Their total mean is below one, so choose $V$ with total below one. The second witness has auxiliary set $D'⊆Q∪(V∖W)$. Now $C∩D'=∅$ and $S∩D'⊆V$, contradicting protection. Using the larger test $S∩V$ keeps the exclusion law independent of the first sample. No conditioning on the second success was used in bounding the exclusion cost.

## Mass and loss

The exponential moment of $|S_0|$ at base two is $(1+u)^n≤e^N$, so the mass above $b$ is at most $e^{N-b/2}$ using $\log 2≥1/2$. At fixed $S_0⊆Z$, the probability that $Z∖S_0⊆X$ is $t^{|Z∖S_0|}$. Multiplying by the original mass of $S_0$ gives exactly the mass of $Z$.

Put $s=\log k$. The number of possible $S_0$ charged to $Z$ is at most $s^{2m}(1+1/s)^{|Z|}$. This follows by summing $s^{-|Z∖S_0|}$ over all subsets. Write $c=2m\log s+(b+2m)/s$. For the family $B_0$ of retained candidates we have

$$e^{-D}≤e^{N-b/2}+ε+e^c P_u(B_0).$$

Both errors are at most $ε$. Since $A_0≥D+2$ for $N≥1$, their sum is at most $e^{-D}/2$. Taking all supersets of all translates preserves intersection, gives invariance and cannot decrease mass. The resulting family is nonempty and has loss at most $D+\log 2+c$.

## Uniform estimates

Take $x≥10^{13}+h+200/h+D_0+2$, which holds above a threshold depending only on $h,D_0$. From the window and $k=e^{100x}$ one obtains $k^2≤n≤k^2 e^{2x}$, using $200x/h≤e^{2x}$. Thus $e^{100x}≤N≤e^{102x}$, $\log(n+1)≤203x$ and $e^{100x}≤A_0≤e^{103x}$.

* We have $tR≤e^{-x/2}$. The first core therefore has size at most $2A_0/x$.
* Taking logs in the second core bound gives $|K|≤203(L^4+1)$. Since $L≤2e^{8x}$, we have $L^4+|K|≤e^{33x}≤m$ and $p e^{33x}≤1/10$.
* The estimate $p(b+m)≤6e^{6x}≤L/10$ controls the visible sets. The spread rate $6·240^3\log n/(r\log 2)$ is at most $p(1-p)$, using $1-p≥1/2$ and $10^9·203x≤e^x/2$.
* Finally $100≤s≤N≤A_0$, so $\log 2+c≤500A_0\log(s)/s$. This proves the asserted bound with $C=500(D_0+2)$ and radius $h/2$.
