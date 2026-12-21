# Why one flexible family suffices

The conjecture following [Tokushige’s Theorem 4](https://n-tokushige.github.io/x/product-final-elsart.pdf#page=5) implies the following bound. For integers $r\ge2$ and $1\le t\le n$, suppose $0<b<1$, $r\ge1/(1-b)$ and $t\le(b^{1-r}-b)/(1-b)-r$. Give family $i$ a bias $0<p_i<b$. If every choice of one set from each family has at least $t$ common points, the proposed upper bound on the product of their measures is $\prod_i p_i^t$.

## Three families

Take the first family to consist of all subsets of size at least $t$. The other two contain only the full set. The intersection of a transversal is exactly its first member, proving the cross condition. Give the families biases $(x,y,y)$. In [Solution.lean](Solution.lean), mass_full and products reduce their product to the first measure times $y^ny^n$, and the proposed bound to $x^ty^ty^t$. Each set of size $k$ contributes $x^k(1-x)^{n-k}$ to the first measure.

## A strict violation on three points

Take $r=n=3$, $t=2$, $b=3/5$, $x=1/100$ and $y=59/100$. Then $0<x<y<b<1$, $3>5/2=1/(1-b)$ and $2<22/9=(b^{-2}-b)/(1-b)-3$.

Lean checks by kernel reduction that the first family consists of the three pairs and the full set. Expanding this sum gives $3x^2(1-x)+x^3=x^2(3-2x)$. Substitution and exact rational arithmetic give $x^2y^4<x^2(3-2x)y^6$. The theorem unequal_disproof applies the proposed bound to this triple and contradicts that strict inequality. Separately, ratio_three checks the ratio $518669/500000>1$.

## A second witness at the threshold

For $n=5$, $r=3$, $t=4$, $b=1/2$, $x=1/10$ and $y=49/100$, the biases again lie strictly between zero and $b$. Now $3>2=1/(1-b)$ and $4=(b^{-2}-b)/(1-b)-3$. Lean enumerates five four-element sets and the full set. Their measure is $5x^4(1-x)+x^5=x^4(5-4x)$. The supporting lemma half_witness verifies all hypotheses and the direct comparison $x^4y^8<x^4(5-4x)y^{10}$. The separate ratio_five calculation gives $55223/50000>1$.

These examples refute the proposed extension. Theorem 4 and the classification of maximizers remain outside the claim.
