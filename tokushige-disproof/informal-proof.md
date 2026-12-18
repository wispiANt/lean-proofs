# Why one flexible family suffices

For a family of subsets of n points, a member of size k contributes
$p^k(1-p)^{n-k}$ to its measure. Fixing t required points gives a star
of measure $p^t$, since each remaining coordinate contributes $p+(1-p)=1$.
Copies of this star are feasible. The finite maximum therefore equals the
star product exactly when every feasible tuple satisfies that upper bound.
One strict violation disproves the proposed bound together with uniqueness.

Use three families on $n=t+1$ points. The first takes all sets of size
at least t. Each other family takes only the full set. Any transversal
intersects in its first member. With biases $(x,y,y)$ the first measure is
$(t+1)x^t(1-x)+x^{t+1}$, counting each possible omitted point and then
the full set. Each other measure is $y^{t+1}$. Dividing by the positive
star product gives $(t+1-tx)y^2$.

* For $b=3/5$, take $t=2$, $x=1/100$ and $y=59/100$. Then
  $3>5/2=1/(1-b)$ and $2<22/9=(b^{-2}-b)/(1-b)-3$.
  The ratio is $298\cdot59^2/100^3=518669/500000>1$.
* For $b=1/2$, take $t=4$, $x=1/10$ and $y=49/100$. Then
  $3>2=1/(1-b)$ and $4=(b^{-2}-b)/(1-b)-3$.
  The ratio is $46\cdot49^2/100000=55223/50000>1$.

In each case $0<x<y<b<1$. This answers the conjecture following
Theorem 4 in [Tokushige’s manuscript](https://n-tokushige.github.io/x/product-final-elsart.pdf#page=5).
It leaves Theorem 4 and the classification of maximizers outside its scope.
