# A Walsh comparison for two sizes

For a coordinate set $S$, put $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$ and
$M_F(S)=(\sum_{x\in F}\chi_S(x))^2$. Expanding
$\prod_i(1+\chi_{\{i\}}(x)\chi_{\{i\}}(y))$ gives $2^n$ if $x=y$ and zero otherwise.
Summing over $F^2$ gives total mass $2^n|F|$. Replacing $y$ by its complement
gives $\sum_S(-1)^{|S|}M_F(S)\ge0$, so the mass on singletons is at most $2^{n-1}|F|$.

Define $\lambda_S=\sum_z -a_{|z|}\chi_S(z)$, where $|z|$ counts ones.
The same product identity applied to the bitwise sum of $x,y$ modulo two yields
$$-2^n W(F)=\sum_S\lambda_S M_F(S).$$
Permuting coordinates shows that the coefficients depend only on $|S|$.

For nonempty $S$, pair inputs differing in a chosen coordinate of $S$.
The new summand is $(a_{d+1}-a_d)$ times the character on the remaining indices,
with $d$ counting ones outside the chosen coordinate. The difference is
nonnegative, so replacing that character by one gives an upper bound $\lambda_1$.
If $|S|\ge2$, pair again in a second coordinate. The factor becomes
$2a_{d+1}-a_d-a_{d+2}\ge0$. Thus $\lambda_j\le\lambda_2\le\lambda_1$
for every $j\ge2$ present.

For a subcube $C$ fixing $Q$, any character involving a free coordinate sums to zero
by flipping that coordinate. Each fixed singleton has mass $|C|^2$.
The empty-set mass is the same for all competitors. For one fixed coordinate
all remaining subcube mass is at level one, which gives the maximum score.
For two, bound the nonconstant score by $\lambda_2$ times all nonconstant mass
plus $(\lambda_1-\lambda_2)$ times singleton mass. The subcube has singleton mass
$2|C|^2=2^{n-1}|C|$, and all remaining nonconstant mass at level two.
It attains the bound, proving the claimed minimum.
