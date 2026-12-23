# Zhang’s row-norm conjecture and the exact criterion

Let $A$ be a real matrix of order $n\ge2$, and write $R_i=\sum_j A_{ij}^2$. A witness is a nonzero real vector with $|(Ax)_i|\ge|x_i|$ for all $i$. We adapt the [Bünger argument](https://github.com/wispiANt/lean-proofs/blob/1ada99238495910191b7423bcb0954b878486483/bunger-row-norm/informal-proof.md) to unequal row bounds.

## 1. Weights and signs

Suppose $R_i\ge1$ and $L=\sum_i b_i\le1$ where $b_i=1/(1+R_i)$. Choose a probability vector with $b_i\le\mu_i\le1/2$. If $L=1$, take $\mu=b$. Otherwise set $\mu_i=b_i+t(1/2-b_i)$ with $t=(1-L)/(n/2-L)\in[0,1]$. This includes $n=2$ and avoids division by zero at $L=n/2=1$.

Assume no witness exists. Testing a coordinate vector gives $|A_{jj}|<1$ for every $j$. For each sign vector $s$ consider the linear map with coordinates $s_i(Ax)_i\pm x_i$. Its image misses the probability simplex, since nonnegative coordinates would force $x=0$. Strict separation of a closed subspace from a compact convex set gives a functional positive on all simplex vertices and zero on the subspace (by scaling). Write its positive coefficients as $a_i^+,a_i^-$ and put $z_i(s)=a_i^++a_i^-$. Testing the map on each coordinate vector gives

$$
u_j(s)=\sum_i z_i(s)s_i A_{ij}=a_j^- - a_j^+,\qquad |u_j(s)|<z_j(s).
$$

## 2. Balancing the signs

For a probability distribution $p$ on sign vectors put
$$
d_i=\sum_s p_s z_i(s)>0,\qquad q_i(s)=p_s z_i(s)/d_i,\qquad X_{ij}=E_{q_i}(s_i s_j).
$$
Each $q_i$ is a probability distribution and $X_{ii}=1$. Set $\ell_i=1/\mu_i$. Let $H$ have diagonal zero and off-diagonal entries $\ell_i X_{ij}+\ell_j X_{ji}$. We can choose $p$ to make $H=0$.

Indeed, the costs $g_s=\sum_i\ell_i(z_i(s)/d_i)s_i(Hs)_i$ depend continuously on $p$. Write $E=\sum_s p_sg_s$, $h_s=\max(0,E-g_s)$ and $U=\sum_s h_s$. Brouwer’s theorem gives a fixed point of the continuous simplex map $p\mapsto(p+h)/(1+U)$. There $h_s=Up_s$, so
$$
\sum_s h_s^2=U\sum_s p_s(E-g_s)=0.
$$
Hence $E\le g_s$ for all $s$. Choose $s$ minimizing $s^T Hs$. Flipping component $i$ changes this by $-4s_i(Hs)_i\ge0$, so $g_s\le0$. But expanding the mean and pairing reversed indices gives
$$
E=\sum_{ij}\ell_i X_{ij}H_{ij}=\tfrac12\sum_{ij}H_{ij}^2.
$$
Thus all entries vanish as claimed.

## 3. The strict column bound

Fix $j$. Abbreviate $\mu=\mu_j$, $d=d_j$, $a=A_{jj}$, $c_i=d_iA_{ij}$. Put $w_j=0$, $w_i=\mu_i c_i$ otherwise, and use expectation under $q_j$. Define
$$
N=\sum_i\ell_i w_i^2,\qquad T=s_j\sum_i w_i s_i,\qquad
\phi=s_j u_j(s)/z_j(s).
$$
We have $|\phi|<1$ and $T^2\le(1-\mu)N$ by weighted Cauchy–Schwarz. Expanding with $d_iq_i(s)=p_s z_i(s)$ gives
$$
d E\phi=\sum_i c_iX_{ij}=da-\frac{ET}{\mu},\qquad
d E(\phi T)=\sum_{ik} c_iw_k X_{ik}=N+da\,ET.
$$
Indeed $ET=\sum_k w_k X_{jk}$. In the first sum use $\ell_i X_{ij}=-\ell_jX_{ji}$ off the diagonal. In the second, write $c_i=\ell_iw_i+da\,\mathbf1_{i=j}$. Terms with distinct indices in the quadratic form cancel in pairs.

We claim $N+\mu(da)^2<(1-\mu)d^2$. For $N=0$ this follows from $|a|<1$ and $\mu\le1/2$. Otherwise put $\tau=\sqrt{(1-\mu)N}>0$, $\alpha=\tau+\mu d(1-a)$ and $\beta=\tau+\mu d(1+a)$. Both coefficients are positive. The expression
$$
\alpha(1+\phi)(\tau-T)+\beta(1-\phi)(\tau+T)
$$
is positive even at $T=\pm\tau$, since at least one summand is positive. Substituting the two means above, its expectation times $(1-\mu)d$ is
$$
-2\tau\left[(\tau-(1-\mu)d)(\tau+\mu d)+a^2\mu(1-\mu)d^2\right].
$$
The bracket is negative, so $\tau<(1-\mu)d$. Subtracting $(1-2\mu)d((1-\mu)d-\tau)\ge0$ from the bracket gives $(1-\mu)[N+\mu(da)^2-(1-\mu)d^2]<0$, proving the claim.

The left side of the claim is $\sum_i\mu_i d_i^2 A_{ij}^2$. Summing over columns gives $\sum_i\mu_i d_i^2 R_i<\sum_i(1-\mu_i)d_i^2$, contradicting $\mu_i(1+R_i)\ge1$. This proves the squared version. The Euclidean norm identity gives [Zhang’s statement](https://arxiv.org/pdf/2603.07423v2#page=8).

## 4. Extension to an exact criterion

Fix positive $R_i$. Sufficiency for every matrix with these squared row lengths follows above. For necessity we construct a matrix without a witness whenever either bound fails.

If $R_i<1$, put $\sqrt{R_k}$ in column $i$ of row $k$ and zeros elsewhere. A witness would have $|x_i|\le\sqrt{R_i}|x_i|$, forcing $x_i=0$ and then $x=0$.

Let $B$ have zeros on the diagonal, ones above and minus ones below. No nonzero $y$ satisfies $|(By)_i|>|y_i|$ at every nonzero coordinate. To see this, start at $V=\sum_i y_i$ and subtract $2y_i$ in index order. If the current value is $Y$, then $(By)_i=Y-y_i$. At every nonzero step strict expansion gives $Y(Y-2y_i)>0$. Zero steps do nothing. With at least one nonzero step the initial and final values must have strictly positive product, impossible since the last value is $-V$.

If $S=\sum_i 1/(1+R_i)>1$, take fresh weights $m_i=1/((1+R_i)S)$ of sum one. Then $m_iR_i<1-m_i$. Set $t_i=\sqrt{m_i}$ and $g_i=\sqrt{R_i/(1-m_i)}$, so $0<t_i g_i<1$. The matrix $A_{ij}=g_iB_{ij}t_j$ has squared row lengths $g_i^2(1-m_i)=R_i$. A witness gives $y_i=t_ix_i$ with $|y_i|\le t_i g_i |(By)_i|$, hence strict expansion on its nonempty support. This contradicts the staircase argument and proves necessity for the universal guarantee.
