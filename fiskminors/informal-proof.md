# From deletions to a stable pencil

[Steve Fisk, v1](https://arxiv.org/pdf/0808.1850v1), Definition 1 and the orientation on page 1, require nonvanishing of \(f(x)+yg(x)\) when both arguments have positive imaginary part. Call a real polynomial good if all its coefficients through its degree are positive and all its complex roots are strictly negative real numbers. Constants are allowed.

## Printed signs

In Question 5 on page 3, the first row is \((a_i,a_{i+1})\) and the second is \((b_i,b_{i+1})\). Question 6 at \(d=1\) transposes these rows and columns when \(f,g\) are the first two slices. Thus both coefficients are \(-D_i\) for
\[
D_i=a_{i+1}b_i-a_i b_{i+1}.
\]
Remark 5 takes \(((1+x)h,h)\), giving \(h_{i-1}h_{i+1}-h_i^2\) in the printed order. Remark 6 uses the pencil specialization. Take \(f=1+2x,\ g=1+x\). A pencil zero would give \(2+y=1/(1+x)\), impossible by imaginary parts. The printed polynomial is \(-1\). Proportional good inputs also give a stable pencil but zero output. These facts explain both clauses of the correction.

## Weighted statement

Extend all coefficients by zero. Take any real sequence with \(\lambda_0=1\), set \(\lambda_{-1}=0\), and put \(\mu_j=\lambda_j-\lambda_{j-1}\). Define
\[
 (D_\lambda)_k=\sum_{j=0}^k\lambda_j
 (a_{k+1+j}b_{k-j}-a_{k-j}b_{k+1+j}),\qquad
 U_\mu(h)_k=\sum_{j=0}^k\mu_j h_{k-j}h_{k+j}.
\]
The following are equivalent in all degrees.

1. Every nonproportional good pencil gives good \(D_\lambda\).
2. Every good \(h\) gives good \(U_\mu(h)\).
3. For every \(n\ge0\), \(U_\mu((1+x)^n)\) has only strictly negative roots.

The equivalence of the last two conditions is a normalized, strict all-degree consequence of [Petter Brändén, v3](https://arxiv.org/pdf/0909.1927v3#page=7), Theorem 4.2 (i) and (ii). His theorem uses a degree bound and allows nonpositive roots and zero output. Apply his implication (ii) to (i) separately at each degree bound. For a good input of degree \(n\), normalization makes the coefficients at 0 and \(n\) positive squares. This excludes both zero output and a root at zero. Factoring over the negative roots then gives all intermediate coefficients positive. The converse follows by testing binomials. We prove this restricted equivalence directly below. The proof below adapts the identity and polarization in §§2–3 and establishes compatibility across all deletions. Condition 1 and the output pencil extend the single-input argument to pairs.

For \(f=(x+a)h\), the minor paired with \(h\) is the difference between \(h_{k-j}h_{k+j}\) and the next such product. Telescoping gives \(D_\lambda(f,h)=U_\mu(h)\), including the last term since \(h_{-1}=0\). With \(a=1\) this pair is nonproportional and stable by factoring out \(h\). Thus 1 implies 2, which implies 3 by substitution.

## Reduction to deletions

In the upper half-plane \(\Im(g/f)\le0\), since otherwise \(y=-1/(g/f)\) gives a forbidden zero. We need only this inequality, positive leading coefficients and real splitting of \(f\) for the decomposition. A nonzero real leading term \(A z^m\), \(m>0\), of a function with nonnegative imaginary part near zero on upper rays requires \(m=1,\ A>0\). Divide by the radius to power \(m\) and use the signs of \(A\sin(m\theta)\) for \(0<\theta<\pi\).

Apply this to \(f(-1/z)/g(-1/z)\) if \(\deg g>\deg f\). The degree gap would be one, with negative leading term, impossible. Cancel common real factors one occurrence at a time. At each remaining denominator root \(r\), apply the same argument to \(f(r+z)/g(r+z)\) for the reduced pair. Thus all remaining poles of \(g/f\) are simple and have positive residues. Subtract the constant quotient and the simple fractions. The cleared numerator has degree below the reduced denominator and vanishes at its distinct roots, hence is zero. Restoring common factors gives
\[
 g=s f+\sum_i c_i f_i,\qquad f=(x+a_i)f_i,\qquad c_i>0 .
\]
Here \(a_i\ge0\) for nonpositive roots. The degree bound also justifies stopping all pair sums at \(\deg f\). By linearity \(D_\lambda=\sum_i c_i U_\mu(f_i)\). A nonproportional pair has at least one summand.

## One functional for all deletions

Fix \(N\ge\max(1,\deg f)\). Put \(M_d(P)=[w^d]P(w+w^{-1})\) and
\(\ell(P)=\sum_{j=0}^N\mu_j M_{2j}(P)\).
The Lean shift on sequences implements \(M_d(XP)=M_{d+1}(P)+M_{|d-1|}(P)\), starting with the unit mass at zero. For \(h=c\prod(x+a)\) of degree at most \(N\),
\[
 U_\mu(h)(t^2)=c^2\ell\left(\prod_a(a^2+t^2+atX)\right).
\]
Indeed the coefficient at distance \(d\) in \(h(tw)h(t/w)\) is \(\sum_i h_i h_{i+d}t^{2i+d}\). Multiplication by a paired linear factor gives exactly the shift recurrence. This calculation keeps repeated factors.

Condition 3 implies \(\ell((X+y)^n)\ne0\) for \(n\le N,\ \Re y>0\). Solve \(t^2-yt+1=0\). Then \(t\ne0\) and \(\Re y=(1+|t|^{-2})\Re t\), so \(t^2\) avoids the nonpositive axis. Apply the identity to \((1+x)^n\) and cancel \(t^n\).

To polarize, let \(p(y)\) be the diagonal after fixing some variables, with \(m>0\) remaining. Its degree is at most \(m\). Setting one variable to \(v\) changes it to \(p(y)+(v-y)p'(y)/m\). If the roots \(r\) of \(p\) have nonpositive real parts, then \(S=p'(y)/(mp(y))\) averages \(1/(y-r)\) padded by zeros to length \(m\). For \(\Re y>0\) each lies in the convex disk \(\Re s\ge(\Re y)|s|^2\). Vanishing would require \(S\ne0\) and \(\Re v=\Re(y-1/S)\le0\). Iteration proves nonvanishing with arbitrary right-half-plane arguments.

For \(\Re t>0\), a positive parameter contributes \(at(X+a/t+t/a)\) and a zero parameter gives \(t^2\). For the product \(P\) left after a deletion, the affine zero \(-\ell(XP)/\ell(P)\) has nonpositive real part by polarization. Consequently
\[
 \frac{U_\mu(f)(t^2)}{t U_\mu(f_i)(t^2)}
 =t+a_i^2/t+a_i\ell(XP)/\ell(P)
\]
has positive real part, even at \(a_i=0\). Invert and sum with the positive residues. For \(p=D_\lambda,\ q=U_\mu(f)\), this gives \(\Re(tp(t^2)/q(t^2))>0\). Thus \(p\) has only nonpositive real roots, since every point off that axis has a square root of positive real part. Its degree is exactly \(\deg f-1\) by the positive leading squares. For strict inputs the constant terms are positive squares as well, so factoring over the negative roots gives strict positivity at every index. This proves 3 implies 1. A proportional input gives zero by antisymmetry.

For any \(a,b\ge0\), divide \(q(t^2)+(at^2+b)p(t^2)\) by \(tp(t^2)\). The reciprocal of the preceding ratio plus \(at+b/t\) has positive real part. All these linear combinations therefore split over the reals. Wagner’s criterion as formalized in PaperLib gives \(p\) interlacing \(q\), equivalently \(\Im(p/q)\le0\) in the upper half-plane. Hence \(q+yp\) is a stable pencil.

## Adjacent minors and slices

Take \(\lambda=(1,0,\ldots)\). Now \(\ell=M_0-M_2\). Induction using the shift rule gives \(M_d(P')-M_{d+2}(P')=(d+1)M_{d+1}(P)\). Combining the cases 0 and 2 yields \(3\ell(XP)=\ell((4-X^2)P')\). Thus \(h_n(y)=\ell((X+y)^n)\) has \(h_0=1\) and
\[
 (n+3)h_{n+1}=(2n+3)y h_n+(4-y^2)h'_n .
\]
If the monic \(h_n\) has imaginary roots \(ib_j\), division by \(h_n\) gives \((n+3)y+\sum_j(-ib_j+(4+b_j^2)/(y-ib_j))\) on the right. Its real part is positive for \(\Re y>0\). Parity excludes roots on the left. This proves the required diagonal condition in all degrees and completes corrected Question 5.

Finally let \(F=f+yg+\cdots\) be stable with nonnegative coefficients. If either slice vanishes, every minor is zero. Otherwise for fixed upper \(y\), the modulus in \(x\) is nondecreasing up each vertical line above the real axis, by distances to the roots. Passing to \(y=0\) preserves the inequality. An upper zero of \(f\) would force an entire vertical segment of zeros. Thus \(f\) splits over the reals by conjugation, and positivity on the positive axis excludes positive roots. For fixed upper \(x\), the logarithmic derivative in \(y\) at zero gives \(g(x)/f(x)=\sum_\beta -1/\beta\), over nonzero roots with \(\Im\beta\le0\), including multiplicities. Its imaginary part is nonpositive. The deletion argument applies with zeros allowed, yielding the degree and nonnegative coefficients by factorization. This includes constant slices and the empty logarithmic derivative sum.
