# A single circle and a finite coefficient estimate

Write μ=xy, R=arsinh(1). Use the series in the [statement](Challenge.lean).
The linear term gives a unique two-sided formal inverse c. Oddness passes
to c by uniqueness, and degree three gives c₃=−μ/6. At μ=0 the two
series equal X. At μ=1 the forward coefficients are those of arcsine,
so c is sine and its absolute series at R sums to sinh R=1.

## Approximating the inverse

Independently draw I and J in {0,…,N} using parameters x and y.
At parameter x the mass of i is

    choose(N,i) (x/2)ᵢ ((1−x)/2)ₙ₋ᵢ / (1/2)ₙ

where the lower-case subscript n denotes N and parentheses mean rising
factorials. Vandermonde normalizes the law even at the endpoints.
Shifting by k gives the kth falling moment of I as the falling factorial
of N times (x/2)ₖ/(1/2)ₖ. The normalized falling power differs from
(I/N)^k by at most k²/N, by comparing with the power of max(I−k,0)/N.
Thus t=IJ/N² has mean μ for N positive and limiting kth moment
(x/2)ₖ(y/2)ₖ/(1/2)ₖ².

Average the odd series Fₜ with coefficients tⁱ(1/2)ᵢ/(i!(2i+1)).
The moment limit gives precisely f. In each fixed degree the inverse
coefficient is a polynomial in finitely many coefficients of the forward
series with linear term 1, by triangular substitution. Inverse coefficients
therefore converge too.

## Contour estimate

For a finite average let G(0)=0 with derivative the average of
C/T, where C=cos w and T=√(1−t+tC²). On |w|<π/2 the positive real part
of C keeps the radicand off the negative real axis and zero. The binomial
expansion at zero identifies the jet of G with the average of Fₜ(sin w).
For C=A+iB and T=P+iQ the root equation gives

    (P²+tB²)(tB²−Q²)=tB²(1−t).

Hence Q²≤tB², P²≤1−t+tA² and Re(C/T)≥A/P. Bounding A below by
cos |w| gives Re(C/T)≥cos |w| (1+t sin²|w|/2).
Rationalizing C/T−1 gives the bound (1−t)|sin w|²/cos²|w|.
Integrate radially, using convexity of sinh. On |w|=r,

    |G(w)| ≥ m = sin r + μ sin³r/6,
    |G(w)−w| ≤ E = (1−μ) r (sinh r / cos r)²/3.

Thus w/G extends analytically throughout the disk. Hermite–Lagrange
inversion expresses k times the kth inverse coefficient of the average
as [w^(k−1)] cos(w)(w/G(w))^k. Cauchy's estimate bounds the coefficient
after division by k by r cosh(r)/(k m^k). For μ>0 some r near π/2 gives
m>1, proving absolute convergence at 1 after passing to the limit.
Subtracting the sine formula and telescoping reciprocal powers gives the
difference bound r cosh(r) E / min(r,m)^(k+1) on the same circle.

At r=29/20 and odd k≥41 use the direct estimate when μ<0.9 and the
difference otherwise. In both cases |cₖ| ≤ 1/k! + (1−μ)Bₖ with

    Bₖ = 10r(2.3)/41 · 0.992^(−k)   if μ<0.9,
    Bₖ = 500 · 1.138^(−k−1)         otherwise.

## Finite part and level

For positive x,y set u=1/x−1, v=1/y−1, D=(1+u)(1+v). Define A(n,r)
by multiplying [w^(r+1+2n)] c^(r+1) by (r+1+2n)!/((r+1)! μⁿ).
The base row is 1. For n>0, substitution and differentiation give

    Pᵢ = ∏_{j<i}(1+2j+2ju)(1+2j+2jv)
    A(n,0) = −∑_{i=1}^n Pᵢ A(n−i,2i)
    A(n,r+1) = ∑_{j=0}^n choose(r+1+2n,2j) A(j,0) A(n−j,r).

For n=2,…,19 put k=2n+1 and take d=30 at n=2, otherwise d=2kn(n−1).
Both polynomials dDⁿ+k!(Dⁿ−Dⁿ⁻¹) ± dA(n,0) have nonnegative coefficient
tables. The checker evaluates the recurrence and the proposed tables at
u=2²²⁴, v=u²⁰. The inner degrees are at most 19 and the combined
unsigned expression mass is less than 2²²⁴. Thus equal packed values force
equality by successive reduction modulo the base and unique exponent
encoding. Every table entry is natural. This proves |cₖ|≤1/k!+(1−μ)/d.

Using 0.88<R<0.882, the finite extra cost is at most 0.026(1−μ)
and either tail costs at most 0.032(1−μ). The cubic saves at least
0.110(1−μ) against sinh R. Summing yields the claimed saving.
Absolute convergence at 1 ensures continuity on [0,1]. The value there
at 1 is at least 1 by the linear term. That term also implies strict
increase between any two convergent nonnegative radii, proving existence,
uniqueness and the asserted equality criterion.
