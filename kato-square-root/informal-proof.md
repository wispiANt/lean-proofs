# Dyadic proof of the Kato square root theorem

The proof follows Auscher et al., §§3–5, and adapts ideas from Axelsson, Keith and McIntosh, §5. Telescoping over dyadic scales replaces integration over continuous scales. Sections 1–3 reduce the theorem to a square function bound. Sections 4–6 prove that bound for both the coefficient field and its adjoint.

## 0. Conventions

```text
H = L²(Rⁿ;C), K = L²(Rⁿ;Cⁿ). V = {(u,G) in H×K : G = weak ∇u} with the graph norm; j u = u, D u = G.
The test identities pass to L² limits, making V closed. Smooth compactly supported functions give density of j(V).
Gradient uniqueness makes j injective. For n ≥ 1 the only L² function with zero weak gradient is zero.
Inner products are conjugate-linear in the first slot. M = multiplication by A on K: Re<MF,F> ≥ λ|F|², ‖M‖ ≤ Λ.
For t > 0, f in H, F in K, Lax-Milgram gives a unique w in V with
  <w,v> + t²<M Dw, Dv> = <f,v> + t<F,Dv>  for all v in V.      (W)
R_t f = w for F = 0, so R_t = (1+t²L)⁻¹. Θ_t F = w for f = 0 and forcing MF.
(θ_t of the paper is Θ_t up to sign convention.) P_t is R_t for A = 1. Scale sums use t=2^k for k in ℤ. The weak equation also uses arbitrary t>0, including εl.
Constants C depend only on n, λ, Λ.
```

## 1. Elementary facts about (W)

```text
a. Testing with v = w gives ‖R_t‖ ≤ 1 and ‖Θ_t F‖ ≤ (Λ/√λ)‖F‖. For the Laplacian we use t‖DP_t f‖ ≤ ‖f‖.
b. For y in V: t Θ_t D y = y - R_t y. [Put w = Θ_t D y and q = y - tw; then <q,v> + t²<MDq,Dv> = <y,v>.] So ‖Θ_t D y‖ ≤ 2‖y‖/t.
c. For x in D(L): Θ_t D x = t R_t L x.
d. For g in V, f = R_s g: ‖f-g‖ ≤ C s‖Dg‖ and ‖D(f-g)‖ ≤ C‖Dg‖. [f-g solves (W) with forcing -sMDg.] Also Lf = (g-f)/s².
e. D(L) is dense in V. At scale 1 let T invert the form operator on V in (W), so R₁ = j T j*.
   If x in V is orthogonal to D(L) in V, it is orthogonal to T j* H. Hence j T* x = 0.
   Injectivity of j and invertibility of T imply x = 0.
```

## 2. Square root (abstract, L injective maximal accretive on H)

```text
The argument in Kato/Sqrt/Cayley.lean uses the Cayley transform.
A maximal accretive R has graph {((1-E)x, (1+E)x)} for a contraction E. With C the same transform of L, R² = L with domains
iff 2E = C(1+E²) and CE = EC.
Iterate X ↦ C(1+X²)/2 from 0, dominated by scalar iteration at C = 1. The equation sends fixed vectors of E to fixed vectors of C, so I−E is injective. Together with contractivity this gives a maximal accretive graph.
Uniqueness: a second root F solves the same equation and commutes with C, hence with E; the parallelogram law gives E = F.
Adjoint: E* solves the equation for C*, so roots of formally adjoint operators are formally adjoint.
Quadratic estimate, for any maximal accretive S: with N_t = (1+tS)⁻¹ and z = N_t N_2t g,
  ‖N_t g‖² - ‖N_2t g‖² = ‖z+2tSz‖² - ‖z+tSz‖² = 2t Re<Sz,z> + 3t²‖Sz‖² ≥ 3‖tSz‖².
Telescoping over t = 2^k: Σ_k ‖t S N_t N_2t g‖² ≤ ‖g‖²/3.
With S² = T: t‖Sy‖ ≤ 2‖y‖ + t²‖Ty‖ [(1+tS)(1-tS)y = y - t²Ty and ‖(1+tS)⁻¹‖ ≤ 1].
For T=S² maximal accretive put c=(1+t²T)⁻¹z. Lean writes S(1+t²T)⁻¹g=2Sz−Sc+3tTc. Since ‖Sc‖≤‖Sz‖ and t‖Tc‖≤4‖Sz‖, the squared term is bounded by 75 times the telescoping difference. Summing gives (Q) with C=75.
  Σ_k ‖t S (1+t²T)⁻¹ g‖² ≤ 75‖g‖².                (Q)
```

## 3. Reduction of √L to a dyadic square function

```text
Write R for the root, R_t for the resolvent and R* for the root of L*. For x in D(L) put g = Rx. Then
R_t - R_2t = 3t² L R_t R_2t, and R_t h -> h (t->0); R_t Rx -> 0 (t->∞) as ‖t R R_t x‖ ≤ 4‖x‖. So
Pair the resolvent differences with g and sum first for −N ≤ k < N. Passing to the limit gives
  <Rx,g> = Σ_k <3t²L R_t R_2t Rx, g> = (3/2) Σ_k <Θ_2t D x, t R* R_t* g>,  t = 2^k.
Apply Cauchy–Schwarz and (Q) for S = R*, T = L*. Cancel ‖g‖ if positive (otherwise the bound is immediate).
  ‖Rx‖ ≤ C (Σ_k ‖Θ_{2^k} D x‖²)^{1/2}.
Hence, if (S): Σ_k ‖Θ_{2^k} D x‖² ≤ C‖Dx‖² for x in V, then ‖Rx‖ ≤ C‖Dx‖ on D(L), and by 1e and closedness V ⊂ D(R)
with the same bound. The same holds for L*. Lower bound: for x in D(L),
  λ‖Dx‖² ≤ Re<Lx,x> = Re<Rx,R*x> ≤ C‖Rx‖‖Dx‖.
D(L) is a core of R, so D(R) ⊂ V and λ‖Dx‖ ≤ C‖Rx‖ on D(R). This gives D(R) = V and both estimates.
The core approximation uses R_t x → x and R R_t x = R_t Rx → Rx as t → 0.
```

## 4. Laplacian facts by telescoping (A = 1, P_t self-adjoint, Δ₀ = -Δ)

```text
a. Σ_k ‖2^k D P_{2^k} h‖² ≤ C‖h‖² for h in H. Set x = P_s h, z = P_{2s} h.
   Test the two weak equations against each other's solutions and their difference to get
   Re<x-z,h> = 3s²‖Dz‖² + ‖x-z‖² + s²‖D(x-z)‖² ≥ 3s²‖Dz‖². Sum by telescoping.
b. Σ_k ‖2^{-k}(1-P_{2^k})x‖² ≤ C‖Dx‖² for x in V. Write z = P_{2s} x, d = P_s x - z, e = x - z.
   Subtraction gives <d,v> + s²<Dd,Dv> = (3/4)<e,v>. Take v = d to get ‖d‖ ≤ (3/4)‖e‖.
   Take v = e and use 4s²<Dz,Dd> = <e,d>. Then s² Re<Dd,Dx> ≥ (3/16)‖e‖². Telescope again.
c. Translations: ‖τ_h u - u‖ ≤ |h|‖Du‖ on V. ∂_j P_t x = P_t ∂_j x for x in V, since P_t commutes with τ_h.
d. Summing P_{2^j}h - P_{2^{j+1}}h over −N ≤ j < N gives P_{2^{-N}}h - P_{2^N}h, which tends to h.
   For small scales use 1d and density. For large scales ‖P_s D*F‖ ≤ ‖F‖/s on weak divergences.
   These are dense since D is injective on V for n ≥ 1.
```

## 5. Principal part. Goal, for x in V:

```text
Σ_k ‖Θ_k Dx - γ_k·A_k Dx‖² ≤ C‖Dx‖².                        (PP)
Here Θ_k, R_k and P_k denote operators at t = 2^k. A_k averages over dyadic cubes of side 2^k.
Off-diagonal bound for measurable E, B and F supported in B, with d a nonnegative lower bound on their separation:
  ‖1_E Θ_t F‖ ≤ C exp(−c d/t)‖F‖.
Test (W) for w = Θ_t F with ψw, where ψ = exp(2cφ/t) for smooth bounded 1-Lipschitz φ.
For c sufficiently small in terms of λ, Λ, ellipticity absorbs the terms from Dψ, giving ∫ψ|w|² ≤ C∫ψ|MF|².
Tau Ceti's setIntegral_le_exp_neg_mul_integral_of_forall_integral_exp_mul_le gives decay between the sets.
γ_k(x)·w = Σ_{Q'} (Θ_k 1_{Q'} w)(x), a sum over level-k cubes converging in L² of each cube, so ∫_Q |γ_k|² ≤ C|Q|
and ‖γ_k·A_k F‖ ≤ C‖A_k F‖. Only countably many γ_k occur, so no joint measurability in t is needed.
Dx = D(1-P_k)x + DP_k x splits (PP) into three terms.
i.   ‖Θ_k D(1-P_k)x‖ ≤ 2·2^{-k}‖(1-P_k)x‖; use 4b.
ii.  For v in Vⁿ and Q a level-k cube, write Q_p = Q + 2^k p. On Q the error is Σ_p Θ_k(1_{Q_p}(v−v_Q)).
     Exponential decay bounds each squared term with weight (1+|p|)^{−4n−2}. Weighted Cauchy–Schwarz leaves
     C Σ_p (1+|p|)^{−2n−2} ‖v−v_Q‖²_{L²(Q_p)} as a bound for the squared error on Q.
     Jensen bounds the local norm squared by |Q|^{-1} ∫_{Q_p} ∫_Q |v(y)−v(x)|² dx dy.
     Put y = x+h, sum over Q and use 4c. The result for each p is at most C(1+|p|)² 2^{2k}‖Dv‖².
     Summability of (1+|p|)^{−2n} gives ‖Θ_k v−γ_k·A_k v‖ ≤ C2^k‖Dv‖.
     Apply to v = D P_k x: v_j = P_k ∂_j x by 4c, and use 4a for h = ∂_j x.
iii. Σ_k ‖A_k(1-P_k)h‖² ≤ C‖Dx‖² for h = each component of Dx. Use differences of adjacent resolvents.
   h = Σ_j g_j with g_j = P_{2^j}h - P_{2^{j+1}}h, so g_j is in H¹ and g_j = D*F_j weakly, F_j = s²(4DP_{2s}h - DP_s h), s = 2^j.
   With σ_j = ‖2^j DP_{2^j}h‖ + ‖2^{j+1}DP_{2^{j+1}}h‖: ‖F_j‖ ≤ 2·2^jσ_j, ‖g_j‖² ≤ 2σ_j², 2^j‖Dg_j‖ ≤ σ_j.
   For j ≥ k, ‖(1-P_k)g_j‖ ≤ 2^{k-j}σ_j. For j < k, ‖P_kg_j‖ ≤ 2·2^{j-k}σ_j and ‖A_kg_j‖² ≤ C2^{j-k}σ_j² (box cut-off, layer width 2^j).
   Discrete Schur on ℤ and Σσ_j² ≤ C‖h‖² (4a) finish the proof.
Cube lemma (used in 6ii): |∫_Q ∂_i u|² ≤ C l(Q)^{n-1} ‖u‖_{L²(Q)}‖Du‖_{L²(Q)} + C l(Q)^{n-2}‖u‖²_{L²(Q)}, u in V.
     Use a cutoff within distance δ of the boundary, 0 < δ ≤ l/4 for l = l(Q).
     For positive local norms take δ=min(‖u‖/‖Du‖,l/4). If ‖Du‖=0 take l/4. If only ‖u‖=0 use arbitrarily small positive δ in the cutoff bound.
```

## 6. Carleson bound and T(b)

```text
Embedding: if Σ_{Q'⊂Q} ∫_{Q'}|γ_{Q'}|² ≤ C|Q| for all dyadic Q (CB), then Σ_k ‖γ_k·A_k F‖² ≤ C‖F‖². With (PP) this gives (S).
Proof of (CB). Fix dyadic Q of side l, unit w in Cⁿ, ε in (0,1). g = η_Q(x) Σ_i (x-x_Q)_i w_i (no conjugate) with η_Q = 1 on Q, supported in a
fixed dilate, so g in V, Dg = w on Q, ‖Dg‖² ≤ C|Q|. f = R_{εl} g in D(L).
i.   By 1d, ‖Df‖² ≤ C₃|Q| with C₃ independent of ε, ‖f-g‖ ≤ Cεl‖Dg‖.
ii.  Cube lemma for f-g: |avg_Q Df - w| ≤ Cε^{1/2}. Choose ε with Re<w, avg_Q Df> ≥ 7/8.
iii. For 2^k ≤ l: ‖Θ_k Df‖ = ‖2^k R_k Lf‖ ≤ 2^k (εl)^{-2}‖f-g‖ ≤ C 2^k (εl)^{-1}‖Dg‖, so Σ_{2^k≤l}‖Θ_k Df‖² ≤ Cε^{-2}|Q|.
     With (PP): Σ_{2^k≤l} ∫_Q |γ_k·A_k Df|² ≤ C_ε|Q|.
iv.  Tau Ceti `exists_stoppingCubes_sawtooth` (F = Df, M = C₃, β = 7/8), then `dyadicCarlesonNorm_le_div_of_sawtooth` for each
     cone around w, then `dyadicCarlesonNorm_restrict_support_le_of_cone_cover` over a finite net of w. No a priori finiteness needed.
The global cut-off g avoids the need for Lemma 2.2, Lemma 2.3 and the cut-off argument in Lemma 5.5 of AHLMT.
```
