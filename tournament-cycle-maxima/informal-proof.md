# Extremal cycle counts in tournaments

## 1. The comparison estimate

Write J for the all-ones matrix. Take Aᵢⱼ = 1 on forward arcs, −1 on reverse arcs and 0 on the diagonal. The aim is to separate the part of the count common to doubly regular tournaments from two penalties for failure of balance.
**Notation.** T has order n ≥ 1, A is its ±1 skew matrix, s = A𝟏, σ = |s|², M = AAᵀ = −A², E = M − nI + J, e = ΣE_ij², W = J + A. All σ and e are integers. Entries of E are at most n in size and E_ii = 0. For i ≠ j, M_ij = −1 + E_ij.

> **Theorem.** Let m ≥ 5, 4 ∤ m. There are a function D_m(n) and constants c, C, n₀ > 0 with
> 2^m·m·c_m(T) ≤ D_m(n) − c(n^{m−3}σ + n^{m−5}e) + C·n^{m−5} for every tournament T of order n ≥ n₀,
> and |2^m·m·c_m(T) − D_m(n)| ≤ C·n^{m−5} if T is doubly regular.

We will use the gap e² ≥ n for regular tournaments that fail double regularity.

## 2. Proof of the estimate

### 2.1 Three parts

2^m·m·c_m(T) is the sum over injective x : ℤ_m → V of w(x) = Π W(x_i, x_{i+1}). Let N(x) be the number of pairs i < j with x_i = x_j. For every x

1{x injective} = 1 − N(x) + (N(x) − 1)·1{N(x) ≥ 2}.

Hence 2^m·m·c_m = **tr W^m − Q + G**, where

* Q = Σ_{i<j} Σ_{x_i = x_j} w(x) = (m/2) Σ_{a=1}^{m−1} Σ_v (W^a)_vv (W^{m−a})_vv,
* G = Σ over x with N(x) ≥ 2 of (N(x) − 1)w(x). Such x take at most m − 2 values.

### 2.2 The trace and Q

Scale by n and set t = 1/n, X = σ/n³ ≤ 1/2, Y = e/n⁴, B = A/n, P = M/n², F = E/n².

**Norm bound.** For every real vector v we have 2|Av|² ≤ n(n−1)|v|². Set w = Av and assume w ≠ 0, since otherwise the bound is immediate. Skew symmetry gives v ⊥ w and v·Aw = −|w|². Project each row of A onto the two orthogonal directions v and w and sum the squared lengths. Bessel’s inequality gives

|w|²/|v|² + |Aw|²/|w|² ≤ Σ A_ij² = n(n−1).

Cauchy–Schwarz gives |w|²/|v|² ≤ |Aw|²/|w|², proving the bound. Taking v = 𝟏 and v = s yields X ≤ 1/2 and |As|² ≤ n²σ/2. Since P = BᵀB, its eigenvalues lie in [0, 1/2].

**(a) tr W^m ≤ n^m − (3/20)·n^{m−3}σ** for every tournament, if m ≥ 7 is odd or m ≥ 10 is 2 mod 4.
Let λ = c + id run through the eigenvalues of W/n. Since W + Wᵀ = 2J is positive semidefinite, c ≥ 0. The traces of W, W², W³ give Σλ = 1, Σλ² = t, Σλ³ = 1 − 3X. If d ≠ 0 the conjugate also occurs, so 2c ≤ 1 and 2d² ≤ Σd² ≤ Σc² ≤ 2c² + (1−2c)². So |λ|² ≤ 1/2 − 2c(1−2c) ≤ 1/2. Now Re (id)^m ≤ 0, so Re λ^m ≤ m·c·|λ|^{m−1} ≤ (7/8)c. Also Re λ³ ≥ −3cd² ≥ −(3/2)c. Hence Re λ^m ≤ (1/20)Re λ³ + (19/20)c. For real λ in [0,1] this is clear. Sum over λ.

Direct expansion for m = 5 and 6 gives tr W⁵ = n⁵ − 5n²σ + 5|As|² ≤ n⁵ − (5/2)n²σ, and tr W⁶ = n⁶ − tr M³ − 6n³σ + 6n|As|² + 3σ² ≤ n⁶ − tr M³ − (3/2)n³σ, by |As|² ≤ n²σ/2 and σ ≤ n³/2.

**(b) Crude bounds.** Let w_i = (W/n)^i𝟏 = 𝟏 + r_i. By induction |r_i| ≤ C|B𝟏|, |r_i(v)| ≤ C, |𝟏·r_i| ≤ C|B𝟏|² = CnX. With (W/n)^a − B^a = Σ_i (W/n)^i (J/n) B^{a−1−i} this gives
((W/n)^a)_vv = t + (B^a)_vv + ℓ_a(v), |Σ_v ℓ_a(v)| ≤ CX, Σ_v ℓ_a(v)² ≤ CtX.

**(c) Q.** Odd powers of B have zero diagonal and (B^{2j})_vv = (−1)^j(P^j)_vv, with P_vv = t−t². For j≥2 the diagonal of P^j lies between zero and (P²)_vv ≤ 3t²+2f_v, where f_v=Σ_u F_vu²≤t and Σ_v f_v=Y. Separate a constant β of size at most t from the diagonal of B^a for a ≥ 1, leaving an error bounded by 3t²+2f_v. The constant portion uses the signed sum of ℓ and costs O(tX). If X=0 then ℓ vanishes. Otherwise integrality gives X≥t³. Put L=40/δ. Apply xy≤Lx²+y²/L separately with x=|ℓ(v)| and y=3t² or 2f_v. Summing gives at most 2LCtX+9X/L+4tY/L since nt⁴=t³ and f_v²≤tf_v. Products of two corrections cost O(tX). Taking δ sufficiently small for the finitely many terms and n sufficiently large makes the total error arbitrarily small compared with X+tY.

What remains is (m/2)[(m−1)t + 2tΣ_{j=1}^{R}(−1)^j tr P^j − [m even] Σ_{j,k ≥ 1, j+k=m/2} Σ_v (P^j)_vv(P^k)_vv], R = ⌊(m−1)/2⌋.

**(d) Spectrum.** Let z_i in [0, 1/2] be the eigenvalues of P and z₀ the least. Then z₀ ≤ X because 𝟏ᵀP𝟏 = nX. Put ε_i = z_i − t. Over i ≠ 0: Σε_i = −z₀ and Y − 2tX − X² ≤ Σε_i² ≤ Y. From z^j = t^j + jt^{j−1}ε + ε²g_j(z), g_j(z) = Σ_{i≤j−2}(i+1)t^i z^{j−2−i} ≥ 0,
tr P^j = (n−1)t^j + O(X) + Σ_{i≠0} ε_i²g_j(z_i), with O(tX + X²) for j ≥ 2.
The first term is the doubly regular value. Σ_{j=2}^{R}(−1)^j g_j(z) = 1 − z + z² − … + O(t) ≥ 1/4 for sufficiently large n, since the alternating sum without the error is at least 1 − z ≥ 1/2. So for odd m the loss is at least (m/4)·tY up to O(tX). This settles odd m.

**(e) m = 2K, K odd**. Chebyshev's inequality for the moments Σ_i z_i^j u_i(v)² = (P^j)_vv gives, for j, k ≥ 1 with j + k = K,
(P^j)_vv(P^k)_vv ≤ P_vv(P^{K−1})_vv = (t − t²)(P^{K−1})_vv, with equality for doubly regular T, where P² = tP.
So the product terms cost at most (m/2)(K−1)(t − t²)tr P^{K−1}, and exactly this in the doubly regular case.
* *K ≥ 5.* The leading polynomial in the coefficient of mtε² is Σ_{j=0}^{K−3}(−z)^j − ((K−1)/2)z^{K−3}. On [0, 1/2] the alternating sum through degree K−4 is at least 1−z, and ((K−3)/2)z^{K−3} ≤ 1/4. Thus the polynomial is at least 1/4, with equality at K = 5 and z = 1/2. The coefficient is at least 1/4 − O(t). The loss is therefore at least (m/4)tY − O(t²Y + tX), hence at least (m/8)tY − O(tX) for sufficiently large n. For the trace, if T is regular, tr(W/n)^m = 1 − tr P^K ≤ 1 − (n−1)t^K by convexity. Otherwise (a) suffices, since (n−1)t^K ≤ t⁴ ≤ tX.
* *K = 3.* The coefficient is 1 − 1 = 0. The trace supplies the missing loss. Since g₃(z) = z + 2t ≥ 2t, part (d) gives tr(P³) ≥ (n−1)t³ − 3t²z₀ + 2t(Y − 2tX − X²) ≥ (n−1)t³ + 2tY − 9tX. Here z₀ ≤ X ≤ 1/2 and t ≤ 1. This is `trace_three` in MCycles/Expand.lean. Together with the direct sixth-power expansion in (a), it gives the required penalty.

### 2.3 Patterns with loss at least two

Group the x in G by the partition ker x of ℤ_m into k ≤ m − 2 classes. Expand Π(1 + A) over the k distinct vertices and cancel double edges. So G is a finite sum of terms ±S_H, S_H = Σ over injective y : V(H) → V of Π_{ij∈H} A(y_i, y_j), H a simple graph on k vertices. Let λ = m − k ≥ 2 and L(H) = Σ_v ⌊(d_v − 1)/2⌋ (0 for d_v = 0). A class of size q has degree at most 2q, so **L ≤ λ**.

> **Lemma G.** If λ ≥ 2 and L(H) ≤ λ there is U(n) such that for every δ > 0 there is C with
> |S_H − U(n)| ≤ n^{k+λ−5}(δ(n²σ + e) + C) for all tournaments of all orders n ≥ 1.

*Proof.* Induction on k. An error is small if it is at most C·n^{k+λ−6}(n²σ + e) or C·n^{k+λ−5}. Sum over a vertex w of degree at most 2, all other vertices fixed, z running over the other vertices.
* *Degree 0:* factor n − k + 1.
* *Degree 1, neighbour x:* Σ_w A_xw = s_x − Σ_z A_xz. As s is integral, |s_x| ≤ s_x², so the first term is at most n^{k−2}σ, small. The others have k − 1 vertices, λ + 1, and L grows by at most 1.
* *Degree 2, neighbours x ≠ y:* Σ_w A_xw A_yw = −1 + E_xy − Σ_z A_xz A_yz. The term −1 and the sum over z have λ + 1, and L grows by at most 1. As |E_xy| ≤ E_xy², the term with E_xy is at most n^{k−3}e, small if λ ≥ 3. For λ = 2 see below.

If all degrees are at least 3 then k = 0, or k ≥ 4 and L ≥ k. The case k = 0 is a function of n. If λ ≥ 5 the trivial bound n^k is small. Otherwise k = 4 and H = K₄, and S_H = 0 since exchanging two vertices changes the sign.

*One E-edge xy, λ = 2, L ≤ 2 where the E-edge counts in the degrees.* Continue with vertices w ∉ {x, y}. Degree 0 as before. For degree 1 and 2 every resulting term is at most E², or |E||s| ≤ E² + s², or |E||E′| ≤ E² + E′² per tuple, which is small. If all other vertices have degree at least 3 there are none, or at least two. Three or more give L ≥ 3. Exactly two are joined to each other and to x and y, so x and y have degree at least 3 and L = 4. With none, the sum is ΣE_xy = σ, or ΣE_xy A_xy = 0. ∎

If T is doubly regular then σ = e = 0, so G is U(n) up to C·n^{m−5}. This and 2.2 prove the Theorem. ∎

## 3. From the estimate to the maximum

In trace_bijective (in namespace SavchenkoEight), the inverse to tracing a cycle from a moved point sends each listed vertex to the next and fixes the complement. Injectivity makes the inverse well defined. There are exactly m choices of the marked point. Each forward arc contributes 2 to W, giving the normalization in count_parts.

The identity `doublyRegular_iff` in Bridge identifies double regularity with zero row sums and pairwise row inner products −1. Indeed, regularity means A𝟏 = 0. Under this assumption, for y in the out-neighborhood of v, twice the sum of A_yw over w in that neighborhood equals −A_yv + M_vy = 1 + M_vy. For y in the in-neighborhood, twice the corresponding sum equals −A_yv − M_vy = −1 − M_vy. These follow by writing twice the two neighborhood indicators as 1 − 1{v = w} ± A_vw. Both neighborhoods of every vertex are therefore regular exactly when M_vy = −1 for all distinct v, y. This gives double regularity exactly when σ = e = 0.

If σ is positive it is at least one. Otherwise E is symmetric with zero trace. If E is nonzero, take an eigenvector for a positive eigenvalue. Regularity makes it perpendicular to the constant vector and makes A commute with E. Both the vector and its image under A are supported on the r nonzero rows of E. The squared norm ratio exceeds n by the eigenvalue equation and is at most r² by Cauchy–Schwarz. Integrality gives r ≤ e. Thus the gap lemma gives e² ≥ n when e is positive. Thus n²σ + e grows uniformly outside the doubly regular class. In combining the two estimates, take each error coefficient to be one quarter of the loss coefficient, leaving half the loss. Eventually the remaining loss exceeds both bounded errors after division by n^(m−5). This proves strict comparison. The finite nonempty set of counts has a greatest element. Any witness outside the class loses to a member, so the same greatest element belongs to both sets.

For n ≥ 2 take distinct vertices a, b in a doubly regular tournament. Expanding Σ_k (1 + A_ak)(1 + A_bk) using the zero row sums and M_ab = −1 gives n − 1. The terms k = a, b contribute 2 in total, each common out-neighbor contributes 4, and all other terms vanish. Thus n = 4q + 3, where q counts common out-neighbors.

For existence, at primes p ≡ 3 modulo 4 orient a difference forward when it is a nonzero square. Negation exchanges the two signs. The quadratic character correlation for distinct translates is −1 and the row sums vanish, giving double regularity by Bridge. Primes in this progression exceed any prescribed bound and the threshold together. Applying the maximum argument there proves most_cycles_attained.

## 4. A finite six-cycle bound at orders one modulo four

Let n ≥ 9 with n ≡ 1 modulo 4. Let T be any tournament of order n and S a nearly doubly regular one of that order. We show

> 384(c₆(T) − c₆(S)) ≤ 20n(n−1)(n−5).

Use A, M, E as in §1 for S. Near double regularity means that S is regular and every in- and out-neighborhood induces a near regular tournament. Near regularity is equivalent to every signed row sum being ±1. Indeed the signed row sum is outdegree minus indegree, and the row sums total zero, so the two values occur equally often. By the neighborhood identities of §3, the condition on S is therefore equivalent to regularity together with |M_ij + 1| = 2 for all i ≠ j. Thus E has zero diagonal, off-diagonal entries ±2 and row sums zero.

Write D(n) = (n+1)n(n−1)(n−3)(n²−6n+3). The general six-cycle upper bound (Appendix A) gives 384c₆(T) ≤ D(n). For S, the six-cycle identity with the signed row sums set to zero gives

> 384c₆(S) = n⁶ − 9n⁵ + 21n⁴ − 22n³ + 9n + 21 tr(M²) − tr(M³).

Set L = nI − J. Since M = L + E, L² = nL, LE = EL = nE and tr(E) = 0, we have

> tr(M²) = n²(n−1) + tr(E²),
> tr(M³) = n³(n−1) + 3n tr(E²) + tr(E³).

Substituting gives D(n) − 384c₆(S) = (3n−21) tr(E²) + tr(E³). Symmetry gives tr(E²) = 4n(n−1). Only ordered triples of distinct indices contribute to tr(E³) = Σ E_ij E_jk E_ki, and each product is at most 8. Hence

> 384(c₆(T) − c₆(S)) ≤ (3n−21)·4n(n−1) + 8n(n−1)(n−2) = 20n(n−1)(n−5).

Both classes are finite and nonempty. Taking a maximizer in each and dividing by 384 gives the claimed upper bound on the gap. Inclusion gives its lower bound of zero.

## Appendix A. Why the polynomial upper bound holds for n ≥ 7

### A.1 Walk counts

A cycle permutation fixes everything outside one orbit. Starting at any moved point and iterating gives an injective cyclic sequence. Conversely the sequence determines every successor and the starting point. Thus a cycle of length m ≥ 2 contributes m sequences. Write B for the adjacency matrix. The trace of B⁶ counts closed walks with a chosen start. Equal vertices one or two steps apart would force a loop or opposite arcs. Only three opposite pairs can coincide.

Apply inclusion–exclusion to those pairs. Each single constraint contributes the sum of squared diagonal entries of B³. Each double constraint contributes the sum over i,j of Bᵢⱼ times the square of (B²)ⱼᵢ, since a repeated arc has a zero-one indicator. The triple constraint gives tr(B³). Subtract three single terms, add three double terms and subtract the triple term to obtain 6c₆.

### A.2 The deficit

Set A = B − Bᵀ, M = AAᵀ, s = A1, t = As, σ = Σsᵢ² and τ = Σtᵢ². Substitute 2B = J − I + A with J all ones. Expand the four sums using Aᵀ = −A, A² = −M and J² = nJ. The terms with J reduce to row sums and the pure even powers give traces. Collecting terms as in `SixGap.cycleCount_six_identity` gives D(n) − 384c₆ as the sum of

* tr(M³) − 21 tr(M²) − n²(n−1)(n−21), and
* (6n³−48n²+84n−66)σ + 3Σ(sᵢ⁴−4sᵢ²tᵢ) − (6n−42)τ − 3σ².

The expansion uses rationals, then casts the integer entries and traces back by injectivity.

Write e = ‖M−nI+J‖² using squared Frobenius norm. Expanding gives tr(M²) = n²(n−1) − 2σ + e. The first term above becomes ‖AM−nA‖² + (2n−21)(e−2σ). For the second term use Σtᵢ = −σ, so Cauchy gives nΣ(sᵢ²−2tᵢ)² ≥ 9σ². The nonnegative triangle count gives 3σ ≤ n(n²−1). For the norm estimate in `norm_bound`, s and t are orthogonal by skew symmetry. If either vanishes the estimate is immediate. Otherwise project every row of A onto both directions and sum Bessel’s inequality. This gives τ/σ + ‖At‖²/τ ≤ n(n−1). Since s·At = −τ, Cauchy bounds the second summand below by τ/σ. Hence 2τ ≤ n(n−1)σ. Substitution bounds the second term below by (2n³−21n²+70n−75)σ for n ≥ 9. For n ≥ 11 the combined coefficient is at least 814 by expansion at 11. Thus the deficit is at least 814σ + e.

### A.3 The remaining orders

Instead use ‖AM−(21/2)A‖² ≥ 0. This bounds the first term below by −n(n−1)(n−21/2)². Completing the same score squares leaves a quadratic lower bound with quadratic coefficient 27/n−3 and linear coefficient 6n³−48n²+84n−66−(3n−15)n(n−1). At 10 each row sum is odd, so n ≤ σ ≤ n(n²−1)/3. Substitution gives strict positivity throughout this interval. At 9 one obtains 384c₆ ≤ 129762−312σ, hence c₆ ≤ 337 by integrality, which suffices since D(9) = 129600.

The Lean helper `SixGap.six_cycles_upper` proves the polynomial bound for n ≥ 7. Section 4 uses only its restriction to n ≥ 9. At eight the same even-order estimate uses 8≤σ≤168 and the quadratic is positive there.

At seven each six-cycle misses one vertex. Relabeling each deletion reduces the problem to at most five Hamiltonian cycles on six vertices. Fix vertex zero as the start, list the 120 permutations of the remaining vertices, and encode each arc i→j by 6i+j. Branch over the 15 unordered pairs, discarding the orders using the forbidden direction and stopping once at most five remain. The Lean kernel evaluates `SixGap.ham_check` for this bound and `SixGap.mem_orders6` for coverage of all distinct orders. The lemma `SixGap.atMostFive_sound` justifies pruning because no compatible order can use a forbidden arc. The proof injects the valid rooted sequences into the surviving lists, so at seven there are at most 7·5 = 35 = D(7)/384 cycles.


### A.4 Equality and sharpness

At nine the polynomial is not divisible by 384. At eight and ten we have strict inequality. From eleven equality forces σ = e = 0 by A.2. The neighborhood calculation in §3 identifies this condition with double regularity. Conversely substituting M = nI−J and s = 0 gives equality. In particular a prime-order witness from §3 can be chosen beyond any prescribed order and eight, giving unbounded attainment. At seven, reversing the triangle 0 → 1 → 3 → 0 in the quadratic residue tournament gives the matrix in Tie.lean. Its Gram entries fail the doubly regular test and the six-cycle formula gives 35. For (15) subtract D(n) from (n+1)n(n−1)(n−2)(n−3)(n−4). The difference is 5(n+1)n(n−1)(n−3) > 0, proving the strict comparison at six.

## Appendix B. Five-cycle extremizers

### B.1. From cycles to a trace

For a tournament T let B be its adjacency matrix and A = B − Bᵀ. Write J for the all-ones matrix. Then 2B = J + A − I. A directed simple cycle is a permutation cycling its vertices and fixing the rest. Pairing the permutation with a moved vertex gives an injective cyclic listing by iteration. Conversely the listing specifies the starting vertex and successor permutation. Thus for length m ≥ 2 the number of listings is m times the count.

Every closed directed walk of length five is simple. A repetition would give a closed part of length one or two by taking the shorter cyclic gap, contradicting looplessness or orientation. Thus tr(B⁵) = 5c₅.

Put s = A1, σ = sᵀs, τ = ‖As‖², M = AAᵀ and S₄ = tr(M²). Expand tr((J+A−I)⁵) by cyclicity. A factor J converts a trace to a sum of entries and separates adjacent blocks of powers of A. The sums of entries of A through A⁴ are 0, −σ, 0, τ by skew symmetry. Odd traces vanish, tr(A²) = −n(n−1) and tr(A⁴) = S₄. Collecting terms gives

    160c₅ = n⁵ − 5n⁴ + 10n³ − 6n − (5n²−20n+30)σ − 5S₄ + 5τ.

### B.2. The equality class

A regular tournament has s = 0 and conversely. Near regularity means all row sums have absolute value one. Indeed each sum is the order minus one minus twice the indegree, and the sums total zero, forcing equal multiplicities. Adding a vertex whose incident signs cancel those sums makes a regular tournament. Deleting one vertex from a regular tournament reverses the construction. This includes deletion from a singleton.

In a regular tournament, restrict row y to the out-neighbours of v when v beats y, or to the in-neighbours when y beats v. Expanding the neighbourhood indicator using A and excluding v gives twice the restricted row sum equal to 1+Mᵥᵧ or −1−Mᵥᵧ respectively. Hence near regularity on both sides is equivalent to (Mᵥᵧ+1)² = 4 for all distinct pairs, or entries 1 and −3 as the two allowed values. For a nonempty nearly doubly regular tournament the two neighbourhoods each have size (n−1)/2, necessarily even.

### B.3. Controlling the deficit

Let E be the sum of (Mᵢⱼ+1)² over ordered distinct pairs. Since M has diagonal n−1 and total sum σ, S₄ = n²(n−1) − 2σ + E. Substitution gives the proposed numerator minus 160c₅ as

    D = 5(E−4n(n−1)) + (5n²−20n+20)σ − 5τ.

This vanishes on the equality class at every order. Now assume n ≡ 1 modulo four. Each row sum is even. Let r count those congruent to two modulo four, so 4r ≤ σ. For distinct i,j, sum the identity xy ≡ x+y−1 modulo four for the two signs in each column outside i,j. The two omitted entries cancel by skew symmetry. Hence Mᵢⱼ ≡ sᵢ+sⱼ−n+2 modulo four. When the even row sums agree modulo four, Mᵢⱼ+1 is two modulo four. Each such ordered pair contributes at least four, giving E ≥ 4(n(n−1)−2r(n−r)).

For any vector v, w = Av is orthogonal to v. When both are nonzero, projecting each row of A onto these two directions and summing yields

    ‖A‖²_F ≥ ‖w‖²/‖v‖² + ‖Aw‖²/‖w‖² ≥ 2‖w‖²/‖v‖²,

by Cauchy–Schwarz and vᵀAw = −‖w‖². The zero cases are immediate after clearing denominators. Taking v = s gives 2τ ≤ n(n−1)σ. For n ≥ 13 subtracting at most 40nr ≤ 10nσ for the mixed pairs leaves D ≥ (5n²/2−55n/2+20)σ ≥ σ.

At n = 9 the positive term is 245σ. If σ ≤ 8 then evenness gives 2Σ|sᵢ| ≤ σ, hence τ ≤ 9σ²/4 and 5τ ≤ 90σ. Also 40r(9−r) ≤ 320r ≤ 80σ. Otherwise integrality gives σ ≥ 9 and 5τ ≤ 180σ. For r = 0, 1, 2 the mixed loss is at most 560 ≤ 64σ. For r ≥ 3 it is at most 240r ≤ 60σ. Again D ≥ σ.

Thus equality forces regularity. Now every summand of E is at least four and equality forces each to be four. Section B.2 gives the converse characterization. Clearing denominators transfers the calculation to integers. Applying the value formula to any nearly doubly regular tournament of the same order gives the direct comparison.

### B.4. Attainment

On residues modulo nine orient i toward j for j−i in {2,3,4,8}. This is Savchenko’s example in [arXiv:2403.07629v1, p. 13](https://arxiv.org/pdf/2403.07629v1#page=13). Modulo thirteen use {1,2,3,5,6,9}. Each list selects one of each pair of opposite nonzero residues. For each example Lean checks every row sum and each off-diagonal scalar product using finite sign functions equal to the corresponding matrix entries. Section B.2 therefore applies. Substitution yields 180 and 1482, so the upper bounds are maxima at these two orders.

### B.5 The doubly regular case

Adding 20n(n−1) to the deficit in B.3 gives 5(e+(n−2)²σ−τ), using the same deviation e as in A.2. By 2τ ≤ n(n−1)σ this is at least 5e + (5/2)(n²−7n+8)σ. From seven the coefficient is positive. Equality holds exactly when e = σ = 0, which characterizes double regularity. For a nearly doubly regular comparator of order at least seven the order is one modulo four by B.2, hence at least nine. Thus B.3 and this comparison give both clauses of five_cycles_extremizers.

## Appendix C. Joint bound and maxima

Set b = n(n−1), P = b(n³−4n²+n−14) and X = (P−160c₅)/5. The off-diagonal sum in B.3 is e since the diagonal of M−nI+J vanishes. Consequently X = e−4b+(n−2)²σ−τ at every order.

Let Q denote the second term of A.2 and put L = ‖AM−(n+4)A‖². Expand L as tr(M³)−2(n+4)tr(M²)+(n+4)²b. Substitute tr(M²) = nb−2σ+e in the six-cycle deficit. Collecting terms gives

    D(n) − 384c₆ − 4b(2n−17) − (2n−13)X
      = L + [Q − (2n³−21n²+70n−75)σ] + (6n+3)σ + (2n−13)τ.

All four terms on the right are nonnegative for n ≥ 9 by A.2. Multiplying by five yields joint_cycles with no congruence assumption. At n ≡ 1 modulo four B.3 gives X ≥ 0, yielding six_cycles_refined even if there is no nearly doubly regular tournament.

For a nearly doubly regular S, X(T) = 32(c₅(S)−c₅(T)). Subtract the lower bound on the deficit of T from the upper bound 20b(n−5) on that of S in §4. Divide by four to obtain

    96(c₆(T)−c₆(S)) + 8(2n−13)(c₅(S)−c₅(T)) ≤ b(3n−8).

By B.3 the second term is nonnegative. Drop it, then take a maximizer separately in each nonempty finite class as in §4. Inclusion gives the lower bound zero. The coefficient improves by 2n−17 over §4. The proof does not imply equality of maxima. Combining this estimate with §3 gives savchenko_14_strengthened.
