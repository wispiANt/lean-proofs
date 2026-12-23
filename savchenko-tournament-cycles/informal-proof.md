# Counting cycles after changing three arcs

We follow the proofs in [Solution.lean](Solution.lean). The questions are Savchenko’s
[Conjecture 1, p. 13, and suggestion, p. 3](https://arxiv.org/pdf/2403.07629v1).
Write $c_m$ for the number of directed simple cycles, identifying cyclic shifts.

## 1. From cycles to products

Mark a moved vertex of a cyclic permutation and list the successive images starting there.
When the support has size $m≥2$, this lists its vertices once and closes up at the mark.
Conversely an injective list of length m with all successive arcs, including the closing arc,
determines that permutation by fixing every unlisted vertex. The first entry recovers the mark.
Thus there are $m c_m$ such lists (`trace_bijective`, `cycleCount_sequences`).

Let $A_{ij}$ be 1 for an arc from i to j, −1 for its reverse and 0 on the diagonal.
Regularity says that the rows sum to zero. Write J for the all-ones matrix,
$B=(J-I+A)/2$ for the adjacency matrix, $M=-A^2=AA^t$, $N=AM$ and $L=M^2$.
Then $M_{ii}=n-1$. Twice the sign row sum of y restricted to the out-neighbours of v
is $-A_{yv}+M_{vy}$, and for the in-neighbours it is $-A_{yv}-M_{vy}$.
Setting the appropriate sum to zero for each $y≠v$ is precisely $M_{vy}=-1$.
Hence double regularity is equivalent, among regular tournaments, to $M=nI-J$
(`doublyRegular_iff`).

## 2. Remove repeated vertices

Weight a cyclic list x by the product of its successive B entries. Nonzero weight
excludes repetitions one or two steps apart, by absence of loops and opposite arcs.
For length seven this leaves seven possible collisions at distance three. For length
eight there are also four antipodal pairs, making twelve possible collisions.
No vertex can occur three times, since three gaps of size at least three would require
at least nine positions. Two identifications that force opposite arcs cannot both hold.

Apply inclusion–exclusion to the remaining collisions. For example a single equality
three steps apart at length eight cuts the walk into two closed walks at a common vertex,
giving $\sum_v (B^3)_{vv}(B^5)_{vv}$. Its rotation multiplicity is eight, versus four for
the antipodal equality. Summing over rotations preserves the total because rotation
permutes all lists. In the order of `sum_injective`, the coefficients after the unrestricted
term are −8, −4 for single collisions, 8, 8, 8, 8, 4, 2 for pairs, −8, −8, −8, −4 for triples
and 1 for quadruples. For seven positions the coefficients are −7, 7, 7, −7.

### Generated lemmas

Python 3 scripts `genincl.py` and `genincl7.py` generate `Incl8` and `Incl7` from the
position equalities and rotations (`genbool.py` supplies the eight-position patterns).
`matching_identity` and `matching_identity7` prove the signed formulas for every Boolean
assignment satisfying the exclusions by `decide +kernel`. The `injective_iff` and
`injective7_iff` proofs check the finite index pairs. The inclusion–exclusion lemmas
verify those exclusions for nonzero walks and handle zero weight separately.
The proof thus needs no assumption about a Python enumeration.

Run `python3 gensums.py` (with `sumshead.txt`) and `python3 gensums7.py` to generate
the corresponding tuple expansions in `Sums8` and `Sums7`. They sum over free positions
by matrix multiplication. `python3 genhad8.py` followed by `python3 genhad7.py` uses
`genhad.py` and SymPy to expand the pair terms from the products of entries of B and its
powers, producing `PairSums` and `PairSums7`. These are development scripts.
The package ships their checked Lean lemmas, so rebuilding needs no generators.

## 3. Collect the matrix sums

Use $AJ=JA=0$ and $J^2=nJ$ to expand powers of B. For each pair sum, add the summand
with its transpose and treat the diagonal separately. Off the diagonal $A_{ij}^2=1$.
The two three-index terms at length eight reduce to traces with
$G_{ij}=B_{ij}(B^2)_{ij}$. Expand $8G=(n-4)J+3I-M+K$ with
$K_{ij}=A_{ij}(n-4-M_{ij})$. Symmetric times skew has zero trace, and cyclically
permuting trace factors combines the mixed products (`trace_BGG`, `eval_j`, `eval_k`).

Write $S_{2r}=\operatorname{tr}(M^r)$, $K_r=\sum_{ij} M_{ij}^r$,
$Y=\sum_i L_{ii}^2$, $H=\sum_{ij} A_{ij}M_{ij}N_{ij}$ and
$X=\sum_{ij} A_{ij}M_{ij}^2N_{ij}$. Collecting the terms gives the following identities
(`seven_cycles`, `eight_cycles`). The factors on the left are $m2^m$.

$$896c_7=n^7-14n^6+70n^5-126n^4+84n^3-15n-7(n^2-5n+18)S_4-14H-7K_3+7S_6.$$

$$2048c_8=n^8-20n^7+150n^6-544n^5+894n^4-544n^3+63n
+(-8n^3+132n^2-520n+894)S_4+(208-16n)H+(104-8n)K_3-36S_6+8X+2K_4-4Y+S_8.$$

For $M=nI-J$, we have $M^2=nM$, $N=nA$, $H=-S_4$ and $X=S_4$.
Separating diagonal and off-diagonal entries gives the known formulas

$$896c_7=P_7(n)=(n+1)n(n-1)(n-3)(n-5)(n^2-6n+1),$$
$$2048c_8=(n+1)n(n-1)(n-3)^2(n-7)(n^2-7n+1).$$

See the [source and attribution notes](README.md#statements-and-credit).

## 4. Reverse a triangle

Take a directed triangle a, b, c in a doubly regular tournament. Reversal exchanges
one incoming and one outgoing edge at each of its vertices. Write $A'$ for the new
sign matrix and $E=-(A')^2-nI+J$. Only the cross entries between the triangle and
its complement can be nonzero. For an outside vertex k put
$(x,y,z)=(A_{ka},A_{kb},A_{kc})$. The three cross entries are
$2(z-y),2(x-z),2(y-x)$. Each sign and each product of two distinct signs sums
to zero over k, by removing the triangle from the column sums and inner products.

Thus $\sum E_{ij}^2=48(n-3)$ and $E_{ij}^3=16E_{ij}$. The triangle block of
$E^2$ has diagonal $8(n-3)$ and off-diagonal $-4(n-3)$, so
$E^3=12(n-3)E$ by the zero sum of each cross triple and symmetry.
With $d=n-3$ the changes in $(S_4,S_6,S_8)$ are
$(48d,144nd,288n^2d+576d^2)$ by taking traces. Entrywise expansion gives
$\Delta K_3=-144d$, $\Delta K_4=1056d$ and
$\Delta Y=96n(n-1)d+192d^2+768d$.
For the mixed sums use $N'=nA'+A'E$. Summing
$A'_{ij} E_{ij}^r(A'E)_{ij}$ over cross entries gives zero for $r=1$
and $192d$ for $r=2$ by the same sign identities (`sum_AE`, `sum_AEE`).
Consequently $H'=-S'_4$ and $X'=S'_4+48nd+192d$.
Subtraction in the eight-cycle identity now yields

$$64(c'_8-c_8)=-3(n-3)(n-7)(4n^2-37n+29).$$

This is strictly negative for $n≥11$. A triangle exists since the diagonal
of $B^3$ is $(n^2-1)/8>0$ there. For primes $p≡3$ modulo 4, orient from i to j
when $j-i$ is a nonzero square. The quadratic character is odd and has sum zero.
Two distinct rows have inner product −1 by changing variables to
$k=i+(j-i)t$ and applying the Jacobi sum identity (`paley_doublyRegular`).
Relabel by `Fin p`. Dirichlet’s theorem supplies such primes above any threshold.
The resulting violations disprove the eventual lower bound and hence Conjecture 1,
without resolving its upper bound.

## 5. The seven-cycle gap

For any regular tournament put $E=M-nI+J$, $Q=\sum E_{ij}^2$,
$C=\sum E_{ij}^3$, $F=\sum (AE)_{ij}^2$ and $Z=\sum A_{ij}E_{ij}(AE)_{ij}$.
Using the zero diagonal and row sums of E in the seven-cycle identity gives

$$P_7(n)-896c_7=7((n^2-8n+13)Q+2Z+C-\operatorname{tr}(E^3)).$$

The row products in M give $E_{ij}≥-(n-3)$ for $n≥3$, so $C≥-(n-3)Q$.
Completing squares gives $2Z≥-12Q-F/12$. Also $\operatorname{tr}(E^3)=F-nQ$
because $A^tA=M$ and $JE=0$.

To bound F, set $w=Av$. If w vanishes the desired norm inequality is immediate.
Otherwise v and w are nonzero and orthogonal. Project each row of A onto their span
and sum the squared lengths to get
$|w|^2/|v|^2+|Aw|^2/|w|^2≤n(n-1)$. Since $v^tAw=-|w|^2$, Cauchy–Schwarz
bounds the second term below by the first. Applying this to the columns of E
gives $2F≤n(n-1)Q$. The parenthesis in the gap is therefore at least
$((n-4)^2-12-13n(n-1)/24)Q≥9Q$ for $n≥17$.

Equality in the cycle bound forces $Q=0$, equivalently double regularity.
The doubly regular formula proves the converse and yields comparison with any
such tournament on the same vertices. The argument gives no lower bound against
the carousel and makes no claim for the four smaller odd orders in the suggestion.
