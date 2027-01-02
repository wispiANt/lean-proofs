# Counting affine copies

## 1. The lower bound

Write H(r) = ⌊r²/3⌋ for r ≥ 0. Add an endpoint x to the interval
0,…,n−1, where x = n+b and b is 0 or 1. A new copy has x as its
greatest element. If the step is positive, its size ranges from 1
through ⌊x/3⌋. If negative, its magnitude ranges from b+1 through
⌊x/3⌋. These lists are disjoint and exhaust the new copies. Using
b = 0 inductively gives H(n) − n copies when 3 divides n, and
H(n) + 1 − n otherwise. For positive multiples of three, building
the last endpoint with b = 1 instead adds one to the interval count.

At seven take 0,3,6,8,9,12,18. The positive steps grouped by start
are 0 ↦ {3,6}, 3 ↦ {3,5}, 6 ↦ {2}, 9 ↦ {3}.
The negative steps are 9 ↦ {−3,−1}, 12 ↦ {−4,−3}, 18 ↦ {−6}.
There are eleven in all. See [Core](Green24/Core.lean).

## 2. A stronger induction statement

Set x = s+3d, y = s and z = s+d. Then x+2y = 3z and x and y
belong to the same row modulo three. Conversely a solution with x ≠ y
recovers s = y and d = z−y. Include the diagonal temporarily.

For a set B of m integers take outside sets W₁,W₂ in the indicated
nonzero classes modulo three, of sizes u,v with u+v positive.
Count any selection P of distinct pairs in B² whose weight x+2y
lies in 3B or one of these sets. Here 3B denotes dilation. The
[stronger bound](Green24/Outside.lean) is

    |P| + H((m−u)₊) + H((m−v)₊) ≤ m² + [m = 6 and u+v = 1].

Apply it to a row i by subtracting i and dividing its members by
three. The other two rows translated by −i give the outside sets.
Each of the m diagonal pairs can be included, so the row contributes
at most the resulting bound minus m. For row sizes a,b,c, the two
ordered losses associated to a,b sum to H(|a−b|). Since a square
modulo three is 0 or 1, three times this loss is at least (a−b)²−1.
Sum over the three unordered pairs and round down. The extra unit for
a row of size six can occur only at total size seven, and for only
one row. [Arithmetic](Green24/Arithmetic.lean) proves the rounded
inequality. If all elements occupy one row, divide out the common
factor of three after translation. The absolute nonzero step of a
chosen copy decreases, giving termination without a diameter bound.

## 3. Splitting the pair count

The induction proves the stronger statement for successively larger
m. It can therefore use the ordinary maximum at size m, since its row
proof needs only the stronger statement at smaller sizes. In particular
the internal count including the diagonal is bounded by
K(m) = H(m)+1+[m=7].

In B write r₀,r₁,r₂ for the three row sizes and Z for the sum of their
three pairwise products. Internal pairs number at most m²−2Z.
For a fixed outside class e the ordered pairs run from row j+e to
row j and number at most Z. An outside count X at width w is called
[critical](Green24/Critical.lean) only when w > 0,
X + H((m−w)₊) > Z and 3X + (m−w)₊² ≥ m². Otherwise its contribution
including the loss is at most H(m). The integer equality cases and
the size-seven exception are handled in the induction. If B has just
one parity p, replace t by (p−t)/2 and transform the usable targets
accordingly. The outside labels are preserved and a chosen nonzero
difference decreases. This is the [second descent](Green24/Descent.lean).

With both parities present let c ≥ d > 0 be their sizes, so m=c+d.
Here d is a size, no longer a step. Record their counts in each of
the three rows. The majority is split once more modulo four. The
same split must work for both outside classes and the internal pairs.
Lean records the digits of −(x+2y), which has the parity of x.
For x of the chosen parity, its second binary digit agrees with
that of −(x+2y) exactly when y also has that parity. For internal
targets −3z is congruent to z modulo four.

For source sets of sizes a,b and a target of size w, peel the least
remaining x and greatest remaining y. The weights on their row and
column are distinct, counting the intersection once. Repeating t times
bounds the count by tw+(a−t)(b−t). [Kernel](Green24/Kernel.lean)
takes t = min(a,b,⌊(a+b−w)₊/2⌋). This applies to each permitted slot.
The direct bound sums such estimates. Another bound applies the
inductive hypothesis to the majority with either, both or neither of
the outside targets retained. A slot already charged to this smaller
problem cannot be charged again. [Branch](Green24/Branch.lean) and
[Cross](Green24/Cross.lean) combine these bounds. The allowance for
one majority width u is H(c)−H((c−u)₊). Later tests use the smaller
of a direct cap and a cross-parity cap plus this allowance.

## 4. Large profiles

[Reduction](Green24/Reduction.lean) treats cd ≥ 720, and also
c ≥ 100d with cd ≥ 250, as large. The gap k between m and the
outside width controls the possible minority contribution.
For width at most m, d ≤ c and 2k ≤ 3d,
[RealGap](Green24/RealGap.lean) proves 27 times the sum of six G4
terms plus 40k² ≤ 36m² by interpolation and integer scaling.
Each G4 term is four times a continuous kernel value, so the
coefficient of the sum in unscaled units is 108.
Rounding the three-set estimates and treating short gaps separately
allows the width reductions. For c ≥ 100d the
[minority estimate](Green24/Minority.lean) suffices.

In the remaining large range a critical majority width u must have
3d ≤ 2c, 2u+d ≤ 2c and u+d ≤ c, allowing one extra unit in the
last inequality if d ≤ 3. The goal is a charge for one critical
index or a share for each of two. In the paired formula the two
opposite cyclic shift corrections cancel on addition.
[Prices](Green24/Prices.lean) permits a direct estimate or a common
integer weight n/32 with 0 ≤ n < 16 for all three slots. Completing
squares in [Weighted](Green24/Weighted.lean) bounds their contributions
with rounding included. When the margins are nonnegative the weighted
estimate works with n = 0.

For the remaining inequalities rotate a failing row into first
position. The variables are six row counts and u. Linear constraints
give cones in these seven coordinates. [Fan](Green24/Fan.lean) and
[Dimension](Green24/Dimension.lean) verify coverage by reducing the
dimension on tight faces. The [zones](Green24/Zones.lean) split off
the single index and divide the paired case by relative sizes of d,
u and the first majority row. Subdivision preserves coverage by
splitting cones along a ray in a two-generator face.

A leaf checks a polarized upper bound on pairs of generating rays.
Nonnegative combinations preserve the estimate. Symmetry allows
checking only a triangle. A mixed leaf takes a sum of tests with
nonnegative integer coefficients, the last strictly positive, and adds
squares of linear forms. If every strategy failed at the same point,
the sum would be positive there. [Mixture](Green24/Mixture.lean)
proves this implication for single leaves. On valid rows a paired
leaf may also bound a kernel by the product of any two arguments
before polarization. See [Product](Green24/Product.lean) and
[PairTree](Green24/PairTree.lean). A successful strategy rules out
criticality or gives a direct or weighted estimate. The root and
group files provide all data needed to check the result.
Finally the internal estimate and the one or two
charges imply the induction inequality in [Allocation](Green24/Allocation.lean).

## 5. The bounded recurrence

The base through m = 14 uses [finite profiles](Green24/Finite.lean)
and successive refinements through [Fifteen](Green24/Fifteen.lean).
These are counts of residue classes, so no search box for the original
integers occurs. Profiles are enumerated by splitting totals into
nonnegative parts. Bounds valid before the last split can settle
a profile early. Otherwise the remaining digit splits and widths
are checked. The theorem at size seven uses the step for m = 6.

Outside the large range it suffices initially to take m ≤ 250 and
d ≤ 26. [ShortWidth](Green24/ShortWidth.lean) shows that dropping the
minority target width still gives upper bounds for the direct and
adjusted counts **including** their losses. With d = 1 the occupied
minority row fixes an orientation. [UnitApply](Green24/UnitApply.lean)
combines the two width bounds using the checked grids. For d ≥ 2
the remaining conditions imply d ≤ 21 and m ≤ 242.

Suppose both bounds in [Within](Green24/Screen.lean) fail. With one
positive width the direct bound and the single charge must fail there.
With two, at least one paired charge fails since the shift corrections
cancel. Rotate to an occupied minority row by summing the contrary
strict inequalities weighted by the minority counts. Zero rows have
zero corresponding outer contribution. [Locate](Green24/Locate.lean)
combines the selected inequality with the coupled inner and outer slot
bound. [Box](Green24/Box.lean) then derives intervals for two majority
row counts. The third is fixed by their sum.

For each cell [FiniteRun](Green24/FiniteRun.lean) either checks an
integer price or loops over the remaining minority counts. A common
slope makes the sum of the linear terms depend only on their fixed
total. [Dual](Green24/Dual.lean) interpolates adjacent supporting
lines to justify this bound. A missing hint requests enumeration.
[Scan](Green24/Scan.lean) proves that the loops cover every possible
failure. The 20 half-open ranges in [Cover](Green24/Cover.lean)
contain 1,374 pairs of parity sizes. Each is checked in both modes.
Four profiles account for the five exceptions. The balanced profile
at size 15 occurs in both modes. The three profiles at size 17 occur
only in paired mode. [Exception](Green24/Exception.lean) uses row
squares at 15 and splits one width modulo four at 17.

[Close](Green24/Close.lean) thus rules out simultaneous failure.
[Maximum](Green24/Maximum.lean) supplies the checked coverage to the
induction and combines the upper bound with the constructions in §1.

## Key to labels in the Lean comments

- EXACT (2) is the bound in §2, stated in [Outside](Green24/Outside.lean)
  and applied to one row in [Core](Green24/Core.lean).
- EXACT (4) denotes the internal estimate Data.branch in [Cross](Green24/Cross.lean).
- EXACT (5) is the critical test in §3, defined in [Critical](Green24/Critical.lean).
- EXACT (9) refers to scaled_gain in [Allocation](Green24/Allocation.lean).
  Its rational allowance F is (c²−(c−u)²)/3 for 0 ≤ u ≤ c.
- INTEGER-CHECKS §3.2 refers to branch_gain in [Branch](Green24/Branch.lean).
- (3) denotes the bounded range, the complement of Large in Allocation.
- (6) gives the majority-width hypotheses of CoreEstimates in
  [Analytic](Green24/Analytic.lean). The charge in (8) is Charge in Allocation.

The script `checks/lean_fans.py` named in [Roots](Green24/Roots.lean)
generated certificate data. Verification uses the data included here
and requires no copy of the script.
