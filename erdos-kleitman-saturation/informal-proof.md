# Why equality forces a majority rule or a fixed block

Let r be sufficiently large. Partition N points into r blocks of sizes at least r. Membership in F depends only on the vector of block counts. F excludes the empty set and has no r + 1 disjoint members. Adding any omitted nonempty set creates r + 1 disjoint members. We prove that if at least 2ᴺ⁻ʳ sets are missing, F is one of the two equality families.

## 1. Capacity

Every omitted nonempty set S has r disjoint witnesses in F avoiding S. Indeed a new matching must use S and cannot use it twice. Conversely the witnesses certify maximality. This proves upward closure, since a member contained in S could join those witnesses. Within a block we can relabel freely. Thus the sum of the witnesses' demands in each block is bounded by the space left by S, and demands satisfying these bounds can be realized disjointly. See [insertion_iff and witness_iff_demand](EK/Saturation.lean).

## 2. Count both halves of every block

Replace each count x in a block of size n by min(x,n−x). Call a folded vector winning if it describes a member. If no vector wins, every member has a strict majority somewhere. The r witnesses of an omission must then take strict majorities in distinct blocks. A set with a strict majority or an exact tie in any block cannot be omitted, since it leaves no space for one of these witnesses. Taking half of one even block and nothing else would now give a member with no strict majority. Thus all sizes are odd, and we obtain precisely the majority family.

Otherwise let W count subsets whose folded vectors win. Attach one independent bit per block to decide ties between the upper and lower halves. Reflection within blocks gives the same folded distribution for every pattern of halves. If O counts omitted samples outside the all-lower pattern and m counts omitted subsets, then

    2ʳ m + W = 2ᴺ + O.

The all-lower cell has 2ᴺ samples and W winners. Hence O ≥ W > 0 by hypothesis. These are exact counts in [folded_law and folded_balance](EK/Saturation.lean).

## 3. Find a block almost avoided by the omissions

The key estimate [slice_limit](Solution.lean) gives, for any fixed positive L and sufficiently large r, a block J of size r such that at most a fraction 1/L of subsets avoiding J belong to F. Here are the steps establishing that estimate.

* The witnesses have to share the residual capacities of all blocks. Charging each witness to a large demand leaves few ways for an outside omission to avoid a nearly empty coordinate. [Dispatch](EK/Dispatch.lean) splits irregular omissions into five cases according to the number of upper coordinates, the number below one third, the presence of a tiny count and the number of failed upper quantile tests.
* In each case compare the count to W by varying coordinates in turn. A least passing demand bounds the section. All but one upper coordinate can be capped at half its residual, hence at most a quarter of the block. [Exceptional](EK/Exceptional.lean) and [Rates](EK/Rates.lean) give the section bounds. [Gains](EK/Gains.lean), [Cover](EK/Cover.lean), [Pattern](EK/Pattern.lean) and [Summation](EK/Summation.lean) absorb the choices of exceptional positions. The result bounds irregular outside samples by W divided by an arbitrarily large fixed factor. Thus a regular omission exists.
* A regular omission has a distinguished count at most one, other counts at least a third, and many good coordinates. Disjoint witness tests on separate coordinates force high folded winning density in [SliceLimit](EK/SliceLimit.lean). [SliceOrdinary](EK/SliceOrdinary.lean) controls ordinary quantiles. [SliceClosure](EK/SliceClosure.lean) bounds competing slices, so that the zero slice of a single block contains nearly the required mass of omissions. A block larger than r would leave room for at most half that mass. The lower size assumption forces size exactly r.

## 4. Turn small defect into zero defect

In the cube outside J let D count members of F. Let B count bases Y for which adjoining some one point of J still gives an omission. Let U count sets X for which X ∪ J cannot hold r disjoint members each meeting J once.

First U ≤ 2D. If X and its complement outside J are both omitted, use the witnesses avoiding that complement. A witness missing J would lie in X, contradicting upward closure. Thus all r witnesses use precisely one point each. The empty omission is covered by the extension to all missing sets in [Valid.all_missing](EK/Saturation.lean).

Also D ≤ 2ʳ B. There are at least as many omissions as sets avoiding J, so omissions meeting J must compensate for D. Removing J from any such omission gives a bad base by upward closure, with at most 2ʳ possible preimages.

The estimate [packing_limit](EK/PackingLimit.lean) gives 4 · 2ʳ B ≤ U once the failure fraction is sufficiently small. To see its mechanism, fix a bad base with counts yᵢ. Every packed member would need a count exceeding yᵢ in at least one remaining block, by symmetry and upward closure. Assign each member to such a block. For a successful X with counts xᵢ, summing the capacities ⌊xᵢ/(yᵢ+1)⌋ must give at least r. Thus a violation for any bad base forces failure ([Valid.forced_subset](EK/Packing.lean)).

[expansion_limit](EK/PackingLimit.lean) counts these forced failures with the binomial weights of the subsets. Many small coordinates or two tiny ones allow injections between layers. With few small coordinates and no tiny one, disjoint projections bound the size of the bad family. A single tiny coordinate requires a separate split into layers and two projections, using [Tiny](EK/Tiny.lean) and [Concentration](EK/Concentration.lean). The latter averages paired cross terms after separating one block. These bounds cover all bases and include zero failures.

Choose L in step 3 at least twice the fixed rarity factor required for packing. Then U ≤ 2D ensures applicability and

    4D ≤ 4 · 2ʳ B ≤ U ≤ 2D.

So D = 0 and B = 0. Exactly the sets meeting J belong.

## 5. Attainment and cutoff

Odd strict majority in a block accepts one of every complementary pair. Independence gives omission fraction 2⁻ʳ. A rejected set leaves a majority available in each block, providing disjoint witnesses. No two disjoint members can use the same majority block. For the fixed block construction, its r singletons supply witnesses, and omitting all its points costs a factor 2⁻ʳ. Again r + 1 disjoint members are impossible.

For minimum block size n ≥ r + 1 only majority remains. At n = r use an r by r grid and test whether a set meets the first row. This accepts a singleton, ruling out a strict majority for r ≥ 2. See [sharp and threshold](EK/Saturation.lean). Combining the uniform cutoffs gives [EK.symmetric_threshold](Solution.lean).
