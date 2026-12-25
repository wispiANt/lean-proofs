# Why triangles cannot partition the edges

**Theorem.** For each odd natural number q there is a tripartite graph with 4q vertices per part and degree 3q into each other part at every vertex, with no triangle decomposition.

## Four labels

Divide each part into four groups of size q with labels 1, 2, 3, 4 (Lean uses 0 through 3). Join vertices in different parts except for the unordered label pairs 12, 33 and 44. Each vertex misses exactly one label in each other part. Its two partite degrees therefore agree and equal 3q.

## Two weights

Split the labels into {1,2} and {3,4}. Give an edge weight F equal to 2 within a half and −1 across halves. Give it a second weight G equal to 2 on 11, 1 on 13, −1 on 14 and zero elsewhere. This uses the congruence in [Delcourt and Postle, Lemma 13.20 (iii′)](https://arxiv.org/abs/2606.11178v1).

A triangle has either zero or two crossing edges. Its F sum is respectively 6 or 0. In the latter case its possible sorted label triples are 113, 114, 223, 224, 134 and 234. Their G sums are 4, 0, 0, 0, 0 and 0. Lean checks the implication for every ordered triple of labels.

## Count twice

Between two fixed parts there are four allowed ordered label pairs within halves and eight crossing. Each gives q² edges, so F totals zero. The pair 11 occurs once, while 13 and 14 each occur in both orders. Thus G totals 2q² per pair of parts.

Suppose a decomposition exists. For any fixed pair of parts, sum a weight over the adjacent vertex pairs. Each edge contributes once by uniqueness of its covering triangle. Nonedges contribute nothing because the triangles are cliques. Interchanging the sums gives one contribution per triangle. Adding the three part pairs gives the sum of the triangle weights.

All triangle F sums are nonnegative and together sum to zero. Each is therefore zero. Every triangle G sum must then be divisible by four. Their total is 6q², which is 2 modulo 4 for odd q, a contradiction. This works already for q = 1.

## No cutoff works

For any proposed cutoff n₀ take q = 2n₀ + 1. Then n = 4q ≥ n₀ and 3n = 4(3q), so this graph meets the exact degree hypothesis in Conjecture 1.3 for r = 3.
