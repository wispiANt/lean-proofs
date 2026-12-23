# Unbounded extra cuts in fair flipping sequences

## 1. Rows and runs

Use A and B for the two sides. In the notation of Alon, Grabarz, Grytczuk and Więcławska, [§§4.1 and 4.3](https://arxiv.org/pdf/2612.09956v1#page=9), enumerate the initial parts by a and b. After t swaps, A consists of the first t entries of b and the remaining entries of a. Thus each position switches once and the final row complements the initial one. Conversely, list the two participants in each swap in order of departure from A and B respectively. Unique participation gives a bijection onto positions and recovers exactly these rows (`rows_iff`, `flipRow_last`).

Split the positions of each colour into two equal lists and pair corresponding entries. Enumerating the pairs gives a fair sequence, since each pair always contributes one bead to each side. This works for infinite ambient palettes too, as only finitely many pairs occur. Length bounds the number of cuts, so the set of achievable uniform bounds is nonempty and contains its natural infimum (`exists_flipping`, `cut_spec`). The empty word takes zero swaps and zero cuts.

For a nonempty word of length 2T, extend the sequence over integer time by complementing after every T steps. Each bead is a signal, constant on alternating intervals of length T. In any window of T consecutive rows, equal values at two times force the same value between them. We call fair rows with such signals and at most two changed beads per step a run. Restriction to a block with its own colours preserves these conditions, even when some steps leave the block alone.

## 2. Counting changes with boundaries

Write δ(u,v) for the indicator of different letters. Count changes in the concatenation of u, a row and v. This cost has parity δ(u,v), and simultaneous complementation preserves it. To add costs across blocks, use the last bead of each preceding block as the shared boundary. The repeated letter adds zero.

For each nonempty word in the construction with an even number k of distinct colours, the induction uses two properties (`MinRow`, `Costly`).

* Every fair row has cost at least k + δ(u,v). For equal boundaries u, equality forces a specified row z(u).
* Given any run and two boundary signals with the same positive half period, some time has equal boundaries and cost at least k + α, or different boundaries and cost at least k + 1 + β.

Call (α,β) the level. Using the actual first and last beads as boundaries adds zero. Shifting the witness by multiples of T preserves its cost and places it back among the original rows. Thus every uniform bound is at least k + min(α,1 + β) (`lower_bound`).

## 3. The ten-bead word

Start with distinct colours a and b in a⁶b²a² from Proposition 4.9. The two b positions must split and four of the eight a positions must go to A. Testing all ten Boolean letters shows at least two internal cuts. Equality forces the row with consecutive runs of lengths 2, 5, 3 starting with its first letter. Parity gives the required boundary bound.

The proof of `base_four` uses the seven rows and flips from Proposition 4.9. In Step 3 the paper compares the required walk length with the five available swaps. Here the half period T can be any positive integer and steps may leave the block unchanged, so we track bead 4 instead. Suppose all rows have at most three internal cuts. In the T rows with bead 7 on A, the complete list, numbered 0 through 6, is

```
AAAABBABBB   AAABBAABBB   AABBAAABBB   ABBAAAABBB
BBAAAAABBB   BBBAAAABBA   BBBBAAABAA
```

The predecessor of the first row is the complement of the last. Testing distances at most two forces the first and last indices to be 6 and 0 in some order. From 6, the first move away has index in 3–6 and bead 4 on A. That bead must then stay on A because the destination 0 also has it on A. Within these constraints the distance test keeps the walk in 3–6. From 0 the first move away instead reaches 1 or 2 with bead 4 on B, which must persist until 6. The test keeps the walk in 1–2. Both destinations are impossible. Thus some row has at least four internal cuts. Lean proves this for cost with arbitrary boundaries, which includes the internal version by taking the actual endpoints. Different boundaries force odd cost, hence at least five. This gives level (2,2).

One of gaps 1, 5 and 6 must be cut only in rows with at least four internal cuts (`base_blocked`). Otherwise shift three cheaper witnesses to the T rows with bead 1 on A. At beads 2, 4 and 6 their respective patterns must be BAA, ABA and AAB (`gap_rows`). Whichever witness lies in the middle requires a bead to leave A and return within the window.

## 4. Three blocks in each gap

Insert three copies of a level (α,β) word in each of those three gaps, all nine copies on separate fresh colours. Assume α ≥ 2. The new colour count is 9k + 2. Each block contributes at least k beyond the necessary change across its boundaries. In a gap the sum of boundary changes dominates the original gap change. Equality at the overall minimum with equal outside boundaries forces the two-cut base pattern, which leaves all three gaps uncut. Hence each gap has constant boundary letters throughout its three blocks, and equality forces each specified minimum row. This proves the first property (`nest_minRow`).

For the second property retain the base row and focus on its blocked gap. Write C for base cost including the outside boundaries U,V and p,q for the letters across this gap. C is at least 2 + δ(U,V), with matching parity, and at least 4 if p differs from q. Let D count changes along p, the last letters of the first and second inserted blocks, and q. Then D − δ(p,q) is nonnegative and even. Each block has even nonnegative excess over k plus its own boundary change. After the other two gaps contribute at least 6k, the total excess over 9k + 2 + δ(U,V) is at least

    C − 2 − δ(U,V) + D − δ(p,q) + sum of the three excesses.

Pick a witness time for each of the three blocks. Its excess is at least α on equal local boundaries and β otherwise. If U and V differ, this gives at least min(α,β + 2). Indeed, if the selected block changes boundary letters then either p differs from q, forcing C ≥ 5 by parity, or D ≥ 2.

For equal U,V the goal is min(α,β) + 2. Unless this is reached, C must be 2, so p equals q. Then D must vanish, and both other blocks have zero excess. Suppose every witness falls into this exceptional case. Shift them all to the same T rows with U on A. The minimum base pattern now fixes p, so all local boundaries agree across the three times. The block witnessing in the middle has its specified minimum row at the other two times. Each bead therefore keeps that value in between, contradicting excess at least α. This also excludes coincident witnesses. This proves `gap_step` and gives the new level in `nest_good`.

## 5. Iteration

The colour offsets assign consecutive disjoint intervals. Multiplicities stay even. Starting at k₀ = 2, the recurrence k′ = 9k + 2 multiplies 4k + 1 by 9, giving k = (9^(d+1) − 1)/4 exactly. The level recurrence in section 4 gives α = 2 + 2⌈d/2⌉ and β = 2 + 2⌊d/2⌋ by the two parities of d. Thus min(α,1 + β) = d + 2. Taking d = C defeats any proposed natural allowance C. A real allowance would imply a natural one by rounding upwards. This recovers the known negative answer to the second part of Question 4.11.

The earlier trureturing proof against k + 2 also uses a four-cut visit and the obstruction to returning to a minimum row around such a visit. See [provenance](README.md) for the exact declaration and revision.
