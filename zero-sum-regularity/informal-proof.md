# Why two colors suffice

Fix k ≥ 3 and an equation ∑ cᵢ xᵢ = 0 with each cᵢ a nonzero integer. At each finite bound n we color [1,n] arbitrarily. A solution is a tuple in that interval, with repetition allowed. Regularity asks for some bound that works for every coloring. Restriction then gives the property at every larger bound.

## The two easy implications

As in Huicochea and Montejano (1), a monochromatic k-tuple sums to zero in colors modulo k. Conversely, in a coloring using only 0 and 1, a zero-sum k-tuple has either zero or k ones. Hence Fₖ ⊆ Zₖ ⊆ F₂. The task is to start from a finite binary bound and force a zero sum.

## Stabilizing a finite list of colors

Suppose the equation belongs to F₂ with bound m. A solution in the constant coloring forces coefficients of both signs. Mark two distinct positions with coefficients p and −r where p,r > 0. Use T = m+p+r, q = pr and L = 1 + T∑ |cᵢ|.

PaperLib's finite Brauer theorem gives N such that for any coloring with our finite palette, some positive a,d make qd and all qa+ud for 0 ≤ u ≤ L monochromatic in [1,N]. In `profile` the palette consists of vectors indexed by 0 through T. For a given coloring χ of [1,TN], color n by the vector of χ(tn). Extend χ arbitrarily off its domain. Only positive multipliers at most T will be used in the solution. Thus

    χ(t(qa+ud)) = χ(tqd) = f(t).

If the image on [1,T] has size at most two, embed it into a binary palette. Restrict to [1,m] and take a monochromatic solution. Multiplying every coordinate by qd preserves the equation and produces a monochromatic solution for χ.

## Completing the sum

Otherwise translate by f(p), writing g(t) = f(t) − f(p). We need k−2 terms summing to −g(r), because the marked terms contribute g(r) and g(p) = 0. Translation back adds k f(p) = 0.

For a set of available positions, consider all sums formed by independently choosing one g-value per position. Zero is available, so these sets of sums are nested as positions are added. One position gives at least three sums. If adding a position leaves the set unchanged, translating the old set by g(r) maps it into itself. This injection of a finite set is onto. In particular zero has a preimage, giving −g(r). If the desired element stays absent, every step grows strictly and k−2 positions give at least 3 + (k−3) = k sums, a contradiction. This proves `fill` even for composite k.

## Correcting the equation

Choose the resulting multipliers tᵢ on the remaining positions and set C = ∑ cᵢ tᵢ there. Use the following coordinates in the marked positions and elsewhere, respectively.

    r(qa + max(−C,0)d),    p(qa + max(C,0)d),    tᵢ qd.

Both shifts lie between 0 and L since |C| ≤ T∑ |cᵢ|. Thus all entries are positive and at most TN, with the selected colors. The marked terms contribute −prCd and the others contribute qCd. This proves `forward`, hence the family equality and the equivalence of finiteness.

## One separating equation at each arity

Put B = k−1 ≥ 2. Consider ∑ᵢ₌₁ᴮ xᵢ = B²y. For a binary coloring of the positive integers apply the vector argument with q = T = B² and L = B−1. Among the profile entries at 1,B,B² two agree. If adjacent entries u,Bu agree, take y = uqa and every xᵢ = Buqa. Otherwise the endpoints agree. Take x₁ = B²qa, all other xᵢ = qd and y = qa+(B−1)d. These have the same color and both sides equal B²qa+(B−1)qd. PaperLib's compactness equivalence gives a finite binary bound.

Now color n by ⌊log_B n⌋ modulo 3. Each xᵢ in a solution is at most B²y. If xᵢ ≥ By, its block index exceeds that of y by one or two, impossible in the same color. Thus every xᵢ < By, contradicting the sum. This proves `separation`. Unused colors are allowed, so every palette of size at least three excludes this equation from its regular family. This gives strictness for Problem 2 and for the reverse inclusion in Problem 3 at k ≥ 4. At k = 3 the predecessor palette is binary, giving equality.

The use of dilations was motivated by work on ordinary regularity by [Golowich](https://arxiv.org/abs/1404.3384v1) and [Alexeev and Tsimerman](https://arxiv.org/abs/0812.1314v2).
