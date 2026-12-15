module

public import Rainbow.Cut

@[expose] public section

/-!
# A constant Ore surplus for two-colour rainbow connection: proof development

The library proves that every finite simple graph in which each pair of distinct nonadjacent
vertices has degree sum at least the order plus 1024 has a two-colouring of its edges giving each
nonadjacent pair a two-edge path with edges of different colours. The final step is
`Rainbow.from_good` (in `Rainbow/Safety.lean`) applied to the protected cut `Rainbow.good_cut`
(in `Rainbow/Cut.lean`);
the three main theorems are stated and proved in `Solution.lean`.
-/
