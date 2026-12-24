module

public import OddHulls.Progress
public import OddHulls.C.Final

/-! **The full theorem.** Everything is proved, nothing is assumed. -/

@[expose] public section

set_option autoImplicit false
namespace OddHulls

/-- Part C is complete: for `k ≥ 7` every arrangement that is not one-sided loses. -/
theorem part_C : Target.loses_seven :=
  C.loses_seven A.tree (walk_of_labels A.corners_exist A.labels) A.missing A.degrees A.bipartite A.contact_types A.disc
    A.nodes_seven B.path_value B.words_seven B.block B.uniform

/-- **Main theorem.** For every odd `k ≥ 5` and every `n ≥ 1` the largest hull area over all connected packings of `n`
congruent regular `k`-gons exists. It is the largest one over the finitely many ordered words of `n - 1` steps without
overlaps. -/
theorem maximum : Maximum := maximum_of_rest part_C

end OddHulls
