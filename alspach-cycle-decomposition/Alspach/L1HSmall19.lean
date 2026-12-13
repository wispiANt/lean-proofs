module

public import Alspach.L1HSmall19Part0
public import Alspach.L1HSmall19Part1
public import Alspach.L1HSmall19Part2
public import Alspach.L1HSmall19Part3
public import Alspach.L1HSmallGen
public import Alspach.O5Odd

@[expose] public section

/-!
# V Lemma 28 at `n = 19`: 56 computer certificates (found by computer search)

One certificate per canonical list `(3^a, 4^b, 5^c, k, 19)` of V Lemma 28 at `n = 19` (odd: no matching),
checked by `decide +kernel` in 4 parts; `fin19` checks that every candidate shape is one of
them (`finiteOK2`, L1HSmallGen).
-/

namespace Alspach
namespace L1H

open Small


/-- All certificates, lengths in the order `3^a, 4^b, 5^c, k, 19`. -/
def raw19 : List (List (List ℕ)) := r19_1 ++ r19_2 ++ r19_3 ++ r19_4

theorem ok19 : allOK 19 (by norm_num) raw19 = true := by
  simp only [raw19, allOK_append, ok19_1, ok19_2, ok19_3, ok19_4, Bool.and_self]

/-- The lists the certificates decompose. -/
def cands19 : List (List ℕ) := raw19.map (fun r => r.map List.length)

theorem fin19 : finiteOK2 19 cands19 = true := by decide +kernel

/-- **V Lemma 28** at `n = 19` (`O5.Small28 19`). -/
theorem small28_19 : O5.Small28 19 :=
  small28_of2 (by norm_num) fin19 (fun _ hL => mdecomp_of_allOK ok19 hL)

end L1H
end Alspach
