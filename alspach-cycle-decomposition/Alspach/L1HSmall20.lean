module

public import Alspach.L1HSmall20Part0
public import Alspach.L1HSmall20Part1
public import Alspach.L1HSmall20Part2
public import Alspach.L1HSmall20Part3
public import Alspach.L1HSmall20Part4
public import Alspach.L1HSmall20Part5
public import Alspach.L1HSmallGen
public import Alspach.O5Odd

@[expose] public section

/-!
# V Lemma 28 at `n = 20`: 70 computer certificates (found by computer search)

One certificate per canonical list `(3^a, 4^b, 5^c, k, 20)` of V Lemma 28 at `n = 20` (even: the matching {2i, 2i+1} (stdMatch)),
checked by `decide +kernel` in 6 parts; `fin20` checks that every candidate shape is one of
them (`finiteOK2`, L1HSmallGen).
-/

namespace Alspach
namespace L1H

open Small


/-- All certificates, lengths in the order `3^a, 4^b, 5^c, k, 20`. -/
def raw20 : List (List (List ℕ)) := r20_1 ++ r20_2 ++ r20_3 ++ r20_4 ++ r20_5 ++ r20_6

theorem ok20 : allOK 20 (by norm_num) raw20 = true := by
  simp only [raw20, allOK_append, ok20_1, ok20_2, ok20_3, ok20_4, ok20_5, ok20_6, Bool.and_self]

/-- The lists the certificates decompose. -/
def cands20 : List (List ℕ) := raw20.map (fun r => r.map List.length)

theorem fin20 : finiteOK2 20 cands20 = true := by decide +kernel

/-- **V Lemma 28** at `n = 20` (`O5.Small28 20`). -/
theorem small28_20 : O5.Small28 20 :=
  small28_of2 (by norm_num) fin20 (fun _ hL => mdecomp_of_allOK ok20 hL)

end L1H
end Alspach
