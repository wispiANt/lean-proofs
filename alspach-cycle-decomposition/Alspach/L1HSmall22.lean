module

public import Alspach.L1HSmall22Part0
public import Alspach.L1HSmall22Part1
public import Alspach.L1HSmall22Part2
public import Alspach.L1HSmall22Part3
public import Alspach.L1HSmall22Part4
public import Alspach.L1HSmall22Part5
public import Alspach.L1HSmall22Part6
public import Alspach.L1HSmall22Part7
public import Alspach.L1HSmall22Part8
public import Alspach.L1HSmall22Part9
public import Alspach.L1HSmall22Part10
public import Alspach.L1HSmall22Part11
public import Alspach.L1HSmall22Part12
public import Alspach.L1HSmall22Part13
public import Alspach.L1HSmall22Part14
public import Alspach.L1HSmallGen
public import Alspach.O5Odd

@[expose] public section

/-!
# V Lemma 28 at `n = 22`: 117 computer certificates (found by computer search)

One certificate per canonical list `(3^a, 4^b, 5^c, k, 22)` of V Lemma 28 at `n = 22` (even: the matching {2i, 2i+1} (stdMatch)),
checked by `decide +kernel` in 15 parts; `fin22` checks that every candidate shape is one of
them (`finiteOK2`, L1HSmallGen).
-/

namespace Alspach
namespace L1H

open Small


/-- All certificates, lengths in the order `3^a, 4^b, 5^c, k, 22`. -/
def raw22 : List (List (List ℕ)) := r22_1 ++ r22_2 ++ r22_3 ++ r22_4 ++ r22_5 ++ r22_6 ++ r22_7 ++ r22_8 ++ r22_9 ++ r22_10 ++ r22_11 ++ r22_12 ++ r22_13 ++ r22_14 ++ r22_15

theorem ok22 : allOK 22 (by norm_num) raw22 = true := by
  simp only [raw22, allOK_append, ok22_1, ok22_2, ok22_3, ok22_4, ok22_5, ok22_6, ok22_7, ok22_8, ok22_9, ok22_10, ok22_11, ok22_12, ok22_13, ok22_14, ok22_15, Bool.and_self]

/-- The lists the certificates decompose. -/
def cands22 : List (List ℕ) := raw22.map (fun r => r.map List.length)

theorem fin22 : finiteOK2 22 cands22 = true := by decide +kernel

/-- **V Lemma 28** at `n = 22` (`O5.Small28 22`). -/
theorem small28_22 : O5.Small28 22 :=
  small28_of2 (by norm_num) fin22 (fun _ hL => mdecomp_of_allOK ok22 hL)

end L1H
end Alspach
