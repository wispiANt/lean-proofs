module

public import Alspach.L1HSmall24Part0
public import Alspach.L1HSmall24Part1
public import Alspach.L1HSmall24Part2
public import Alspach.L1HSmall24Part3
public import Alspach.L1HSmall24Part4
public import Alspach.L1HSmall24Part5
public import Alspach.L1HSmall24Part6
public import Alspach.L1HSmall24Part7
public import Alspach.L1HSmall24Part8
public import Alspach.L1HSmall24Part9
public import Alspach.L1HSmall24Part10
public import Alspach.L1HSmall24Part11
public import Alspach.L1HSmall24Part12
public import Alspach.L1HSmall24Part13
public import Alspach.L1HSmall24Part14
public import Alspach.L1HSmall24Part15
public import Alspach.L1HSmall24Part16
public import Alspach.L1HSmall24Part17
public import Alspach.L1HSmall24Part18
public import Alspach.L1HSmall24Part19
public import Alspach.L1HSmallGen
public import Alspach.O5Odd

@[expose] public section

/-!
# V Lemma 28 at `n = 24`: 120 computer certificates (found by computer search)

One certificate per canonical list `(3^a, 4^b, 5^c, k, 24)` of V Lemma 28 at `n = 24` (even: the matching {2i, 2i+1} (stdMatch)),
checked by `decide +kernel` in 20 parts; `fin24` checks that every candidate shape is one of
them (`finiteOK2`, L1HSmallGen).
-/

namespace Alspach
namespace L1H

open Small


/-- All certificates, lengths in the order `3^a, 4^b, 5^c, k, 24`. -/
def raw24 : List (List (List ℕ)) := r24_1 ++ r24_2 ++ r24_3 ++ r24_4 ++ r24_5 ++ r24_6 ++ r24_7 ++ r24_8 ++ r24_9 ++ r24_10 ++ r24_11 ++ r24_12 ++ r24_13 ++ r24_14 ++ r24_15 ++ r24_16 ++ r24_17 ++ r24_18 ++ r24_19 ++ r24_20

theorem ok24 : allOK 24 (by norm_num) raw24 = true := by
  simp only [raw24, allOK_append, ok24_1, ok24_2, ok24_3, ok24_4, ok24_5, ok24_6, ok24_7, ok24_8, ok24_9, ok24_10, ok24_11, ok24_12, ok24_13, ok24_14, ok24_15, ok24_16, ok24_17, ok24_18, ok24_19, ok24_20, Bool.and_self]

/-- The lists the certificates decompose. -/
def cands24 : List (List ℕ) := raw24.map (fun r => r.map List.length)

theorem fin24 : finiteOK2 24 cands24 = true := by decide +kernel

/-- **V Lemma 28** at `n = 24` (`O5.Small28 24`). -/
theorem small28_24 : O5.Small28 24 :=
  small28_of2 (by norm_num) fin24 (fun _ hL => mdecomp_of_allOK ok24 hL)

end L1H
end Alspach
