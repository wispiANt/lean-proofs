module

public import Alspach.L1HSmall26Part0
public import Alspach.L1HSmall26Part1
public import Alspach.L1HSmall26Part2
public import Alspach.L1HSmall26Part3
public import Alspach.L1HSmall26Part4
public import Alspach.L1HSmall26Part5
public import Alspach.L1HSmall26Part6
public import Alspach.L1HSmall26Part7
public import Alspach.L1HSmall26Part8
public import Alspach.L1HSmall26Part9
public import Alspach.L1HSmall26Part10
public import Alspach.L1HSmall26Part11
public import Alspach.L1HSmall26Part12
public import Alspach.L1HSmall26Part13
public import Alspach.L1HSmall26Part14
public import Alspach.L1HSmall26Part15
public import Alspach.L1HSmall26Part16
public import Alspach.L1HSmall26b
public import Alspach.O5Odd

@[expose] public section

/-!
# V Lemma 28 at `n = 26`: 225 computer certificates (found by computer search), module 3 of 3

One certificate per canonical list `(3^a, 4^b, 5^c, k, 26)` of V Lemma 28 at `n = 26` (even: the matching {2i, 2i+1} (stdMatch)),
checked by `decide +kernel` in 57 parts; `fin26` checks that every candidate shape is one of
them (`finiteOK2`, L1HSmallGen).
-/

namespace Alspach
namespace L1H

open Small


/-- All certificates, lengths in the order `3^a, 4^b, 5^c, k, 26`. -/
def raw26 : List (List (List ℕ)) := r26_1 ++ r26_2 ++ r26_3 ++ r26_4 ++ r26_5 ++ r26_6 ++ r26_7 ++ r26_8 ++ r26_9 ++ r26_10 ++ r26_11 ++ r26_12 ++ r26_13 ++ r26_14 ++ r26_15 ++ r26_16 ++ r26_17 ++ r26_18 ++ r26_19 ++ r26_20 ++ r26_21 ++ r26_22 ++ r26_23 ++ r26_24 ++ r26_25 ++ r26_26 ++ r26_27 ++ r26_28 ++ r26_29 ++ r26_30 ++ r26_31 ++ r26_32 ++ r26_33 ++ r26_34 ++ r26_35 ++ r26_36 ++ r26_37 ++ r26_38 ++ r26_39 ++ r26_40 ++ r26_41 ++ r26_42 ++ r26_43 ++ r26_44 ++ r26_45 ++ r26_46 ++ r26_47 ++ r26_48 ++ r26_49 ++ r26_50 ++ r26_51 ++ r26_52 ++ r26_53 ++ r26_54 ++ r26_55 ++ r26_56 ++ r26_57

theorem ok26 : allOK 26 (by norm_num) raw26 = true := by
  simp only [raw26, allOK_append, ok26_1, ok26_2, ok26_3, ok26_4, ok26_5, ok26_6, ok26_7, ok26_8, ok26_9, ok26_10, ok26_11, ok26_12, ok26_13, ok26_14, ok26_15, ok26_16, ok26_17, ok26_18, ok26_19, ok26_20, ok26_21, ok26_22, ok26_23, ok26_24, ok26_25, ok26_26, ok26_27, ok26_28, ok26_29, ok26_30, ok26_31, ok26_32, ok26_33, ok26_34, ok26_35, ok26_36, ok26_37, ok26_38, ok26_39, ok26_40, ok26_41, ok26_42, ok26_43, ok26_44, ok26_45, ok26_46, ok26_47, ok26_48, ok26_49, ok26_50, ok26_51, ok26_52, ok26_53, ok26_54, ok26_55, ok26_56, ok26_57, Bool.and_self]

/-- The lists the certificates decompose. -/
def cands26 : List (List ℕ) := raw26.map (fun r => r.map List.length)


end L1H
end Alspach
