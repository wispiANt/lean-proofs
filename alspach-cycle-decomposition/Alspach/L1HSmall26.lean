module

public import Alspach.L1HSmall26Coverage0
public import Alspach.L1HSmall26Coverage1
public import Alspach.L1HSmall26Coverage2
public import Alspach.L1HSmall26Coverage3
public import Alspach.L1HSmall26Coverage4
public import Alspach.L1HSmall26Coverage5
public import Alspach.L1HSmall26Coverage6
public import Alspach.L1HSmall26Coverage7

@[expose] public section

namespace Alspach
namespace L1H

open Alspach.Small

theorem fin26 : finiteOK2 26 cands26 = true := by
  unfold finiteOK2
  apply List.all_eq_true.2
  intro a ha
  have hb := List.mem_range.1 ha
  interval_cases a
  · exact fin26_row0
  · exact fin26_row1
  · exact fin26_row2
  · exact fin26_row3
  · exact fin26_row4
  · exact fin26_row5
  · exact fin26_row6
  · exact fin26_row7

/-- **V Lemma 28** at `n = 26` (`O5.Small28 26`). -/
theorem small28_26 : O5.Small28 26 :=
  small28_of2 (by norm_num) fin26 (fun _ hL => mdecomp_of_allOK ok26 hL)

end L1H
end Alspach
