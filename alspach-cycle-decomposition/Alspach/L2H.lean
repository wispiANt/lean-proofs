module

public import Alspach.L2HMain
public import Alspach.BMH2

@[expose] public section

namespace Alspach.L2H

/-- Bryant–Horsley–Pettersson, Lemma 4, in the range needed by the main induction. -/
theorem mainLemmaAtLeastTwoHams {n : ℕ} (hn : 15 ≤ n) {M : List ℕ}
    (hm : IsAncestor n M) (hh : 2 ≤ nu n M) : MDecomp (Fin n) M :=
  manyHams_of_bm (fun h2 he => BMH2.bm_thm_h2 h2 he) hn hm hh

end Alspach.L2H
