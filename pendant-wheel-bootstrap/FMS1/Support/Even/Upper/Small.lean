module

public import FMS1.Cycbp.Basic
import all FMS1.Cycbp.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/Small.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evu.small`: trivial running-time bound

Every round before stabilisation adds at least one edge, so `τ_k(H) ≤ C(|V|, 2)`.
-/

namespace Cycbp

universe u

theorem runTime_le_choose {V : Type u} [Fintype V] (k : ℕ) (H : SimpleGraph V) :
    runTime k H ≤ (Fintype.card V).choose 2 := by
  classical
  have key : ∀ i, i ≤ runTime k H → i ≤ (proc k H i).edgeFinset.card := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hne : proc k H i ≠ proc k H (i + 1) := by
        intro h
        have := runTime_le h
        omega
      have hlt : proc k H i < proc k H (i + 1) :=
        lt_of_le_of_ne (proc_mono k H (Nat.le_succ i)) hne
      have hss := SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hlt
      have := Finset.card_lt_card hss
      have := ih (by omega)
      omega
  exact le_trans (key _ le_rfl) (SimpleGraph.card_edgeFinset_le_card_choose_two)

end Cycbp
