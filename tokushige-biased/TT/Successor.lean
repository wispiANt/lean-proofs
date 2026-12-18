module

public import TT.Singleton

@[expose] public section

/-! Assembly of the section step, adapted from the companion two-point proof, the two-point module Induction. -/
namespace TT
open Finset Cells
noncomputable section
variable {n : ℕ}
theorem successor (hn : 6 ≤ n) (ih : Sharp n) : Sharp (n+1) := by
  apply from_ready (by omega)
  intro G hc hne hd hr hv
  have hp : ∀ i, (present (G i)).Nonempty := by
    intro i
    by_contra h
    exact (singleton_sum hn hc hne hd hr h).not_ge hv
  have hs (j : Fin 3) : UnionBound (n-3)
      (fun i => if i = j then present (G i) else absent (G i)) := by
    rw [show n+1-3 = n-3+1 by omega] at hc
    exact hc.sections j
  have ha (i) := (hp i).mono (hd i).nested
  have hb (j) : total (e n) (fun i => if i = j then mass Q (present (G i))
      else mass Q (absent (G i))) ≤ 3 := by
    have h := ih.upper (hs j) (fun i => by split;exact hp i;exact ha i)
    simpa only [value,apply_ite (mass Q)] using h
  have he := step_nonempty hn hr hd hp hb hv
  have hu := hs 0
  simp only [he,ite_self] at hu
  have hm (i) : mass Q (G i) = mass Q (absent (G i)) := by
    rw [mass_split,he]; ring
  simp only [value,hm] at hv
  have hb' := ih.upper hu ha
  have hh := mean_transfer (epos (n+1))
    (e_decr n)
    (fun i => mass_nonneg Q_pos.le Q_lt_one.le (absent (G i))) hb'
  exact lift_common he (ih _ hu ha (hh.2 hv).ge)

end
end TT
