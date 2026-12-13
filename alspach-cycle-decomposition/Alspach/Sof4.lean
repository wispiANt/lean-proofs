module

public import Alspach.SofData4
public import Alspach.SofG

@[expose] public section

/-!
# SOF, strip `S = {1,2,3,4}`: V Lemma 52 (arXiv:1204.3709, §6.1.2)

`lemma52`: `J_n → M` for every list `M` of 3s, 4s and 5s with sum `4n`, by induction with the
Table 6 entries `J1 → 4`, `J2 → 3, 5`, `J3 → 3⁴`, `J5 → 5⁴` and `SofG.stepBase`.
-/

namespace Alspach.JFW.Sof4

open Alspach.JFW Alspach.JFW.SofG
open Alspach.JFW.Sof3 (Small sum_eq_counts length_eq_counts rep HasDecomp hasDecomp_of)

theorem base_j1 : HasDecomp .s4 1 (rep 0 1 0) := hasDecomp_of j1_4_dec j1_4_len (by decide)
theorem base_j2 : HasDecomp .s4 2 (rep 1 0 1) := hasDecomp_of j2_35_dec j2_35_len (by decide)
theorem base_j3 : HasDecomp .s4 3 (rep 4 0 0) := hasDecomp_of j3_3333_dec j3_3333_len (by decide)
theorem base_j5 : HasDecomp .s4 5 (rep 0 0 4) := hasDecomp_of j5_5555_dec j5_5555_len (by decide)

/-- **V Lemma 52.** If `M` is a list of 3s, 4s and 5s with sum `4n`, then `J_n → M`. -/
theorem lemma52 (n : ℕ) : ∀ M : List ℕ, Small M → M.sum = 4 * n → HasDecomp .s4 n M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hM hs
  have hc := sum_eq_counts hM
  have hl := length_eq_counts hM
  rcases Nat.eq_zero_or_pos M.length with h0 | hpos
  · have hM0 : M = [] := List.eq_nil_of_length_eq_zero h0
    subst hM0
    have hn : n = 0 := by simp at hs; omega
    subst hn
    exact ⟨[], isDecomp_strip (by decide +kernel), List.Perm.refl _⟩
  · have key : 1 ≤ M.count 4 ∨ (1 ≤ M.count 3 ∧ 1 ≤ M.count 5) ∨ 4 ≤ M.count 3 ∨
        4 ≤ M.count 5 := by omega
    rcases key with h | ⟨h3, h5⟩ | h | h
    · exact stepBase ih base_j1 le_rfl (by omega) hM (by omega) (Nat.zero_le _) h (Nat.zero_le _)
    · exact stepBase ih base_j2 (by norm_num) (by omega) hM (by omega) h3 (Nat.zero_le _) h5
    · exact stepBase ih base_j3 (by norm_num) (by omega) hM (by omega) h (Nat.zero_le _) (Nat.zero_le _)
    · exact stepBase ih base_j5 (by norm_num) (by omega) hM (by omega) (Nat.zero_le _) (Nat.zero_le _) h

end Alspach.JFW.Sof4
