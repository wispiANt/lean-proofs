module

public import Alspach.SM9
public import Alspach.B14Main
public import Alspach.BMRestD
public import Alspach.EvThm41
public import Alspach.L0H
public import Alspach.L1HFull
public import Alspach.L2H

@[expose] public section

namespace Alspach

private theorem bmPos : L1H.BMPos :=
  fun h he => BMRest.bm_thm_pos h he

private theorem thm1_le_eight {n : ℕ} (hn : n ≤ 8) : Thm1 n := by
  intro M hM
  obtain ⟨cs, hc, hp⟩ := smallAdmissible8 hn hM
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact B14Main.mdecomp_of_even he ⟨cs, by simpa [SM8.target, he] using hc, hp⟩
  · exact B14Main.mdecomp_of_odd ho
      ⟨cs, (isCycleDecomp_complete_iff cs).2 (by simpa [SM8.target, ho] using hc), hp⟩

/-- Every admissible list has a decomposition, jointly for odd and even orders. -/
theorem thm1 (n : ℕ) : Thm1 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn8 : n ≤ 8
    · exact thm1_le_eight hn8
    by_cases hn9 : n = 9
    · subst n
      exact SM9.thm1
    apply T41.thm1_of_ancestors_all (by omega)
    intro M hA
    by_cases hn14 : n ≤ 14
    · exact B14Main.b14 hn14 hA
    have hn15 : 15 ≤ n := by omega
    by_cases h0 : nu n M = 0
    · exact L0H.mainLemmaZeroHams ih hn15 hA h0
    by_cases h1 : nu n M = 1
    · exact L1H.mainLemmaOneHamFull ih bmPos hn15 hA h1
    exact L2H.mainLemmaAtLeastTwoHams hn15 hA (by omega)

end Alspach
