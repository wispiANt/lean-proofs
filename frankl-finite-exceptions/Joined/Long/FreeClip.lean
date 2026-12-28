module

public import Joined.ClippedCutoff

@[expose] public section

/-! A clipped cutoff restricted to a smaller window is the clamp of the cutoff, for nested tests. -/

open Finset WindowRanks

namespace WindowLong

theorem int_eq_of_thresholds {lo hi T V : ℤ} (hT : lo ≤ T ∧ T ≤ hi) (hV : lo ≤ V ∧ V ≤ hi)
    (h : ∀ j, lo < j → j ≤ hi → (j ≤ T ↔ j ≤ V)) : T = V := by
  rcases lt_trichotomy T V with h1 | h1 | h1
  · exact absurd ((h V (by omega) hV.2).mpr le_rfl) (by omega)
  · exact h1
  · exact absurd ((h T (by omega) hT.2).mp le_rfl) (by omega)

/-- **Restriction of a clipped cutoff.** -/
theorem clipped_restrict (pass : ℤ → Prop) {lo hi lo' hi' : ℤ} (h1 : lo ≤ lo') (h2 : lo' ≤ hi')
    (h3 : hi' ≤ hi) (hn : ∀ j k : ℤ, lo < j → j ≤ k → k ≤ hi → pass k → pass j) :
    clippedCutoff lo' hi' pass = max lo' (min (clippedCutoff lo hi pass) hi') := by
  have hb := clippedCutoff_bounds lo' hi' h2 pass
  refine int_eq_of_thresholds hb ⟨le_max_left _ _, max_le h2 (min_le_right _ _)⟩ fun j hj hj' => ?_
  rw [clippedCutoff_survival lo' hi' j pass hj hj' fun k hk hjk hp =>
    hn j k (by omega) hjk (by have := (mem_Ioc.mp hk).2; omega) hp]
  rw [← clippedCutoff_survival lo hi j pass (by omega) (by omega) fun k hk hjk hp =>
    hn j k (by omega) hjk (mem_Ioc.mp hk).2 hp]
  constructor
  · intro h; exact le_max_of_le_right (le_min h hj')
  · intro h
    rcases le_max_iff.mp h with h | h
    · omega
    · exact h.trans (min_le_left _ _)

end WindowLong
