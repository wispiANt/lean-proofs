module

public import Kurz.Statement
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Tendsto

public section
namespace Kurz
open Filter Finset
open scoped Classical

/-- Select the largest admissible multiplier up to r, retaining 1 even
below the first threshold. Bounded initial ranges then work eventually. -/
theorem growing (one : ∀ r : ℕ, Universal r 1)
    (eventual : ∀ d : ℕ, 0 < d → ∀ᶠ r in atTop, Universal r d) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ r : ℕ, 0 < r → 0 < f r ∧ Universal r (f r) := by
  let s (r : ℕ) := insert 1 ((range (r + 1)).filter fun d => 0 < d ∧ Universal r d)
  have hn (r : ℕ) : (s r).Nonempty := ⟨1, mem_insert_self ..⟩
  refine ⟨fun r => (s r).max' (hn r), tendsto_atTop.2 ?_, ?_⟩
  · intro n
    filter_upwards [eventually_ge_atTop (n+1), eventual (n+1) (by omega)] with r hr hu
    exact le_trans (Nat.le_succ n) (le_max' _ _ (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hu⟩)))
  · intro r _
    dsimp only
    have hm := max'_mem (s r) (hn r)
    rcases mem_insert.mp hm with h|h
    · rw [h]
      exact ⟨by decide, one r⟩
    · exact (mem_filter.mp h).2
end Kurz
