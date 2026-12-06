module

public import Tuza32.Adapter2
public import Tuza32.Fill

@[expose] public section

namespace Tuza32

open Margin Spec

/-- Every tournament of order `n ≥ 14` with `n ≡ 2 (mod 12)` meets the packing bound. -/
theorem P_mod2 (n : ℕ) (hn : n % 12 = 2) (h : 14 ≤ n) : NuLB n (gN n) := by
  have hdesign : ∃ B, FSpec n B := by
    by_cases h38 : 38 ≤ n
    · exact Fill.fdesign n (by omega) (by simpa only [hn, classStart] using h38)
    · have hsmall : n = 14 ∨ n = 26 := by omega
      exact Fill.fdesign_small n (by rcases hsmall with rfl | rfl <;> decide)
  have hn' : n = 12 * (n / 12) + 2 := by omega
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, 1 ≤ t ∧ n = 12 * t + 2 := ⟨n / 12, by omega, hn'⟩
  obtain ⟨B, hB⟩ := hdesign
  exact Margin.P_class2 t ht (Margin.design2OfFSpec hB)

end Tuza32
