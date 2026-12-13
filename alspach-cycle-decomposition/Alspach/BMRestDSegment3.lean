module

public import Alspach.BMRestDSegment2

@[expose] public section

/-! BM `h = 1` rest: the triples, the small orders, `OneHamRest`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
theorem head_rest {n : ℕ} [NeZero n] (hr : n % 24 = 0 ∨ n % 24 = 16 ∨ n % 24 = 18) : Head n := by
  have h0 := NeZero.pos n
  rcases hr with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 24 * k := ⟨n / 24, by omega⟩
    by_cases hk : 3 ≤ k
    · exact head_0 hk rfl
    · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      · exact head_small (by norm_num)
      · exact head_small (by norm_num)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 24 * k + 16 := ⟨n / 24, by omega⟩
    by_cases hk : 2 ≤ k
    · exact head_16 hk rfl
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact head_small (by norm_num)
      · exact head_small (by norm_num)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 24 * k + 18 := ⟨n / 24, by omega⟩
    by_cases hk : 3 ≤ k
    · exact head_18 hk rfl
    · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · exact head_small (by norm_num)
      · exact head_small (by norm_num)
      · exact head_small (by norm_num)


end BMRest
end Alspach
