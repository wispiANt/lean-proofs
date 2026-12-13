module

public import Alspach.BFMExt
public import Alspach.BFMBase

@[expose] public section

/-!
# BFM, part 5: connected 4-regular circulants with a generator coprime to `n`

* `exists_HD`: every `Γ(α, k, c)` with `c` a unit (one second-kind cycle), `k ≥ 3`, and
  `c ≠ ±1` when `α = 1`, has a Hamilton decomposition with property P (induction on `α` by
  BFM Lemma 1; bases BFM Lemma 2 and `Γ(3, k, ±1)`).
  The isomorphism `Γ(α, k, c) → ⟨{a, b}⟩_n` is `(i, j) ↦ i b + j a` with `α = gcd(a, n)`,
  `k = n / α` and `c a = α b` (BFM §2).
-/

namespace Alspach
namespace BFM

theorem exists_HD (k : ℕ) [NeZero k] (hk : 3 ≤ k) (c : ZMod k) (hc : IsUnit c) :
    ∀ α : ℕ, 0 < α → (α = 1 → c ≠ 1 ∧ c ≠ -1) → Nonempty (HD α k c) := by
  haveI : Fact (1 < k) := ⟨by omega⟩
  have hc0 : c ≠ 0 := hc.ne_zero
  intro α
  induction α using Nat.strong_induction_on with
  | _ α ih =>
    intro hα hα1
    rcases α with _ | _ | _ | m
    · omega
    · obtain ⟨hc1, hcm⟩ := hα1 rfl
      exact ⟨base1HD hk hc hc0 hc1 hcm⟩
    · exact ⟨base2HD hk hc⟩
    · by_cases hex : m = 0 ∧ (c = 1 ∨ c = -1)
      · obtain ⟨rfl, hcx⟩ := hex
        exact ⟨exceptionHD hk hcx⟩
      · obtain ⟨H⟩ := ih (m + 1) (by omega) (by omega) (fun h =>
          ⟨fun h1 => hex ⟨by omega, Or.inl h1⟩, fun h1 => hex ⟨by omega, Or.inr h1⟩⟩)
        exact ⟨lemma1 H⟩

end BFM

open BFM

end Alspach
