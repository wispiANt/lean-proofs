module

public import Tuza32.Odd11
public import Tuza32.OddAll
public import Tuza32.Fill

@[expose] public section

/-!
# Tuza 32: `P(n)` for every odd `n ≥ 5`

* `n ≡ 11 (mod 12)`, `n ≥ 59` (`P11`): Lemma Z. If some vertex has score `(n-1)/2`, the balanced branch
  `Odd11.bal11` with the class-10 design `Fill.fdesign (n-1)` (`n - 1 ≡ 10 (mod 12)`, `n - 1 ≥ 58`).
  Otherwise no vertex is regular (`r = 0`) and lean21's off-balance branch `k5_branch_11` applies.
* every other odd `n ≥ 5`: lean21's `P_odd`.
-/

open Finset

namespace Tuza32.Odd

open Tuza32 Tuza32.Spec Tuza32.Margin

/-- **`P(n)` for `n ≡ 11 (mod 12)`, `n ≥ 59`.** -/
theorem P11 (n : ℕ) (hn : n % 12 = 11) (h59 : 59 ≤ n) : NuLB n (gN n) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 12 * t + 22 + 1 := ⟨(n - 23) / 12, by omega⟩
  have ht3 : 3 ≤ t := by omega
  intro adj hT
  by_cases hreg : ∃ x, outdeg adj x = 6 * t + 11
  · obtain ⟨x, hx⟩ := hreg
    obtain ⟨B, hB⟩ := Tuza32.Fill.fdesign (12 * t + 22) (by omega)
      (by rw [show (12 * t + 22) % 12 = 10 by omega]; show 58 ≤ 12 * t + 22; omega)
    exact Tuza32.Odd11.bal11 hB ht3 hT x hx
  · have hr0 : regular adj ((12 * t + 22 + 1 - 1) / 2) = ∅ := by
      rw [show (12 * t + 22 + 1 - 1) / 2 = 6 * t + 11 by omega]
      unfold regular
      rw [filter_eq_empty_iff]
      intro v _ hv
      exact hreg ⟨v, hv⟩
    obtain ⟨P, hP, hc⟩ := k5_branch_11 (n := 12 * t + 22 + 1) (by omega) hT (by
      rw [hr0, card_empty, Nat.cast_zero, sub_zero]
      have hq : (0 : ℚ) ≤ t := Nat.cast_nonneg t
      push_cast
      nlinarith [mul_nonneg hq hq, mul_nonneg (mul_nonneg hq hq) hq])
    exact ⟨P, hP, hc⟩

/-- **`P(n)` for every odd `n ≥ 5`**: every tournament on `n` vertices has at least
`g(n) = ⌈⌊(n-1)²/4⌋/2⌉` arc-disjoint transitive triangles. -/
theorem P_odd_all (n : ℕ) (hn : n % 2 = 1) (h : 5 ≤ n) : NuLB n (gN n) := by
  by_cases h11 : n % 12 = 11 ∧ 59 ≤ n
  · exact P11 n h11.1 h11.2
  · exact P_odd n hn h (fun h' => by omega)

end Tuza32.Odd
