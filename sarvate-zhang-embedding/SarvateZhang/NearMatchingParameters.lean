module

public import SarvateZhang.Counting

@[expose] public section

namespace SarvateZhang

/-- Number of cyclic difference triples removed from each of the first
two old layers. The third layer uses the remaining triangle budget. -/
def nearMatchingFirstTriples (u j : ℕ) : ℕ := j - (u - 3) / 2

def nearMatchingThirdTriples (u j : ℕ) : ℕ := 2 + 3 * j - 2 * nearMatchingFirstTriples u j

theorem nearMatchingTriples_bounds {u j : ℕ} (hu : 5 ≤ u) (hj : j ≤ 2 * u) :
    let a := nearMatchingFirstTriples u j
    let b := nearMatchingThirdTriples u j
    a ≤ j ∧ b + 1 ≤ u + j ∧ 12 * a + 6 * b = 18 * j + 12 ∧
      (6 * (u + j) + 5 < 7 * u → b + 3 ≤ u + j) := by
  dsimp [nearMatchingFirstTriples, nearMatchingThirdTriples]
  omega

/-- A reflection on the retired half-lengths has an odd sum. For
positive reflection the sum is immediately above the largest retired
half-length. For the mirror construction the sum leaves a disjoint
image of the retired half-length set. -/
theorem nearMatchingRegimes {u j m : ℕ} (hu : 5 ≤ u) (hj : j ≤ 2 * u)
    (ha : 0 < nearMatchingFirstTriples u j)
    (hm : m = 3 * nearMatchingFirstTriples u j ∨
      m = 3 * nearMatchingFirstTriples u j + 1) :
    let n := 6 * (u + j) + 5
    (∃ k : ℕ, k % 2 = 1 ∧ 3 * u ≤ k ∧ k ≤ 6 * j + 5 ∧ k + 2 * m ≤ n ∧
      ((m < k ∧ k ≤ m + 2) ∨ (2 * m < k ∧ k ≤ (n - 1) / 2))) ∨
      (nearMatchingFirstTriples u j = 1 ∧ n = 9 * u - 1) := by
  let a := nearMatchingFirstTriples u j
  let n := 6 * (u + j) + 5
  change 0 < a at ha
  change m = 3 * a ∨ m = 3 * a + 1 at hm
  have haform : a = j - (u - 3) / 2 := rfl
  change (∃ k : ℕ, k % 2 = 1 ∧ 3 * u ≤ k ∧ k ≤ 6 * j + 5 ∧ k + 2 * m ≤ n ∧
      ((m < k ∧ k ≤ m + 2) ∨ (2 * m < k ∧ k ≤ (n - 1) / 2))) ∨
      (a = 1 ∧ n = 9 * u - 1)
  by_cases hau : u ≤ a
  · let k := m + 1 + m % 2
    exact Or.inl ⟨k, by dsimp [k, n] at *; omega, by dsimp [k]; omega,
      by dsimp [k]; omega, by dsimp [k, n]; omega, Or.inl (by dsimp [k]; omega)⟩
  · let lb := max (2 * m + 3) (3 * u)
    let k := lb + (1 - lb % 2)
    have hkmod : k % 2 = 1 := by dsimp [k]; omega
    have hku : 3 * u ≤ k := by dsimp [k, lb]; omega
    have hkm : 2 * m < k := by dsimp [k, lb]; omega
    have hbound : k ≤ (n - 1) / 2 ∧ k + 2 * m ≤ n := by
      dsimp [k, lb, n]
      omega
    by_cases hk : k ≤ 6 * j + 5
    · exact Or.inl ⟨k, hkmod, hku, hk, hbound.2, Or.inr ⟨hkm, hbound.1⟩⟩
    · exact Or.inr (by dsimp [k, lb, n] at *; omega)

#print axioms nearMatchingRegimes

end SarvateZhang
