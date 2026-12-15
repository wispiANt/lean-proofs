module

public import Mathlib
public import SquareDifference.InducedSubgraph

@[expose] public section

/-!
# The parameter choice

Step 1 (`parameters`): for `k, g ≥ 3`, `D ≥ 1` and `m ≥ 2`, with `H` the left side of the threshold
of `induced_of_majority` and `A = 4*D*m*(16*D*m^2)^2`, take `u = 1 + H + A + 2k`, `t = 2u`,
`R = t^(2g-1)`, so `B = t^(2g) = R*t`, and `h = B*u`, `L = 2R`, `Q = 8*D*m^2*L`. Then `L*h = N` and
`4*D*m*Q^2 = A*R^2 ≤ N`. The large powers stay symbolic: `parameters_core` works over opaque `H`,
`A`, `u`, `R`.

Step 2 (`of_density_majority`): with `D = 2^(4k+5)` and a majority premise of the form of
`density_majority` at this `k`, choose `m`, apply `parameters`, then `induced_of_majority`.
-/

namespace Alweiss

open Finset

/-- The arithmetic core over opaque `H`, `A`, `u`, `R` with `t = 2u` and `B = R*t`. -/
theorem parameters_core (k D m H A u R : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) (hm : 1 ≤ m)
    (hA : 4 * D * m * (16 * D * m ^ 2) ^ 2 = A) (hu : u = 1 + H + A + 2 * k) (hR : 2 * u ≤ R) :
    1 ≤ 2 * u ∧ 1 ≤ R * (2 * u) * u ∧ R * (2 * u) * (2 * u) = 2 * (R * (2 * u) * u) ∧
      4 * k * (R * (2 * u) * u) ≤ (R * (2 * u)) ^ 2 ∧ H ≤ k * (2 * u) ∧
      4 * D * m * (8 * D * m ^ 2 * (2 * R)) ^ 2 ≤ (R * (2 * u)) ^ 2 ∧
      4 * D * m ^ 2 * (2 * R) < 8 * D * m ^ 2 * (2 * R) ∧ 0 < 2 * R ∧
      (R * (2 * u)) ^ 2 ≤ 2 * R * (R * (2 * u) * u) := by
  have hu1 : 1 ≤ u := by omega
  have hR1 : 1 ≤ R := by omega
  refine ⟨by omega, ?_, by ring, ?_, ?_, ?_, ?_, by omega, le_of_eq (by ring)⟩
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · calc 4 * k * (R * (2 * u) * u) = (R * (2 * u)) * ((2 * u) * (2 * k)) := by ring
      _ ≤ (R * (2 * u)) * ((2 * u) * R) := by gcongr; omega
      _ = (R * (2 * u)) ^ 2 := by ring
  · calc H ≤ 1 * (2 * u) := by omega
      _ ≤ k * (2 * u) := Nat.mul_le_mul_right _ hk
  · have hAu : A ≤ (2 * u) * (2 * u) :=
      le_trans (by omega : A ≤ 2 * u) (Nat.le_mul_of_pos_right _ (by omega))
    calc 4 * D * m * (8 * D * m ^ 2 * (2 * R)) ^ 2 = A * R ^ 2 := by rw [← hA]; ring
      _ ≤ ((2 * u) * (2 * u)) * R ^ 2 := Nat.mul_le_mul_right _ hAu
      _ = (R * (2 * u)) ^ 2 := by ring
  · have hx : 0 < D * m ^ 2 * (2 * R) := by positivity
    have e1 : 4 * D * m ^ 2 * (2 * R) = 4 * (D * m ^ 2 * (2 * R)) := by ring
    have e2 : 8 * D * m ^ 2 * (2 * R) = 8 * (D * m ^ 2 * (2 * R)) := by ring
    rw [e1, e2]; omega

/-- Step 1: the parameter choice for `induced_of_majority` and the majority premise. -/
theorem parameters (k g D m : ℕ) (hk : 3 ≤ k) (hg : 3 ≤ g) (hD : 1 ≤ D) (hm : 2 ≤ m) :
    ∃ t h Q L : ℕ, 1 ≤ t ∧ 1 ≤ h ∧ t ^ (2 * g) * t = 2 * h ∧ 4 * k * h ≤ (t ^ (2 * g)) ^ 2 ∧
      2 * (g + 1) * (2 ^ 32 * 2 ^ g) * (2 * k) ^ g ≤ k * t ∧
      4 * D * m * Q ^ 2 ≤ (t ^ (2 * g)) ^ 2 ∧ 4 * D * m ^ 2 * L < Q ∧ 0 < L ∧
      (t ^ (2 * g)) ^ 2 ≤ L * h := by
  obtain ⟨A, hA⟩ : ∃ A, 4 * D * m * (16 * D * m ^ 2) ^ 2 = A := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + 2 * (g + 1) * (2 ^ 32 * 2 ^ g) * (2 * k) ^ g + A + 2 * k :=
    ⟨_, rfl⟩
  have hB : (2 * u) ^ (2 * g) = (2 * u) ^ (2 * g - 1) * (2 * u) := by
    rw [← pow_succ]; congr 1; omega
  have hR : 2 * u ≤ (2 * u) ^ (2 * g - 1) := Nat.le_self_pow (by omega) _
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ :=
    parameters_core k D m _ A u ((2 * u) ^ (2 * g - 1)) (by omega) hD (by omega) hA hu hR
  refine ⟨2 * u, (2 * u) ^ (2 * g) * u, 8 * D * m ^ 2 * (2 * (2 * u) ^ (2 * g - 1)),
    2 * (2 * u) ^ (2 * g - 1), ?_⟩
  rw [hB]
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩

/-- Step 2: `induced_of_majority` applied to a majority premise of the form of `density_majority`
at `D = 2^(4k+5)`. -/
theorem of_density_majority (k g : ℕ) (hk : 3 ≤ k) (hg : 3 ≤ g)
    (hmaj : ∃ m ≥ 2, ∀ N Q L h : ℕ, 1 ≤ h → 4 * k * h ≤ N →
      4 * 2 ^ (4 * k + 5) * m * Q ^ 2 ≤ N → 4 * 2 ^ (4 * k + 5) * m ^ 2 * L < Q → 0 < L →
      N ≤ L * h → ∃ Good : Finset (Finset ℕ), Good ⊆ (range N).powersetCard (4 * k * h) ∧
        ((range N).powersetCard (4 * k * h)).card < 2 * Good.card ∧
        ∀ A ∈ Good, ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S) :
    ∃ X : Finset ℤ, ¬ (squareGraph.induce (↑X : Set ℤ)).Colorable k ∧
      ∀ (v : (↑X : Set ℤ)) (c : (squareGraph.induce (↑X : Set ℤ)).Walk v v),
        c.IsCycle → g < c.length := by
  obtain ⟨m, hm, hmaj⟩ := hmaj
  obtain ⟨t, h, Q, L, ht, hh, hs, hN, hthr, hQ, hLQ, hL, hNL⟩ :=
    parameters k g (2 ^ (4 * k + 5)) m hk hg Nat.one_le_two_pow hm
  obtain ⟨Good, hGood, hhalf, hdense⟩ := hmaj _ Q L h hh hN hQ hLQ hL hNL
  exact induced_of_majority k g t h hk hg ht hs hN hthr Good hGood hhalf hdense

end Alweiss
