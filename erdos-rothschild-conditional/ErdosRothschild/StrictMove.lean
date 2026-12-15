module

public import Mathlib
public import ErdosRothschild.UnitGain
public import ErdosRothschild.LengthMove

@[expose] public section

/-!
# Strict improvement by the two unit moves on actual tuples

`p = 2^(-b m)/S` is the share of coordinate `m` (a minimum in the intended use). `p < 1` is a stated
hypothesis here (it holds whenever `r ≥ 2`); admissibility in the box is not part of these lemmas.
-/

namespace ErdosRothschild.Optimisation

theorem H_pos {r : ℕ} (L : ℕ) (b : Fin r → ℤ) (m : Fin r) : 0 < H r L b := by
  unfold H
  have hS0 : 0 < ∑ i, (2 : ℚ) ^ (-b i) :=
    Finset.sum_pos (fun i _ => by positivity) ⟨m, Finset.mem_univ m⟩
  exact mul_pos (by positivity) (pow_pos hS0 _)

/-- Length move gains when `(L_old - 1) p ≥ 1` (here `L_old = L + 1`). -/
theorem H_length_gain {r : ℕ} (L : ℕ) (b : Fin r → ℤ) (m : Fin r)
    (hp1 : (2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i)) < 1)
    (h : 1 ≤ (L : ℚ) * ((2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i)))) :
    H r (L + 1) b < H r L (Function.update b m (b m + 1)) := by
  have hS0 : 0 < ∑ i, (2 : ℚ) ^ (-b i) :=
    Finset.sum_pos (fun i _ => by positivity) ⟨m, Finset.mem_univ m⟩
  rw [H_length_move]
  exact lt_mul_of_one_lt_right (H_pos _ b m) (gain_length (div_pos (by positivity) hS0) hp1 h)

/-- Smoothing a coordinate `M = m + D` (`D ≥ 2`) into `m` gains when `(L-1) p < 1`, `L ≥ 2`. -/
theorem H_smooth_gain {r L D : ℕ} (b : Fin r → ℤ) (M m : Fin r) (hne : m ≠ M)
    (hD : b M = b m + D) (hL : 2 ≤ L) (hD2 : 2 ≤ D)
    (hp1 : (2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i)) < 1)
    (h : ((L : ℚ) - 1) * ((2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i))) < 1) :
    H r L b < H r L (Function.update (Function.update b M (b M - 1)) m (b m + 1)) := by
  have hS0 : 0 < ∑ i, (2 : ℚ) ^ (-b i) :=
    Finset.sum_pos (fun i _ => by positivity) ⟨m, Finset.mem_univ m⟩
  rw [H_smooth_move L b M m hne]
  have e1 : (2 : ℚ) ^ (b M - b m - 1) = 2 ^ (D - 1) := by
    rw [hD, show b m + (D : ℤ) - b m - 1 = ((D - 1 : ℕ) : ℤ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, zpow_natCast]
  have e2 : (2 : ℚ) ^ (-b M) = 2 ^ (-b m) * (1 / 2) ^ D := by
    rw [hD, neg_add, zpow_add₀ two_ne_zero, zpow_neg (2 : ℚ) (D : ℤ), zpow_natCast, one_div,
      inv_pow]
  rw [e1, e2]
  have key := gain_smooth hL hD2 (div_pos (by positivity) hS0) hp1 h
  have e3 : (1 : ℚ) + 2 ^ (-b m) * (1 / 2) ^ D / (∑ i, (2 : ℚ) ^ (-b i))
      - 2 ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i)) / 2
      = 1 - (1 / 2 - (1 / 2) ^ D) * (2 ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i))) := by ring
  rw [e3]
  exact lt_mul_of_one_lt_right (H_pos _ b m) key

end ErdosRothschild.Optimisation
