module

public import Mathlib
public import ErdosRothschild.Optimisation

@[expose] public section

/-!
# Tuple-level length move

Moving one unit from the length to coordinate `m` multiplies `H` by `p (2-p)^L`,
`p = 2^(-b m) / S`: `H r L (b + e_m) = H r (L+1) b · p (2-p)^L`.
-/

namespace ErdosRothschild.Optimisation

open Finset

theorem sum_upd {r : ℕ} {β : Type*} [AddCommGroup β] (b : Fin r → ℤ) (m : Fin r) (v : ℤ)
    (g : ℤ → β) : ∑ i, g (Function.update b m v i) = ∑ i, g (b i) - g (b m) + g v := by
  have h1 := Finset.add_sum_erase Finset.univ (fun i => g (Function.update b m v i)) (Finset.mem_univ m)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => g (b i)) (Finset.mem_univ m)
  have h3 : ∑ i ∈ Finset.univ.erase m, g (Function.update b m v i)
      = ∑ i ∈ Finset.univ.erase m, g (b i) :=
    Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  simp only [Function.update_self] at h1
  rw [← h1, ← h2, h3]
  abel

/-- **Length move.** -/
theorem H_length_move {r : ℕ} (L : ℕ) (b : Fin r → ℤ) (m : Fin r) :
    H r L (Function.update b m (b m + 1)) = H r (L + 1) b *
      ((2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i)) *
        (2 - (2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i))) ^ L) := by
  unfold H
  have hS : ∑ i, (2 : ℚ) ^ (-(Function.update b m (b m + 1) i))
      = ∑ i, (2 : ℚ) ^ (-b i) - (2 : ℚ) ^ (-b m) + (2 : ℚ) ^ (-(b m + 1)) :=
    sum_upd b m _ (fun x => (2 : ℚ) ^ (-x))
  have hC : ∑ i, C (Function.update b m (b m + 1) i) = ∑ i, C (b i) - C (b m) + C (b m + 1) :=
    sum_upd b m _ C
  have hhalf : (2 : ℚ) ^ (-(b m + 1)) = (2 : ℚ) ^ (-b m) / 2 := by
    rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]; ring
  rw [hS, hC, C_succ (b m), hhalf]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [C_succ (L : ℤ),
    show -C (L : ℤ) - (∑ i, C (b i) - C (b m) + (C (b m) + b m))
      = (-C (L : ℤ) - ∑ i, C (b i)) + -b m by ring,
    show -(C (L : ℤ) + (L : ℤ)) - ∑ i, C (b i) = (-C (L : ℤ) - ∑ i, C (b i)) + -(L : ℤ) by ring,
    zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_neg (2 : ℚ) (L : ℤ), zpow_natCast]
  have hq0 : 0 < (2 : ℚ) ^ (-b m) := by positivity
  have hS0 : 0 < ∑ i, (2 : ℚ) ^ (-b i) :=
    Finset.sum_pos (fun i _ => by positivity) ⟨m, Finset.mem_univ m⟩
  generalize (2 : ℚ) ^ (-C (L : ℤ) - ∑ i, C (b i)) = E
  generalize (2 : ℚ) ^ (-b m) = q at hq0 ⊢
  generalize ∑ i, (2 : ℚ) ^ (-b i) = S at hS0 ⊢
  have hSne : S ≠ 0 := ne_of_gt hS0
  rw [show S - q + q / 2 = (2 * S - q) / 2 by ring, div_pow,
    show (2 : ℚ) - q / S = (2 * S - q) / S by field_simp, div_pow]
  generalize (2 * S - q) ^ L = W
  field_simp
  ring

/-- **Smoothing move.** One unit from coordinate `M` to a distinct coordinate `m`:
the factor is `2^(b M - b m - 1) (1 + u_M - u_m/2)^L` with old shares `u = 2^(-b)/S`. -/
theorem H_smooth_move {r : ℕ} (L : ℕ) (b : Fin r → ℤ) (M m : Fin r) (hne : m ≠ M) :
    H r L (Function.update (Function.update b M (b M - 1)) m (b m + 1)) = H r L b *
      ((2 : ℚ) ^ (b M - b m - 1) * (1 + (2 : ℚ) ^ (-b M) / (∑ i, (2 : ℚ) ^ (-b i))
        - (2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i)) / 2) ^ L) := by
  unfold H
  have hb1m : Function.update b M (b M - 1) m = b m := Function.update_of_ne hne _ _
  have h1 : ∑ i, (2 : ℚ) ^ (-(Function.update (Function.update b M (b M - 1)) m (b m + 1) i))
      = ∑ i, (2 : ℚ) ^ (-(Function.update b M (b M - 1) i))
        - (2 : ℚ) ^ (-(Function.update b M (b M - 1) m)) + (2 : ℚ) ^ (-(b m + 1)) :=
    sum_upd _ m _ (fun x => (2 : ℚ) ^ (-x))
  have h2 : ∑ i, (2 : ℚ) ^ (-(Function.update b M (b M - 1) i))
      = ∑ i, (2 : ℚ) ^ (-b i) - (2 : ℚ) ^ (-b M) + (2 : ℚ) ^ (-(b M - 1)) :=
    sum_upd b M _ (fun x => (2 : ℚ) ^ (-x))
  have k1 : ∑ i, C (Function.update (Function.update b M (b M - 1)) m (b m + 1) i)
      = ∑ i, C (Function.update b M (b M - 1) i) - C (Function.update b M (b M - 1) m)
        + C (b m + 1) := sum_upd _ m _ C
  have k2 : ∑ i, C (Function.update b M (b M - 1) i) = ∑ i, C (b i) - C (b M) + C (b M - 1) :=
    sum_upd b M _ C
  have hCM : C (b M - 1) = C (b M) - (b M - 1) := by
    have := C_succ (b M - 1); rw [sub_add_cancel] at this; linarith
  have hhalf : (2 : ℚ) ^ (-(b m + 1)) = (2 : ℚ) ^ (-b m) / 2 := by
    rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]; ring
  have hdbl : (2 : ℚ) ^ (-(b M - 1)) = 2 * (2 : ℚ) ^ (-b M) := by
    rw [show -(b M - 1) = -b M + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]; ring
  rw [h1, h2, k1, k2, hb1m, hCM, C_succ (b m), hhalf, hdbl,
    show -C (L : ℤ) - (∑ i, C (b i) - C (b M) + (C (b M) - (b M - 1)) - C (b m) + (C (b m) + b m))
      = (-C (L : ℤ) - ∑ i, C (b i)) + (b M - b m - 1) by ring,
    zpow_add₀ two_ne_zero]
  have hS0 : 0 < ∑ i, (2 : ℚ) ^ (-b i) :=
    Finset.sum_pos (fun i _ => by positivity) ⟨m, Finset.mem_univ m⟩
  generalize (2 : ℚ) ^ (-C (L : ℤ) - ∑ i, C (b i)) = E
  generalize (2 : ℚ) ^ (b M - b m - 1) = Z
  generalize (2 : ℚ) ^ (-b M) = qM
  generalize (2 : ℚ) ^ (-b m) = qm
  generalize ∑ i, (2 : ℚ) ^ (-b i) = S at hS0 ⊢
  have hSne : S ≠ 0 := ne_of_gt hS0
  rw [show S - qM + 2 * qM - qm + qm / 2 = S + qM - qm / 2 by ring,
    show (1 : ℚ) + qM / S - qm / S / 2 = (S + qM - qm / 2) / S by field_simp, div_pow]
  generalize (S + qM - qm / 2) ^ L = W
  field_simp

end ErdosRothschild.Optimisation
