module

public import FixedProof.Greedy.Defs

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

/-- An exception occurring with small probability under uniform designations
also has small mass under any tilt with a bounded second moment. -/
theorem weighted_designation_exception {r n m d K B L t u : ℕ}
    (f : Test n m d K B L) (rep : Finset ℕ)
    (g : Finset (Fin n) → Finset (Fin n) → ℝ) {E Q : ℝ}
    (mass : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else 1) (fun _ => 1) ≤ E)
    (moment : dmean n m t u (fun H R => g H R ^ 2) (fun _ => 1) ≤ Q) :
    dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ √(Q * E) := by
  classical
  let X := fun σ : Equiv.Perm (Fin n) => g (σ • holes n m t) (σ • reps n (u + t - 1))
  let Y := fun σ : Equiv.Perm (Fin n) =>
    if f.NoPartition r rep (σ • holes n m t) (σ • reps n (u + t - 1)) then (0 : ℝ) else 1
  have sq (σ : Equiv.Perm (Fin n)) : Y σ ^ 2 = Y σ := by unfold Y; split_ifs <;> norm_num
  unfold dmean at mass moment ⊢
  simp only [mul_one] at mass moment ⊢
  change avg n m Y ≤ E at mass
  change avg n m (fun σ => (X σ) ^ 2) ≤ Q at moment
  have prod : (fun σ : Equiv.Perm (Fin n) =>
      if f.NoPartition r rep (σ • holes n m t) (σ • reps n (u + t - 1))
      then 0 else g (σ • holes n m t) (σ • reps n (u + t - 1))) =
      (fun σ => X σ * Y σ) := by
    funext σ
    unfold X Y
    split_ifs <;> simp
  rw [prod]
  have Q0 := (avg_nonneg fun _ _ => sq_nonneg _).trans moment
  have h := avg_mul_sq_le (m := m) X Y
  simp only [sq] at h
  have bound : avg n m (fun σ => X σ * Y σ) ^ 2 ≤ Q * E :=
    h.trans (mul_le_mul moment mass (avg_nonneg fun σ _ => by unfold Y; split_ifs <;> norm_num) Q0)
  have hb := Real.sqrt_le_sqrt bound
  rw [Real.sqrt_sq_eq_abs] at hb
  exact (le_abs_self _).trans hb

end Last
