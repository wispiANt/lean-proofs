module

public import CancellativeFive.EdgeAvg

@[expose] public section

namespace CancellativeFive.Weighted
open Finset

variable {V : Type*} {H : Finset (Finset V)} {x : V → ℝ}

theorem avgE_add (H : Finset (Finset V)) (x : V → ℝ) (f g : Finset V → ℝ) :
    avgE H x (fun E => f E + g E) = avgE H x f + avgE H x g := by
  simp only [avgE, mul_add, sum_add_distrib, add_div]

theorem avgE_sub (H : Finset (Finset V)) (x : V → ℝ) (f g : Finset V → ℝ) :
    avgE H x (fun E => f E - g E) = avgE H x f - avgE H x g := by
  simp only [avgE, mul_sub, sum_sub_distrib, sub_div]

theorem avgE_const (hp : 0 < poly H x) (c : ℝ) :
    avgE H x (fun _ => c) = c := by
  rw [avgE, ← sum_mul, div_eq_iff hp.ne', mul_comm c]
  rfl

theorem avgE_mul_left (H : Finset (Finset V)) (x : V → ℝ) (c : ℝ) (f : Finset V → ℝ) :
    avgE H x (fun E => c * f E) = c * avgE H x f := by
  unfold avgE
  rw [← mul_div_assoc, mul_sum]
  exact congrArg (· / poly H x) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem avgE_mono (hx : ∀ i, 0 ≤ x i) (hp : 0 < poly H x)
    {f g : Finset V → ℝ} (h : ∀ E ∈ H, f E ≤ g E) : avgE H x f ≤ avgE H x g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun E he =>
    mul_le_mul_of_nonneg_left (h E he) (prod_nonneg fun i _ => hx i)) hp.le

theorem avgE_congr {f g : Finset V → ℝ} (h : ∀ E ∈ H, f E = g E) :
    avgE H x f = avgE H x g := by
  exact congrArg (· / poly H x) (sum_congr rfl fun E he => congrArg ((∏ i ∈ E, x i) * ·) (h E he))

end CancellativeFive.Weighted
