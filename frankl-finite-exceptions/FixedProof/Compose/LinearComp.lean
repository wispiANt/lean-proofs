module

public import FixedProof.Compose.GaussianTest
public import FixedProof.Compose.Test57
public import FixedProof.Compose.TiltMean

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators Pointwise

namespace Last
open Last.Comp

variable {n m d K L r t u : ℕ} {c : Fin n → ℝ} {S h A ε B₀ : ℝ}

/-- A nonnegative spatial weight, common to all rows, can be used in the linear
composition test even when it depends on the designation. -/
theorem linear_comp (U : Long r n t u d m K L c S h A)
    (f : Test n m d K ((r - 1) * L) L)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {g : Finset (Fin n) → Finset (Fin n) → ℝ} (g0 : ∀ H R, 0 ≤ g H R)
    (g1 : dmean n m t u g (fun _ => 1) ≤ 1)
    (hmom : ∀ i < r, dmean n m t u g
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ ε)
    (W : Finset (Fin n) → Finset (Fin n) → (Fin r → ℝ) → ℝ)
    (w0 : ∀ H R x, 0 ≤ W H R x) (wB : ∀ H R, Wt 3 (W H R) B₀) :
    (∑ i : Fin r, dmean n m t u g (fun σ =>
      (f.rowCut (repN t u rep i) σ : ℝ) *
        barP i (freeQ m c (σ • holes n m t) (σ • reps n (u + t - 1)))
          (W (σ • holes n m t) (σ • reps n (u + t - 1)))
          (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
            (σ • rowPos n m d (repN t u rep i) K)))) ≤
    (1 + B₀) * ((r * cst r (6 * A) + r * (6 * A)) *
      (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) := by
  have B0 := (wB ∅ ∅).C0
  let s := (1 + B₀)⁻¹
  have s0 : 0 < s := inv_pos.mpr (by linarith)
  have hp : 0 < √(m : ℝ) := by
    have hm : 0 < m := by have := U.frame.hm; have := U.frame.ht; omega
    exact Real.sqrt_pos.mpr (by exact_mod_cast hm)
  let F := fun H R (_ : Fin r) (z : ℝ) x => z * (s * W H R x)
  have hF (H R i) : Smo (F H R i) A := by
    apply linear_smo
    refine ((wB H R).smul s).mono ?_
    rw [abs_of_pos s0]
    calc
      _ ≤ 1 := by
        change (1 + B₀)⁻¹ * B₀ ≤ 1
        rw [inv_mul_eq_div, div_le_one₀ (by positivity)]
        linarith
      _ ≤ A := U.A1
  have hn (H R) (x : Fin r → ℝ) (_ : ∑ i, x i = 0) (z : Fin r → ℝ)
      (hz : ∑ i, z i ≤ 0) : ∑ i, F H R i (z i) x ≤ 0 :=
    linear_admissible (fun y => mul_nonneg s0.le (w0 H R y)) x hz
  have res := theorem57_test U f hrep hrep2 g0 g1 hmom hε hF hn
  have point (H R : Finset (Fin n)) (i : Fin r) (T y : ℝ) :
      √(m : ℝ) * barP i (freeQ m c H R) (F H R i (T / √m)) y =
        s * (T * barP i (freeQ m c H R) (W H R) y) := by
    unfold barP F
    simp_rw [← mul_assoc, integral_const_mul]
    field_simp
  simp_rw [point, dmean_const_mul, ← mul_sum] at res
  exact (le_inv_mul_iff₀ s0).mpr res |>.trans_eq (by simp [s])

end Last
