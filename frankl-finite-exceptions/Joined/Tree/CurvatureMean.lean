module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

set_option maxHeartbeats 600000 in
/-- The finite Taylor reduction in §24.6(d). The analytic remainder
bound and the projected, Gaussian and linear terms are separate inputs
to the final curvature estimate. -/
theorem curvature_mean_bound (S : Finset Ω) (μ T Z : Ω → ℝ) (ψ φ : ℝ → ℝ)
    (P m C : ℝ) (hP : 0 < P) (hμ : ∀ x ∈ S, 0 ≤ μ x)
    (htaylor : ∀ x y, |ψ y - ψ x - (y - x) * φ x| ≤ C * (y - x)^2) :
    |P * (∑ x ∈ S, μ x * ψ (T x / P)) - m| ≤
      |P * (∑ x ∈ S, μ x * ψ (Z x / P))| +
      |∑ x ∈ S, μ x * ((T x - m - Z x) * φ (Z x / P))| +
      |m| * |(∑ x ∈ S, μ x * φ (Z x / P)) - 1| +
      C / P * ∑ x ∈ S, μ x * (T x - Z x)^2 := by
  let e := fun x => P * (ψ (T x / P) - ψ (Z x / P)) - (T x - Z x) * φ (Z x / P)
  have he (x : Ω) : |e x| ≤ C / P * (T x - Z x)^2 := by
    have h := mul_le_mul_of_nonneg_left (htaylor (Z x / P) (T x / P)) hP.le
    have hdiff : T x / P - Z x / P = (T x - Z x) / P := (sub_div ..).symm
    have hl : P * (ψ (T x / P) - ψ (Z x / P) - (T x / P - Z x / P) * φ (Z x / P)) =
        e x := by
      rw [hdiff]
      dsimp [e]
      field_simp
    have hr : P * (C * (T x / P - Z x / P)^2) = C / P * (T x - Z x)^2 := by
      rw [hdiff]
      field_simp
    have hmul :
        |e x| = P * |ψ (T x / P) - ψ (Z x / P) - (T x / P - Z x / P) * φ (Z x / P)| := by
      rw [← hl, abs_mul, abs_of_pos hP]
    rw [hmul, ← hr]
    exact h
  have hsum : |∑ x ∈ S, μ x * e x| ≤ C / P * ∑ x ∈ S, μ x * (T x - Z x)^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [abs_mul, abs_of_nonneg (hμ x hx)]
    calc
      _ ≤ μ x * (C / P * (T x - Z x)^2) := mul_le_mul_of_nonneg_left (he x) (hμ x hx)
      _ = _ := by ring
  have hid :
      P * (∑ x ∈ S, μ x * ψ (T x / P)) - m =
        P * (∑ x ∈ S, μ x * ψ (Z x / P)) +
        (∑ x ∈ S, μ x * ((T x - m - Z x) * φ (Z x / P))) +
        m * ((∑ x ∈ S, μ x * φ (Z x / P)) - 1) +
        ∑ x ∈ S, μ x * e x := by
    let f := fun x => μ x * ((T x - m - Z x) * φ (Z x / P))
    let g := fun x => μ x * φ (Z x / P)
    have hpoint (x : Ω) : P * (μ x * ψ (T x / P)) =
        P * (μ x * ψ (Z x / P)) + f x + m * g x + μ x * e x := by
      dsimp [f, g, e]
      ring
    change P * (∑ x ∈ S, μ x * ψ (T x / P)) - m =
      P * (∑ x ∈ S, μ x * ψ (Z x / P)) + (∑ x ∈ S, f x) +
        m * ((∑ x ∈ S, g x) - 1) + ∑ x ∈ S, μ x * e x
    conv_lhs =>
      rw [mul_sum, sum_congr rfl (fun x _ => hpoint x), sum_add_distrib,
        sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    ring
  let a := P * (∑ x ∈ S, μ x * ψ (Z x / P))
  let b := ∑ x ∈ S, μ x * ((T x - m - Z x) * φ (Z x / P))
  let d := (∑ x ∈ S, μ x * φ (Z x / P)) - 1
  let E := ∑ x ∈ S, μ x * e x
  rw [hid]
  change |a + b + m * d + E| ≤ |a| + |b| + |m| * |d| +
    C / P * ∑ x ∈ S, μ x * (T x - Z x)^2
  calc
    _ ≤ |a + b + m * d| + |E| := abs_add_le _ _
    _ ≤ (|a + b| + |m * d|) + |E| := add_le_add_left (abs_add_le _ _) _
    _ ≤ (|a| + |b| + |m * d|) + |E| :=
      add_le_add_left (add_le_add_left (abs_add_le a b) _) _
    _ ≤ _ := by
      rw [abs_mul m d]
      exact add_le_add_right hsum _

end WindowTree
