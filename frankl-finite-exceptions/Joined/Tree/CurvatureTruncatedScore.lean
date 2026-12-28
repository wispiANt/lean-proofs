module

public import Joined.Tree.CurvatureHistoryEnergy
public import Joined.Tree.CurvatureTail

@[expose] public section

open Finset WindowRanks
open scoped BigOperators

namespace WindowTree

/-- A bounded perturbation allows comparison of a conditional score
tail to the original cutoff residual, at a slightly lower threshold. -/
theorem curvature_truncated_score_comparison (T m Z Z' M u d : ℝ)
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hT : |T-m| ≤ 2*M) (hstep : |Z'-Z| ≤ d)
    (hsep : 4*M+2*d ≤ u) :
    (if u < Z' then Z'^2 else 0) ≤ 9*(T-m-Z)^2 := by
  split_ifs with h
  · have hz : Z' ≤ Z+d := by linarith only [(le_abs_self (Z'-Z)).trans hstep]
    have hz₀ : 0 < Z := by linarith
    have hr : Z ≤ |T-m-Z|+2*M := by
      have H := abs_add_le (T-m) (-(T-m-Z))
      rw [abs_neg,show T-m + -(T-m-Z) = Z by ring,abs_of_pos hz₀] at H
      linarith only [H,hT]
    have hb : Z' ≤ 3*|T-m-Z| := by linarith only [h,hz,hsep,hr,hM,hd]
    have hp := pow_le_pow_left₀ (show 0 ≤ Z' by linarith) hb 2
    simpa only [mul_pow,sq_abs,show (3 : ℝ)^2 = 9 by norm_num] using hp
  · positivity

/-- If every finite history fiber can be transported to the
selected fiber by a bounded score change, its truncated score
second moment is controlled by the unconditional residual. -/
theorem curvature_conditioned_truncated_score {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H]
    (hist : Ω → H) (y : H) (T Z : Ω → ℝ) (m M u d : ℝ)
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hT : ∀ x, |T x-m| ≤ 2*M) (hsep : 4*M+2*d ≤ u)
    (htransport : ∀ z ∈ (univ : Finset Ω).image hist, ∃ e : Equiv.Perm Ω,
      (∀ x, hist x = z ↔ hist (e x) = y) ∧
      (∀ x, hist x = z → |Z (e x)-Z x| ≤ d)) :
    (𝔼 x ∈ (univ.filter (fun x => hist x = y)), (if u < Z x then (Z x)^2 else 0)) ≤
      9*(𝔼 x : Ω, (T x-m-Z x)^2) := by
  classical
  let R (x : Ω) := (T x-m-Z x)^2
  let F (x : Ω) := if u < Z x then (Z x)^2 else 0
  let avg := 𝔼 x ∈ (univ.filter (fun x => hist x = y)), F x
  have hCell (z : H) (hz : z ∈ (univ : Finset Ω).image hist) :
      avg ≤ 9*(𝔼 x ∈ univ.filter (fun x => hist x = z), R x) := by
    obtain ⟨e,he,he'⟩ := htransport z hz
    have h := expect_equiv e (s := univ.filter (fun x => hist x = z))
      (t := univ.filter (fun x => hist x = y))
      (fun x => by simp only [mem_filter,mem_univ,true_and]; exact he x)
      (f := fun x => F (e x)) (g := F) (fun _ _ => rfl)
    rw [show avg = _ from h.symm,mul_expect]
    exact expect_le_expect fun x hx =>
      curvature_truncated_score_comparison (T x) m (Z x) (Z (e x)) M u d hM hd (hT x)
        (he' x (mem_filter.mp hx).2) hsep
  by_cases hn : Nonempty Ω
  · letI : Nonempty Ω := hn
    calc
      avg = 𝔼 x : Ω, avg := (Fintype.expect_const _).symm
      _ ≤ 𝔼 x : Ω, 9*finiteHistoryAverage (fun _ => 1) R hist x := by
        refine expect_le_expect fun x _ => ?_
        rw [history_average_eq_expect]
        have h := hCell (hist x) (mem_image_of_mem hist (mem_univ x))
        refine h.trans_eq (congrArg (fun x : ℝ => 9*x) ?_)
        exact expect_congr (by ext; simp) (fun _ _ => rfl)
      _ = _ := by rw [← mul_expect,history_avg_expect]
  · letI : IsEmpty Ω := not_nonempty_iff.mp hn
    simp [avg]

end WindowTree
