module

public import Joined.HistoryDriftPath
public import Joined.Tree.CurvatureHistoryEnergy

@[expose] public section

open Finset WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Sum the predictable changes over a path in normalized counting
measure. The test is fixed at the first endpoint. -/
theorem curvature_endpoint_path_pairing {Ω H : Type*} [Fintype Ω] [Fintype H]
    (X : ℕ → Ω → ℝ) (hist : ℕ → Ω → H) (F : Ω → ℝ)
    (n : ℕ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, |F x| ≤ 1)
    (hMeas : ∀ i < n, ∀ x y, hist i x = hist i y → F x = F y)
    (hD : ∀ i < n, (𝔼 x : Ω, |finiteHistoryAverage (fun _ => 1)
      (fun y => X (i+1) y-X i y) (hist i) x|) ≤ B) :
    |𝔼 x : Ω, F x*(X n x-X 0 x)| ≤ n*B := by
  classical
  by_cases hΩ : Nonempty Ω
  · letI := hΩ
    have hC : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    have h (i : ℕ) (hi : i < n) :
        (∑ x : Ω, |finiteHistoryAverage (fun _ => 1)
          (fun y => X (i+1) y-X i y) (hist i) x|) ≤ Fintype.card Ω*B := by
      have H := hD i hi
      rw [expect_eq_sum_div_card,card_univ] at H
      exact ((div_le_iff₀ hC).mp H).trans_eq (mul_comm ..)
    have H := finite_history_path_correlation (fun _ : Ω => 1) X hist F
      (fun _ => zero_le_one) hF 0 n (fun _ => Fintype.card Ω*B)
      (by simpa only [zero_add] using hMeas)
      (by simpa only [zero_add,one_mul] using h)
    simp only [zero_add,one_mul,sum_const,card_range,nsmul_eq_mul] at H
    rw [expect_eq_sum_div_card,card_univ,abs_div,abs_of_pos hC]
    exact (div_le_iff₀ hC).mpr (H.trans_eq (by ring))
  · haveI : IsEmpty Ω := not_nonempty_iff.mp hΩ
    simp only [univ_eq_empty,expect_empty,abs_zero]
    positivity

/-- Move the real phase in a product with a partner field. Path
pairing in both directions and the score's endpoint second moment
suffice for the mixed term. -/
theorem curvature_endpoint_phase_pairing {Ω : Type*} [Fintype Ω]
    (F P Q A B : Ω → ℝ) (u v w e : ℝ)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hF : ∀ x, |F x| ≤ 1)
    (hP : |𝔼 x : Ω, (F x*A x)*(P x-Q x)| ≤ u)
    (hA : |𝔼 x : Ω, A x*(B x-A x)| ≤ v)
    (hB : |𝔼 x : Ω, B x*(A x-B x)| ≤ w)
    (hPQ : (𝔼 x : Ω, (P x-Q x)^2) ≤ e) :
    |𝔼 x : Ω, F x*(P x-Q x)*B x| ≤ u+Real.sqrt (v+w)*Real.sqrt e := by
  have hID : (𝔼 x : Ω, (B x-A x)^2) =
      -(𝔼 x : Ω, A x*(B x-A x))-(𝔼 x : Ω, B x*(A x-B x)) := by
    rw [← expect_neg_distrib,← expect_sub_distrib]
    exact expect_congr rfl fun _ _ => by ring
  have hAB : (𝔼 x : Ω, (B x-A x)^2) ≤ v+w := by
    rw [hID]
    linarith only [hA,hB,neg_le_abs (𝔼 x : Ω, A x*(B x-A x)),
      neg_le_abs (𝔼 x : Ω, B x*(A x-B x))]
  have hsplit : (𝔼 x : Ω, F x*(P x-Q x)*B x) =
      (𝔼 x : Ω, (F x*A x)*(P x-Q x)) +
      (𝔼 x : Ω, F x*(P x-Q x)*(B x-A x)) := by
    rw [← expect_add_distrib]
    exact expect_congr rfl fun _ _ => by ring
  rw [hsplit]
  refine (abs_add_le ..).trans (add_le_add hP ?_)
  have hmean : (𝔼 x : Ω, |B x-A x| * |P x-Q x|) ≤
      Real.sqrt (v+w)*Real.sqrt e := by
    have hh := expect_mul_sq_le_sq_mul_sq univ (fun x : Ω => |B x-A x|) (fun x => |P x-Q x|)
    simp only [sq_abs] at hh
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (add_nonneg hv hw),Real.sq_sqrt he]
    exact hh.trans (mul_le_mul hAB hPQ (expect_nonneg fun _ _ => sq_nonneg _) (add_nonneg hv hw))
  refine (abs_expect_le ..).trans ((expect_le_expect (fun x _ => ?_)).trans hmean)
  rw [abs_mul,abs_mul,mul_comm |B x-A x|,mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hF x)

end WindowTree
