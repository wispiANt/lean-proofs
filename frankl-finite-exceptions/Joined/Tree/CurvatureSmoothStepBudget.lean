module

public import Joined.Tree.CurvatureHistoryEnergy

@[expose] public section

open Finset WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Smooth score weights in the short window have linear drift at
the normalized score scale. Their products with the actual fields
use the square-step energy and the drift of those fields. -/
theorem curvature_smooth_step_budget {Ω H : Type*} [Fintype Ω] [Fintype H]
    (hist : Ω → H) (F x Δ ΔF : Ω → ℝ) (w w' : ℝ → ℝ)
    (M P K A L : ℝ) (hM : 0 < M) (hP : 0 < P) (hK : 0 < K)
    (hMP : M ≤ P) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hF : ∀ y, |F y| ≤ 6*M) (hw : ∀ y, |w (x y)| ≤ L*M/P) (hw' : ∀ y, |w' (x y)| ≤ L)
    (hMeas : ∀ y z, hist y = hist z → F y = F z ∧ x y = x z)
    (hTaylor : ∀ y, |w (x y+Δ y)-w (x y)-w' (x y)*Δ y| ≤ (L*P/M)*(Δ y)^2)
    (hLip : ∀ y, |w (x y+Δ y)-w (x y)| ≤ L*|Δ y|) :
    let E (H : Ω → ℝ) := 𝔼 y : Ω, |finiteHistoryAverage (fun _ => 1) H hist y|
    E Δ ≤ A*M/(K*P) → (𝔼 y : Ω, (Δ y)^2) ≤ A*M^2/(K*P^2) →
    E ΔF ≤ A*M/K → (𝔼 y : Ω, (ΔF y)^2) ≤ A*M^2/K →
    (E fun y => w (x y+Δ y)-w (x y)) ≤ 2*A*L*M/(K*P) ∧
    (E fun y => (F y+ΔF y)*w (x y+Δ y)-F y*w (x y)) ≤ 14*A*L*M/K := by
  intro E hΔ hΔ₂ hΔF hΔF₂
  have hQ : 0 ≤ L*P/M := by positivity
  have hB : 0 ≤ L*M/P := by positivity
  have hwstep := curvature_history_product_drift hist (fun _ => 1) x Δ (fun _ => 0) w w'
    1 (L*M/P) L (L*P/M) (by norm_num) hB hL hQ (by simp) hw hw'
    (fun y z hz => ⟨rfl,(hMeas y z hz).2⟩) hTaylor hLip
  have hfirst : L*E Δ+(L*P/M)*(𝔼 y : Ω, (Δ y)^2) ≤ 2*A*L*M/(K*P) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hΔ hL) (mul_le_mul_of_nonneg_left hΔ₂ hQ)).trans_eq ?_
    field_simp
    <;> ring
  constructor
  · apply le_trans _ hfirst
    simpa [E,finiteHistoryAverage,zero_pow (by decide : (2 : ℕ) ≠ 0)] using hwstep
  have hprod := curvature_history_product_drift hist F x Δ ΔF w w'
    (6*M) (L*M/P) L (L*P/M) (by positivity) hB hL hQ hF hw hw' hMeas hTaylor hLip
  have hS₁ : Real.sqrt (𝔼 y : Ω, (ΔF y)^2) ≤ Real.sqrt (A*M^2/K) :=
    Real.sqrt_le_sqrt hΔF₂
  have hS₂ : Real.sqrt (𝔼 y : Ω, (Δ y)^2) ≤ Real.sqrt (A*M^2/(K*P^2)) :=
    Real.sqrt_le_sqrt hΔ₂
  have hNorm : Real.sqrt (A*M^2/K)*Real.sqrt (A*M^2/(K*P^2)) = A*M^2/(K*P) := by
    rw [← Real.sqrt_mul (by positivity),show A*M^2/K*(A*M^2/(K*P^2)) = (A*M^2/(K*P))^2 by
      field_simp <;> ring,Real.sqrt_sq (by positivity)]
  have hmix := (mul_le_mul hS₁ hS₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hNorm
  refine hprod.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfirst (by positivity))
    (mul_le_mul_of_nonneg_left hΔF hB)) (mul_le_mul_of_nonneg_left hmix hL)).trans ?_)
  have hbase : A*L*M^2/(K*P) ≤ A*L*M/K := by
    calc
      _ = (A*L*M/K)*(M/P) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (div_le_one hP |>.mpr hMP)
  have he : 6*M*(2*A*L*M/(K*P))+(L*M/P)*(A*M/K)+L*(A*M^2/(K*P)) =
      14*(A*L*M^2/(K*P)) := by ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hbase (by norm_num : (0 : ℝ) ≤ 14)).trans_eq (by ring)

end WindowTree
