module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Joined.HiddenAvoidingDegreeDrift
public import Joined.HiddenPartDriftSummation

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

private theorem hidden_containing_mean_eq {n d : ℕ} (X : Row n) (g : Row n → ℝ) :
    (𝔼 A ∈ hiddenPartRows .contains d X, g A) =
      WindowSlices.inclusionAdjoint (univ : Row n) d g X := by
  unfold WindowSlices.inclusionAdjoint
  exact expect_congr (by ext A; simp only [hiddenPartRows,mem_filter,slice]) (fun _ _ => rfl)

private theorem real_degree_drift_abs_bound {n k j : ℕ} (hk : 0 < k) (hn : k+k ≤ n)
    (hj : j ≤ n) : |(j : ℝ)*(n-j+1)/((k : ℝ)*(n-k+1))| ≤ 2*j/k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (k : ℝ)+(k : ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hDur : (0 : ℝ) < n-k+1 := by linarith
  have hCoef : 0 ≤ (n : ℝ)-j+1 := by linarith
  rw [abs_of_nonneg (by positivity)]
  rw [mul_comm (k : ℝ),← div_div]
  apply div_le_div_of_nonneg_right _ hk'.le
  apply (div_le_iff₀ hDur).mpr
  exact mul_le_mul_of_nonneg_left (by linarith : (n : ℝ)-j+1 ≤ 2*(n-k+1)) (Nat.cast_nonneg j) |>.trans_eq
    (by ring)

/-- The uniform one-part L² deletion-drift bound. Both admissible
field types have a geometric degree bound, which makes the degree sum
uniform over the finite populations. -/
theorem hidden_part_uniform_deletion_drift {n k d : ℕ} (mode : HiddenFieldMode)
    (hk : 0 < k) (hn : k+k ≤ n) (hd : d ≤ n)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ d ∧ (k : ℝ)/d ≤ ρ)
      (k+d ≤ n ∧ ((k : ℝ)/(n-d : ℕ))*((d : ℝ)/(n-k : ℕ)) ≤ ρ) mode)
    (g : Row n → ℝ) :
    Real.sqrt (ms (univ : Row n) k (hiddenPartDeletionDrift mode d g)) ≤
      ((∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/k)*Real.sqrt (ms (univ : Row n) d g) := by
  let A (j : ℕ) := (2*(j : ℝ))*(Real.sqrt ρ)^j/(k : ℝ)
  have hA (j : ℕ) : 0 ≤ A j := by dsimp [A]; positivity
  have hA' : Summable (fun j : ℕ => (2*(j : ℝ))*(Real.sqrt ρ)^j) := by
    have hSq : ‖Real.sqrt ρ‖ < 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hρ.1 hρ.2
    simpa only [pow_one,mul_assoc] using (summable_pow_mul_geometric_of_norm_lt_one 1 hSq).mul_left 2
  have hProp (j : ℕ) (hj : j ≤ d) (f : Row n → ℝ) (hf : Last.Level (univ : Row n) d j f) :
      Real.sqrt (ms (univ : Row n) k (hiddenPartDeletionDrift mode d f)) ≤
      A j*Real.sqrt (ms (univ : Row n) d f) := by
    let D := (j : ℝ)*(n-j+1)/((k : ℝ)*(n-k+1))
    let U := ms (univ : Row n) d f
    have hU : 0 ≤ U := expect_nonneg fun _ _ => sq_nonneg _
    have hPop : k < n := by omega
    have hSq : ms (univ : Row n) k (hiddenPartDeletionDrift mode d f) ≤ D^2*ρ^j*U := by
      cases mode
      · obtain ⟨hkD,hRate⟩ := hFit
        have H := containing_field_degree_drift_norm hk hPop hkD hd f hf
        unfold hiddenPartDeletionDrift
        simp only [hidden_containing_mean_eq]
        refine H.trans ?_
        have hb := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ)/d) hRate j
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg D)) hU
      · obtain ⟨hkD,hRate⟩ := hFit
        have H := avoiding_field_degree_drift_norm hk hPop hkD f hf
        unfold hiddenPartDeletionDrift
        rw [H]
        apply mul_le_mul_of_nonneg_right _ hU
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
        have hdN : d < n := by omega
        have h₁ := Last.Lev.cf_le (A := k) (B := d) (M := n) (j := j) hkD hPop
        have h₂ := Last.Lev.cf_le (A := d) (B := k) (M := n) (j := j) (by omega) hdN
        have h₀ : 0 ≤ Last.fall n d k j := by unfold Last.fall; positivity
        have h₃ := mul_le_mul h₁ h₂ h₀ (pow_nonneg (by positivity) j)
        rw [← mul_pow,mul_comm ((d : ℝ)/(n-k : ℕ))] at h₃
        exact h₃.trans (pow_le_pow_left₀ (by positivity) hRate j)
    refine (Real.sqrt_le_sqrt hSq).trans ?_
    have hPow (i : ℕ) : Real.sqrt (ρ^i) = (Real.sqrt ρ)^i := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hρ.1 i),ih,pow_succ]
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg D) (pow_nonneg hρ.1 _)),
      Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq_eq_abs,hPow]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg U)
    have H := mul_le_mul_of_nonneg_right (real_degree_drift_abs_bound (j := j) hk hn (hj.trans hd))
      (pow_nonneg (Real.sqrt_nonneg ρ) j)
    refine H.trans_eq ?_
    dsimp only [A]
    rw [div_mul_eq_mul_div]
  refine (hidden_part_deletion_norm_from_levels mode A hA hProp g).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  simp only [A,← sum_div]
  exact div_le_div_of_nonneg_right
    (hA'.sum_le_tsum _ (fun j _ => by positivity)) (by positivity)

end WindowRanks
