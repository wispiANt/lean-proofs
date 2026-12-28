module

public import Joined.WindowHomogeneous.FixedChild

@[expose] public section

/-! States with a moment of order `q` are states for each smaller order. -/

open MeasureTheory WindowMerge Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

theorem FixedState.mono {N d : ℕ → ℕ} {v : ∀ i, Fin (N i) → ℝ} {τ H : ℕ → ℝ} {n : ℕ} {p q : ℝ}
    {P : ∀ i, Finset (Fin (N i)) → Prop} {c : ∀ i, CoinTest (N i) (v i) (P i)}
    (s : FixedState N d v H n q P c) (w : ∀ i, ScoreWin (N i) (d i) (v i) (τ i) (H i))
    (hn : 0 < n) (hsz : ∀ i, 5*(n*d i) ≤ 3*N i) (hp : 1 ≤ p) (hpq : p ≤ q) :
    FixedState N d v H n p P c := by
  obtain ⟨M,hM⟩ := s.moment
  refine ⟨s.miss,M+2*p*Real.exp 1,?_⟩
  filter_upwards [hM] with i hi
  have hx : 0 ≤ (n:ℝ)*H i := mul_nonneg (Nat.cast_nonneg _) (w i).H_nonneg
  have hc := (c i).wide_continuous (d i) n
  have pc {r : ℝ} (hr : 1 ≤ r) : Continuous fun z : ℝ => r*z^(r-1)*(c i).wide (d i) n z :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith))).mul hc
  have ec : Continuous fun z : ℝ => 2*p*Real.exp 1*Real.exp (-z) := by fun_prop
  have hE (z : ℝ) : HasDerivAt (fun z : ℝ => -Real.exp (-z)) (Real.exp (-z)) z := by
    have := ((hasDerivAt_neg z).exp).neg
    rw [mul_neg,mul_one,neg_neg] at this
    exact this
  have hI : ∫ z in (0:ℝ)..(n*H i), 2*p*Real.exp 1*Real.exp (-z) ≤ 2*p*Real.exp 1 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => hE z)
      ((by fun_prop : Continuous fun z : ℝ => Real.exp (-z)).intervalIntegrable _ _)]
    have h₁ := (Real.exp_pos (-(n*H i))).le
    have h₂ : 0 < 2*p*Real.exp 1 := by positivity
    simp only [neg_zero,Real.exp_zero]
    nlinarith
  calc _ ≤ ∫ z in (0:ℝ)..(n*H i),
        (q*z^(q-1)*(c i).wide (d i) n z+2*p*Real.exp 1*Real.exp (-z)) := by
        refine intervalIntegral.integral_mono_on hx ((pc hp).intervalIntegrable _ _)
          (((pc (hp.trans hpq)).add ec).intervalIntegrable _ _) fun z hz => ?_
        have hz' : |z| ≤ n*H i := by rw [abs_of_nonneg hz.1]; exact hz.2
        have w₀ := (c i).wide_nonneg (w i) hn (hsz i) hz'
        rcases le_total z 1 with h | h
        · have w₁ : (c i).wide (d i) n z ≤ 2 := by
            have h₁ := (c i).pass_le_one (w i) hn (hsz i) hz'
            have h₂ := (c i).pass_nonneg (w i) hn (z := -z) (by rwa [abs_neg])
            unfold CoinTest.wide; linarith
          have h₁ := Real.rpow_le_one hz.1 h (by linarith : 0 ≤ p-1)
          have h₀ := Real.rpow_nonneg hz.1 (p-1)
          have h₂ : 1 ≤ Real.exp 1*Real.exp (-z) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          have h₃ : 0 ≤ q*z^(q-1)*(c i).wide (d i) n z :=
            mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hz.1 _)) w₀
          calc p*z^(p-1)*(c i).wide (d i) n z ≤ p*1*2 := by gcongr
            _ ≤ 2*p*(Real.exp 1*Real.exp (-z)) := by nlinarith
            _ ≤ _ := by linarith
        · have h₁ := Real.rpow_le_rpow_of_exponent_le h (by linarith : p-1 ≤ q-1)
          have h₀ := Real.rpow_nonneg hz.1 (p-1)
          have h₂ : p*z^(p-1)*(c i).wide (d i) n z ≤ q*z^(q-1)*(c i).wide (d i) n z :=
            mul_le_mul_of_nonneg_right (mul_le_mul hpq h₁ h₀ (by linarith)) w₀
          have h₃ : 0 ≤ 2*p*Real.exp 1*Real.exp (-z) := by positivity
          linarith
    _ = _ := intervalIntegral.integral_add ((pc (hp.trans hpq)).intervalIntegrable _ _)
        (ec.intervalIntegrable _ _)
    _ ≤ _ := add_le_add hi hI

end
end WindowHomogeneous
