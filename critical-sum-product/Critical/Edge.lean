module
public import Critical.EdgeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory ProbabilityTheory
namespace Critical.Edge
variable {q h u z x y j B : ℝ} {n : ℕ}

theorem central (hq : q ∈ Set.Ioo (0:ℝ) 1) (hn : 0 < n) (l : |z| < σ q * √n) :
    Scale n (n*q+σ q*√n*z) q (1/(σ q*√n)) z := by
  have a := sigma_pos hq
  have b : (0:ℝ) < n := by exact_mod_cast hn
  have c : (σ q * √n)^2 = n*(q*(1-q)) := by
    rw [mul_pow,sq_sqrt b.le,sigma_sq hq,mul_comm]
  have d := mul_lt_mul_of_pos_left (abs_lt.mp l).1 (mul_pos a (sqrt_pos.mpr b))
  have e := mul_lt_mul_of_pos_left (abs_lt.mp l).2 (mul_pos a (sqrt_pos.mpr b))
  refine ⟨hq,?_,?_,?_,?_⟩
  · linarith only [d,c,mul_nonneg b.le (sq_nonneg q)]
  · linarith only [e,c,mul_nonneg b.le (sq_nonneg (1-q))]
  · rw [div_pow,one_pow]
    unfold V
    field_simp
    linarith
  rw [add_sub_cancel_left,one_div,inv_mul_cancel_left₀ (by positivity)]

/-- Lemma 8, uniform even as the bias varies with standard deviation bounded below. -/
theorem edge_uniform (B : ℝ) {ρ : ℝ} (a : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q ∈ Set.Ioo (0:ℝ) 1, ρ ≤ σ q →
      ∀ z : ℝ, |z| ≤ B →
      |F n q (n*q+σ q*√n*z) - (Φ z + φ z/(σ q*√n)*K q z)| ≤ C/n := by
  obtain ⟨C,ε,c,d,w⟩ := uniform_scaled B (sq_pos_of_pos a)
  have t : Tendsto (fun n : ℕ => ρ*√n) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop a
  refine ⟨C/ρ^2,by positivity,?_⟩
  filter_upwards [t.eventually (eventually_gt_atTop B),t.eventually (eventually_gt_atTop (1/ε)),
    eventually_gt_atTop 0] with n bn en hn
  intro q hq l z hz
  have f := sigma_pos hq
  have m : ρ*√n ≤ σ q*√n := mul_le_mul_of_nonneg_right l (sqrt_nonneg _)
  have u := central hq hn (hz.trans_lt (bn.trans_le m))
  have s : ρ^2 ≤ V q := by
    rw [V,← sigma_sq hq]
    exact pow_le_pow_left₀ a.le l _
  have e : 1/(σ q*√n) ≤ ε := (div_le_iff₀ (by positivity)).mpr (by
    linarith only [(div_lt_iff₀ d).mp (en.trans_le m)])
  have g := w u s (by positivity) e hz
  rw [target,show 1/(σ q*√n)*φ z = φ z/(σ q*√n) by ring] at g
  refine g.trans ?_
  rw [div_pow,one_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),mul_one_div,show C/ρ^2/n=C/(ρ^2*n) by ring]
  exact div_le_div₀ c.le le_rfl (by positivity) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ a.le l 2) (Nat.cast_nonneg _))

theorem edge (hq : q ∈ Set.Ioo (0:ℝ) 1) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |z| ≤ B →
      |F n q (n*q+σ q*√n*z) - (Φ z + φ z/(σ q*√n)*K q z)| ≤ C/n := by
  obtain ⟨C,c,w⟩ := edge_uniform B (sigma_pos hq)
  exact ⟨C,c,w.mono fun _ h => h q hq le_rfl⟩
end Critical.Edge
