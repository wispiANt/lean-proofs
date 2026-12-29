module
public import Critical.BlockShape
public import Critical.ScaledLimit
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def coeff : ℝ := 1/(6*√π)

theorem coeff_pos : 0 < coeff := by unfold coeff; positivity
theorem coeff_lt : coeff < 1 := by
  have h : 1 ≤ √π := one_le_sqrt.mpr (by linarith [pi_gt_three])
  unfold coeff
  rw [div_lt_one (by positivity)]
  linarith

theorem third : (1:ℝ)/3 ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num

theorem coeff_eq : φ 0/σ (1/3) = 9*coeff := by
  have h := sigma_pos third
  have a := phi_pos 0
  have g := coeff_pos
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,sigma_sq third,phi_formula,coeff]
  simp only [show exp (-((0:ℝ)^2)/2) = 1 by norm_num,mul_one,inv_pow,sq_sqrt (by positivity : 0 ≤ 2*π),
    div_pow,mul_pow,sq_sqrt pi_pos.le,one_pow]
  field_simp
  ring

def lineMass (b : ℕ) (z : ℤ) (k : ℕ) :=
  μ (1/3) (cutoff (3*k+b) ((k:ℝ)+(z:ℝ)))

theorem line_limit (b : ℕ) (z : ℤ) :
    Tendsto (fun k : ℕ => √(3*k+b:ℕ)*(lineMass b z k-1/2)) atTop
      (𝓝 (coeff*(5-3*(b:ℝ)+9*z))) := by
  have l : Tendsto (fun k : ℕ => 3*k+b) atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop n).mono fun k h => by omega
  have e : Tendsto (fun k : ℕ => (((k:ℤ)+z:ℤ):ℝ)-Corr.base (1/3) 0 (3*k+b)) atTop
      (𝓝 ((z:ℝ)-b/3)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with k
    unfold Corr.base; push_cast; ring
  have y := Lattice.cap_first third l (fun k => (k:ℤ)+z) 0 _ e
  rw [zero_div,Phi_half,coeff_eq,
    show 9*coeff*(Edge.K (1/3) 0+((z:ℝ)-b/3)) = coeff*(5-3*(b:ℝ)+9*z) by
      unfold Edge.K Edge.D; ring] at y
  simpa only [Lattice.First,Int.cast_add,Int.cast_natCast,lineMass] using y

theorem line_gap (b : ℕ) (z : ℤ) (l : 5-3*(b:ℝ)+9*z ≤ -1)
    (u : 1 ≤ 5-3*(b:ℝ)+9*(z+1:ℤ)) (v : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ, coeff-η ≤ √(3*k+b:ℕ)*|cdf (3*k+b) (1/3) a-1/2| := by
  have y : coeff*(5-3*(b:ℝ)+9*z) < -(coeff-η) := by
    linarith [mul_le_mul_of_nonneg_left l coeff_pos.le]
  have w : coeff-η < coeff*(5-3*(b:ℝ)+9*(z+1:ℤ)) := by
    linarith [mul_le_mul_of_nonneg_left u coeff_pos.le]
  filter_upwards [(line_limit b z).eventually (gt_mem_nhds y),
    (line_limit b (z+1)).eventually (lt_mem_nhds w)] with k e f
  intro a
  rw [← abs_of_nonneg (sqrt_nonneg (↑(3*k+b):ℝ)),← abs_mul]
  have H := sqrt_nonneg (↑(3*k+b):ℝ)
  by_cases h : (a:ℤ) ≤ k+z
  · have p : cdf (3*k+b) (1/3) a ≤ lineMass b z k :=
      mass_mono third (cutoff_eq.symm.subset.trans (cutoff_mono _ (by exact_mod_cast h)))
    apply le_trans _ (neg_le_abs _)
    linarith only [e,mul_le_mul_of_nonneg_left (sub_le_sub p (le_refl (1/2:ℝ))) H]
  have q : lineMass b (z+1) k ≤ cdf (3*k+b) (1/3) a :=
    mass_mono third ((cutoff_mono _ (show (k:ℝ)+((z+1:ℤ):ℝ) ≤ a by
      exact_mod_cast (by omega : (k:ℤ)+(z+1) ≤ a))).trans_eq cutoff_eq)
  apply le_trans _ (le_abs_self _)
  linarith only [f,mul_le_mul_of_nonneg_left (sub_le_sub q (le_refl (1/2:ℝ))) H]

theorem third_gap (v : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, coeff-η ≤ √n*|cdf n (1/3) a-1/2| := by
  have l : Tendsto (fun n : ℕ => n/3) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (3*k)).mono fun n h => by omega
  filter_upwards [l.eventually (line_gap 0 (-1) (by norm_num) (by norm_num) v),
    l.eventually (line_gap 1 (-1) (by norm_num) (by norm_num) v),
    l.eventually (line_gap 2 0 (by norm_num) (by norm_num) v)] with n a b c
  rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h|h|h
  · rwa [show 3*(n/3)+0 = n by omega] at a
  · rwa [show 3*(n/3)+1 = n by omega] at b
  rwa [show 3*(n/3)+2 = n by omega] at c
end Critical.Obstruction
