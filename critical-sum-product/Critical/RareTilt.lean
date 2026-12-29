module
public import Critical.TiltMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

variable {K δ : ℝ}

def delta (K ε : ℝ) (n : ℕ) := K*√ε/√n

theorem delta_props (w : 0 < K) (e : 0 < ε) (m : 1 ≤ n) :
    0 < delta K ε n ∧ delta K ε n ≤ K*√ε ∧
    delta K ε n*√n = K*√ε ∧ n*(delta K ε n)^2 = K^2*ε := by
  have t : (1:ℝ) ≤ n := by exact_mod_cast m
  have l : 0 < (n:ℝ) := by linarith
  unfold delta
  refine ⟨by positivity,div_le_self (by positivity) (one_le_sqrt.mpr t),
    div_mul_cancel₀ _ (by positivity),?_⟩
  rw [div_pow,sq_sqrt l.le,mul_pow,sq_sqrt e.le]
  field_simp

theorem rare_small (w : 0 < K) (e : 0 < ε) (m : 1 ≤ n) (h : 1 ≤ d)
    (v : ε+delta K ε n < 1) :
    1-cdf n (ε+delta K ε n) d ≤ (2+2*K^2)*(n*ε) := by
  obtain ⟨a,_,_,b⟩ := delta_props w e m
  have z : ε+delta K ε n ∈ Set.Ioo (0:ℝ) 1 := ⟨by positivity,v⟩
  by_cases t : n*ε ≤ 1
  · refine (cdf_two z h n).trans ?_
    have q : 0 ≤ (n:ℝ)*ε := by positivity
    linarith only [sq_nonneg (n*ε-n*delta K ε n),mul_le_of_le_one_right q t,
      congrArg (fun x : ℝ => n*x) b]
  have f : 0 ≤ cdf n (ε+delta K ε n) d := (mass_mem z _).1
  nlinarith [mul_nonneg (sq_nonneg K) (show 0 ≤ (n:ℝ)*ε by positivity)]

theorem rare_tilt (w : 0 < K) (u : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {n d : ℕ} {ε : ℝ}, 0 < ε → ε ≤ 1/2 → 1 ≤ n → 1 ≤ d →
      ε+delta K ε n < 1 → 1-cdf n ε d ≤ ρ →
      1-cdf n (ε+delta K ε n) d ≤ 1/2 ∧
      (ε+delta K ε n)*(1-cdf n (ε+delta K ε n) d) ≤ t*ε := by
  let C := K^2*(2+2*K^2)
  have c : 0 < C := by unfold C; positivity
  let b := min (1/2) (min (t/2) ((t/2)^2/C))
  have l : 0 < b := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨b^2/exp (2*K^2),by positivity,?_⟩
  intro n d ε e y m h v g
  let D := 1-cdf n (ε+delta K ε n) d
  obtain ⟨a,_,_,j⟩ := delta_props w e m
  have z : 0 ≤ D := sub_nonneg.mpr (mass_mem
    (show ε+delta K ε n ∈ Set.Ioo (0:ℝ) 1 from ⟨by positivity,v⟩) _).2
  have q : D ≤ b := by
    apply le_of_sq_le_sq _ l.le
    have o := tilt_mass (show ε ∈ Set.Ioo (0:ℝ) 1 from ⟨e,by linarith⟩)
      (ε+delta K ε n) (ball (univ : PointSet n) d)ᶜ
    rw [complement,complement,add_sub_cancel_left] at o
    have r : n*(delta K ε n ^ 2/(ε*(1-ε))) ≤ 2*K^2 := by
      rw [← mul_div_assoc,j,div_le_iff₀ (mul_pos e (by linarith))]
      linarith only [mul_le_mul_of_nonneg_left y (show 0 ≤ K^2*ε by positivity)]
    exact o.trans ((mul_le_mul g (exp_le_exp.mpr r) (exp_pos _).le (by positivity)).trans_eq
      (div_mul_cancel₀ _ (exp_pos _).ne'))
  have b₁ := q.trans (min_le_left _ _)
  have b₂ := q.trans (min_le_right _ _)
  refine ⟨b₁,?_⟩
  have B : C*D ≤ (t/2)^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ c).mp (b₂.trans (min_le_right _ _))
  have L : delta K ε n ^ 2 * D ≤ C*ε^2 := by
    have s := mul_le_mul_of_nonneg_left (rare_small w e m h v) (sq_nonneg (delta K ε n))
    unfold D C
    linarith only [s,congrArg (fun x => (2+2*K^2)*x*ε) j]
  have Y : delta K ε n * D ≤ t/2*ε := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right L z,mul_le_mul_of_nonneg_right B (sq_nonneg ε)]
  change _ * D ≤ _
  linarith only [Y,mul_le_mul_of_nonneg_left (b₂.trans (min_le_left _ _)) e.le]
end Critical.Obstruction
