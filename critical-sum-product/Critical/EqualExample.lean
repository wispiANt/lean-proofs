module
public import Critical.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Pair
variable {r k n t : ℕ} {ε η δ : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

def star (r t : ℕ) := fun _ : Fin r => ({univ} : Family t)

theorem star_cross (r t : ℕ) : Cross t (star r t) := by
  intro X hx
  have e (i) : X i = univ := mem_singleton.mp (hx i)
  simp [e]

theorem star_score (h : ∀ i, p i = 1-1/(r:ℝ)) (t : ℕ) :
    score p (star r t) = (1-1/(r:ℝ))^(r*t) := by
  simp [score,star,μ,h,pow_mul,mul_comm r t]

theorem star_improves (hp : Parameters p) (h : ∀ i, p i = 1-1/(r:ℝ))
    (u : (t:ℝ) < log 2/(-log (1-1/(r:ℝ)))) :
    G p < score p (star r t) ∧ G p < M p t := by
  have hr : (0:ℝ) < r := by have := hp.rows; positivity
  let i : Fin r := ⟨0,by have := hp.rows; omega⟩
  have a := hp.valid i
  rw [h] at a
  have l := neg_pos.mpr (log_neg a.1 a.2)
  have b : G p < score p (star r t) := by
    rw [star_score h,equal_sigma hp (by intro i j; rw [h,h])]
    rw [← log_lt_log_iff (by positivity) (pow_pos a.1 _),log_pow,log_pow,
      log_div (by norm_num) (by norm_num),log_one,Nat.cast_mul]
    linarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ l).mp u) hr]
  exact ⟨b,b.trans_le ((score_le_Mn hp (star_cross r t)).trans (Mn_le_M hp t t))⟩

theorem star_scale :
    Tendsto (fun r : ℕ => log 2 / (-log (1-1/(r:ℝ))) / r) atTop (𝓝 (log 2)) := by
  have e : Tendsto (fun r : ℕ => -log (1-1/(r:ℝ)) * r) atTop (𝓝 1) := by
    have a : Tendsto (fun r : ℕ => (1-1/(r:ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)).inv₀
          (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    · filter_upwards [eventually_gt_atTop 1] with r hr
      have b : (1:ℝ) < r := by exact_mod_cast hr
      have g := log_le_sub_one_of_pos (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < r)).mpr b))
      have y : 1/(r:ℝ) ≤ -log (1-1/(r:ℝ)) := by linarith
      exact (div_le_iff₀ (by linarith : (0:ℝ) < r)).mp y
    filter_upwards [eventually_gt_atTop 1] with r hr
    have b : (1:ℝ) < r := by exact_mod_cast hr
    have s : 0 < 1-1/(r:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr b)
    have g := log_le_sub_one_of_pos (inv_pos.mpr s)
    rw [log_inv] at g
    apply (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg r)).trans
    apply le_of_eq
    field_simp
    ring
  simp only [div_div]
  simpa only [div_one] using! (tendsto_const_nhds (x:=log 2)).div e one_ne_zero
end Critical.Pair
