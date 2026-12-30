module
public import SignBounds.TailRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The tail-cell spectral estimate (A). Complete a square on each antipodal
pair. The affine bound majorizes all three occupancy counts 0, 1 and 2. -/
@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n : ℕ}

def nz (x : ℝ) : ℝ := if x = 0 then 0 else 1

def avg (g : Cube n → ℝ) : ℝ := (∑ x, g x) / Fintype.card (Cube n)

theorem avg_add (g h : Cube n → ℝ) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp [avg, sum_add_distrib, add_div]

theorem avg_sub (g h : Cube n → ℝ) :
    avg (fun x => g x - h x) = avg g - avg h := by
  simp [avg, sum_sub_distrib, sub_div]

theorem avg_smul (a : ℝ) (g : Cube n → ℝ) :
    avg (fun x => a * g x) = a * avg g := by
  simp [avg, ← mul_sum, mul_div_assoc]

theorem avg_const (a : ℝ) : avg (n := n) (fun _ => a) = a := by
  simp [avg]

theorem support_le (g : Cube n → ℝ) : avg (fun x => nz (g x)) ≤ 1 := by
  rw [← avg_const (n := n) 1]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  unfold nz
  split <;> norm_num

theorem cs_support (g : Cube n → ℝ) :
    (avg g)^2 ≤ avg (fun x => nz (g x))*avg (fun x => g x^2) := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun x => nz (g x)) g
  have hm (t : ℝ) : nz t * t = t := by
    by_cases h : t = 0 <;> simp [nz,h]
  have hs (t : ℝ) : nz t^2 = nz t := by
    by_cases h : t = 0 <;> simp [nz,h]
  simp_rw [hm,hs] at cs
  unfold avg
  rw [div_pow, div_mul_div_comm, sq (Fintype.card (Cube n) : ℝ)]
  exact div_le_div_of_nonneg_right cs (by positivity)

def cost (l z x y : ℝ) : ℝ :=
  (3/2-l)*x^2 + 1/2*(x*y) - 2*z*x +
    z^2*((1-nz x)*(3/2-l)⁻¹ + (2*nz x-1)*(2-l)⁻¹)

theorem complete {a : ℝ} (ha : 0 < a) (z x : ℝ) :
    0 ≤ a*x^2 - 2*z*x + z^2*a⁻¹ := by
  apply nonneg_of_mul_nonneg_left _ ha
  rw [add_mul, mul_assoc (z^2), inv_mul_cancel₀ ha.ne']
  nlinarith [sq_nonneg (a*x-z)]

theorem pair_cost {l : ℝ} (hl : l ≤ 1/2) (z x y : ℝ) :
    0 ≤ cost l z x y + cost l z y x := by
  have h1 : 0 < 3/2-l := by linarith
  have h2 : 0 < 2-l := by linarith
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · have h := inv_anti₀ h1 (show 3/2-l ≤ 2-l by linarith)
    simp only [cost, nz, hx, hy, ite_true]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z)]
  · simp only [cost, nz, hx, hy, ite_true, ite_false]
    linarith only [complete h1 z y]
  · simp only [cost, nz, hx, hy, ite_true, ite_false]
    linarith only [complete h1 z x]
  · simp only [cost, nz, hx, hy, ite_false]
    linarith only [complete h2 z ((x+y)/2),
      mul_nonneg (show 0 ≤ 1-l by linarith) (sq_nonneg (x-y))]

theorem avg_cost {l : ℝ} (hl : l ≤ 1/2) (z : ℝ) (g : Cube n → ℝ) :
    0 ≤ avg (fun x => cost l z (g x) (g (anti x))) := by
  apply div_nonneg _ (by positivity)
  have hh := sum_nonneg (s := univ) fun x _ => pair_cost hl z (g x) (g (anti x))
  rw [sum_add_distrib] at hh
  have h := anti_sum (fun x => cost l z (g x) (g (anti x)))
  simp only [show ∀ x : Cube n, anti (anti x) = x by intro x; funext i; simp [anti]] at h
  linarith

theorem dual_mass (g : Cube n → ℝ)
    (hq : 1/2 ≤ avg (fun x => nz (g x))) :
    2*(avg g)^2 ≤ (3/2-rate (avg (fun x => nz (g x))))*avg (fun x => g x^2) +
      1/2*avg (fun x => g x*g (anti x)) := by
  have h0 := (rate_root hq (support_le g)).2.1
  have h := avg_cost h0 (2*avg g) g
  have he := dual_eq hq (support_le g)
  simp only [div_eq_mul_inv] at he
  simp only [cost, show ∀ x y : ℝ, x*y⁻¹ = y⁻¹*x by intros; ring, avg_add,
    avg_sub, avg_smul, avg_const] at h
  linarith only [h, congrArg (fun t => t*(avg g)^2) he]

theorem tail_energy (g : Cube n → ℝ) (hg : ∀ x, 0 ≤ g x) :
    rate (avg (fun x => nz (g x))) * avg (fun x => g x^2) ≤
    ∑ i, avg (fun x => diff i g x^2) := by
  refine le_trans ?_ (spectral g)
  change _ ≤ 3/2 * avg (fun x => g x^2) + 1/2 * avg (fun x => g x*g (anti x)) - 2*(avg g)^2
  rcases le_total (avg (fun x => nz (g x))) (1/2) with h|h
  · have ha : 0 ≤ avg (fun x => g x*g (anti x)) :=
      div_nonneg (sum_nonneg fun x _ => mul_nonneg (hg x) (hg _)) (by positivity)
    simp only [rate, h, ite_true]
    linarith only [ha,cs_support g]
  · linarith only [dual_mass g h]

end QuadraticSigns.Tail
