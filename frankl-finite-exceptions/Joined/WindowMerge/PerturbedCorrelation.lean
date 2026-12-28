module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators
namespace WindowMerge

private theorem abs_sum_mul_le (f g : Fin 3 → ℝ) :
    |∑ i, f i*g i| ≤ Real.sqrt (∑ i, (f i)^2) * Real.sqrt (∑ i, (g i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hx : 0 ≤ ∑ i, (f i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (f i)
  have hy : 0 ≤ ∑ i, (g i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg (g i)
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hx] at hh
  exact hh

private theorem sum_abs_le (f : Fin 3 → ℝ) :
    (∑ i, |f i|) ≤ Real.sqrt 3 * Real.sqrt (∑ i, (f i)^2) := by
  have hx : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  simpa [mul_comm, sq_abs, Finset.sum_const, Fintype.card_fin, abs_of_nonneg hx] using
    abs_sum_mul_le (fun i => |f i|) (fun _ => 1)

/-- Uniformly perturbing the six masses to within 1/200 preserves the
one-coordinate correlation bound 3/5 for tests centered at their own marginals. -/
theorem triple_perturbed_correlation (w : Fin 3 → Fin 3 → ℝ)
    (f g : Fin 3 → ℝ)
    (hw : ∀ i j, i ≠ j → |w i j - 1/6| ≤ 1/200)
    (hf : ∑ i, (∑ j ∈ Finset.univ.erase i, w i j) * f i = 0)
    (hg : ∑ j, (∑ i ∈ Finset.univ.erase j, w i j) * g j = 0) :
    |∑ i, ∑ j ∈ Finset.univ.erase i, w i j * f i * g j| ≤
      (3/5) *
        Real.sqrt (∑ i, (∑ j ∈ Finset.univ.erase i, w i j) * (f i)^2) *
        Real.sqrt (∑ j, (∑ i ∈ Finset.univ.erase j, w i j) * (g j)^2) := by
  classical
  let u : Fin 3 → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, w i j
  let v : Fin 3 → ℝ := fun j => ∑ i ∈ Finset.univ.erase j, w i j
  let F := Real.sqrt (∑ i, (f i)^2)
  let G := Real.sqrt (∑ i, (g i)^2)
  have F0 : 0 ≤ F := Real.sqrt_nonneg _
  have G0 : 0 ≤ G := Real.sqrt_nonneg _
  have huv (q : Fin 3 → Fin 3 → ℝ)
      (hq : ∀ i j, i ≠ j → |q i j - 1/6| ≤ 1/200) (i : Fin 3) :
      |(∑ j ∈ Finset.univ.erase i, q i j) - 1/3| ≤ 1/100 := by
    have hc : (Finset.univ.erase i).card = 2 := by simp [Finset.card_erase_of_mem]
    calc
      _ = |∑ j ∈ Finset.univ.erase i, (q i j - 1/6)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hc]
        norm_num
      _ ≤ ∑ j ∈ Finset.univ.erase i, |q i j - 1/6| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.univ.erase i, (1/200 : ℝ) :=
        Finset.sum_le_sum fun j hj => hq i j (Finset.mem_erase.mp hj).1.symm
      _ = _ := by rw [Finset.sum_const, hc]; norm_num
  have hu (i : Fin 3) : |u i - 1/3| ≤ 1/100 := huv w hw i
  have hv (i : Fin 3) : |v i - 1/3| ≤ 1/100 :=
    huv (fun i j => w j i) (fun i j hij => hw j i hij.symm) i
  have hcenter (p x : Fin 3 → ℝ) (hp : ∀ i, |p i - 1/3| ≤ 1/100)
      (hx : ∑ i, p i*x i = 0) :
      |∑ i, x i| ≤ (3/100) * (Real.sqrt 3 * Real.sqrt (∑ i, (x i)^2)) := by
    have hsum : (∑ i, x i) = ∑ i, (1-3*p i)*x i := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hx,
        mul_zero, sub_zero]
    calc
      _ = |∑ i, (1-3*p i)*x i| := congrArg abs hsum
      _ ≤ ∑ i, |(1-3*p i)*x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (3/100)*|x i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, show 1-3*p i = -3*(p i-1/3) by ring, abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        norm_num
        linarith [hp i]
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact sum_abs_le x
  have hprod : |(∑ i, f i)*(∑ i, g i)| ≤ (27/10000)*(F*G) := by
    rw [abs_mul]
    calc
      _ ≤ ((3/100)*(Real.sqrt 3*F))*((3/100)*(Real.sqrt 3*G)) :=
        mul_le_mul (hcenter u f hu hf) (hcenter v g hv hg) (abs_nonneg _) (by positivity)
      _ = _ := by
        have h₃ : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        ring_nf
        nlinarith only [congrArg (fun y : ℝ => y*F*G) h₃]
  let U : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, (1/6 : ℝ)*f i*g j
  let E : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, (w i j-1/6)*f i*g j
  have hsplit : (∑ i, ∑ j ∈ Finset.univ.erase i, w i j*f i*g j) = U+E := by
    unfold U E
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hexpand : U = (1/6)*((∑ i, f i)*(∑ j, g j) - ∑ i, f i*g i) := by
    have he (i : Fin 3) : (∑ j ∈ Finset.univ.erase i, g j) = (∑ j, g j) - g i := by
      rw [← Finset.sum_erase_add Finset.univ g (Finset.mem_univ i), add_sub_cancel_right]
    unfold U
    simp only [← Finset.mul_sum, he, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    congr 1
    exact Finset.sum_comm
  have hU : |U| ≤ (1/6)*((27/10000)*(F*G)+F*G) := by
    rw [hexpand, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
    gcongr
    exact (abs_sub _ _).trans (add_le_add hprod (abs_sum_mul_le f g))
  have hE : |E| ≤ (3/200)*(F*G) := by
    calc
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, |(w i j-1/6)*f i*g j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, (1/200)*|f i| * |g j| := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) (fun j _ _ => by positivity))
        intro j hj
        simp only [abs_mul]
        gcongr
        exact hw i j (Finset.mem_erase.mp hj).1.symm
      _ = (1/200)*((∑ i, |f i|)*(∑ j, |g j|)) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ ≤ (1/200)*((Real.sqrt 3*F)*(Real.sqrt 3*G)) := by
        gcongr <;> exact sum_abs_le _
      _ = _ := by
        have h₃ : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        ring_nf
        nlinarith only [congrArg (fun y : ℝ => y*F*G) h₃]
  have hnorm (p x : Fin 3 → ℝ) (hp : ∀ i, |p i-1/3| ≤ 1/100) :
      Real.sqrt (1/3-1/100) * Real.sqrt (∑ i, (x i)^2) ≤
        Real.sqrt (∑ i, p i*(x i)^2) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/3-1/100), Finset.mul_sum]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hp i)).1]) (sq_nonneg _)
  rw [hsplit]
  calc
    _ ≤ |U|+|E| := abs_add_le _ _
    _ ≤ (1/6)*((27/10000)*(F*G)+F*G)+(3/200)*(F*G) := add_le_add hU hE
    _ ≤ (3/5)*((1/3-1/100)*(F*G)) := by nlinarith [mul_nonneg F0 G0]
    _ = (3/5)*((Real.sqrt (1/3-1/100)*F)*(Real.sqrt (1/3-1/100)*G)) := by
      rw [show (Real.sqrt (1/3-1/100 : ℝ)*F)*(Real.sqrt (1/3-1/100 : ℝ)*G) =
        (Real.sqrt (1/3-1/100 : ℝ)*Real.sqrt (1/3-1/100 : ℝ))*(F*G) by ring,
        Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/3-1/100)]
    _ ≤ _ := by
      change _ ≤ (3/5)*Real.sqrt (∑ i, u i*(f i)^2)*Real.sqrt (∑ i, v i*(g i)^2)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul (hnorm u f hu) (hnorm v g hv) (by positivity) (Real.sqrt_nonneg _))
        (show (0 : ℝ) ≤ 3/5 by norm_num)

end WindowMerge
