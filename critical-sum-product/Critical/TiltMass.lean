module
public import Critical.Aggregate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem complement (x : ℝ) (D : Family n) : μ x Dᶜ = 1-μ x D := by
  have h : μ x D+μ x Dᶜ = 1 := by rw [μ,μ,sum_add_sum_compl]; exact mass_univ _ _
  linarith

theorem tilt_mass (hx : x ∈ Set.Ioo (0:ℝ) 1) (y : ℝ) (D : Family n) :
    μ y D ^ 2 ≤ μ x D * exp (n*((y-x)^2/(x*(1-x)))) := by
  have a := hx.1
  have b := sub_pos.mpr hx.2
  let f := fun A : PointSet n => √(atomMass x A)
  let g := fun A : PointSet n => atomMass y A/f A
  have m (A : PointSet n) : 0 < atomMass x A := by unfold atomMass; positivity
  have l (A) : f A*g A = atomMass y A := mul_div_cancel₀ _ (sqrt_pos.mpr (m A)).ne'
  have r (A) : (f A)^2 = atomMass x A := sq_sqrt (m A).le
  have v := sum_mul_sq_le_sq_mul_sq D f g
  simp only [l,r] at v
  refine v.trans (mul_le_mul_of_nonneg_left ?_ (mass_mem hx D).1)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun A _ _ => sq_nonneg (g A))).trans ?_
  have h := prod_add (fun _ => y^2/x) (fun _ => (1-y)^2/(1-x)) (univ : PointSet n)
  simp only [prod_const,card_univ,Fintype.card_fin,card_sdiff_of_subset (subset_univ _),
    powerset_univ] at h
  have w : ∑ A, g A^2 = (y^2/x+(1-y)^2/(1-x))^n := by
    rw [h]
    apply sum_congr rfl
    intro A _
    rw [show g A = atomMass y A/f A from rfl,div_pow,r,atomMass,atomMass,mul_pow,
      div_pow,div_pow,pow_right_comm y,pow_right_comm (1-y),div_mul_div_comm]
  rw [w,show y^2/x+(1-y)^2/(1-x) = (y-x)^2/(x*(1-x))+1 by field_simp; ring,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity) (add_one_le_exp _)

theorem cdf_zero (n : ℕ) (x : ℝ) : cdf n x 0 = (1-x)^n := by
  have h : ball (univ : PointSet n) 0 = {∅} := by ext; simp
  simp [cdf,h,μ]

theorem cdf_two (hx : x ∈ Set.Ioo (0:ℝ) 1) (hd : 1 ≤ d) (n : ℕ) :
    1-cdf n x d ≤ ((n:ℝ)*x)^2 := by
  have g : cdf n x 1 ≤ cdf n x d := mass_mono hx (by
    intro A h; simp at h ⊢; exact h.trans hd)
  refine (sub_le_sub_left g _).trans ?_
  clear g
  induction n with
  | zero => simp [cdf,zero_mass]
  | succ n ih =>
    have h : cdf (n+1) x 1 = (1-x)*cdf n x 1+x*cdf n x 0 := by
      unfold cdf
      rw [mass_sections,show absent (ball (univ : PointSet (n+1)) 1) = ball univ 1 by
        ext; simp [liftSet],show present (ball (univ : PointSet (n+1)) 1) = ball univ 0 by
        ext; simp [withLast,liftSet]]
    rw [h,cdf_zero,Nat.cast_succ]
    have v : 1-n*x ≤ (1-x)^n := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith [hx.2] : -2 ≤ -x) n
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx.2.le),
      mul_le_mul_of_nonneg_left v hx.1.le,mul_nonneg hx.1.le (sq_nonneg (n*x)),
      mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x),sq_nonneg x]
end Critical.Obstruction
