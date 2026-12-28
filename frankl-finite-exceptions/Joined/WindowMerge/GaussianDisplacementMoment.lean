module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Joined.WindowMerge.TranslationShells

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

theorem gaussian_shell_sum (n : ℕ) (c : ℝ) (hc : 0 < c) :
    (∑ k : Fin (n+1), (1+(k.val : ℝ))^6*Real.exp (-(c/2)*((k.val : ℝ)-1)^2)) ≤
      720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2)) := by
  let q := Real.exp (-c/2)
  let L := 720*(2/c)^6*Real.exp (2*c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hp (k : Fin (n+1)) :
      (1+(k.val : ℝ))^6*Real.exp (-(c/2)*((k.val : ℝ)-1)^2) ≤ L*q^k.val := by
    let x : ℝ := k.val
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have h := Real.pow_div_factorial_le_exp ((c/2)*(1+x)) (by positivity) 6
    have he : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [he,div_le_iff₀ (by norm_num : (0:ℝ) < 720), mul_pow] at h
    have hx6 : (1+x)^6 ≤ 720*(2/c)^6*Real.exp ((c/2)*(1+x)) := by
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (2/c)^6 by positivity)
      have hf : (2/c)^6*(c/2)^6 = 1 := by
        rw [← mul_pow,show (2/c)*(c/2)=1 by field_simp,one_pow]
      rw [← mul_assoc, hf, one_mul] at hh
      nlinarith only [hh]
    change (1+x)^6*Real.exp (-(c/2)*(x-1)^2) ≤ _
    refine (mul_le_mul_of_nonneg_right hx6 (Real.exp_nonneg _)).trans ?_
    calc
      _ = (720*(2/c)^6)*Real.exp ((c/2)*(1+x)+(-(c/2)*(x-1)^2)) := by rw [Real.exp_add]; ring
      _ ≤ (720*(2/c)^6)*Real.exp (2*c+x*(-c/2)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        nlinarith only [mul_nonneg hc.le (sq_nonneg (x-2))]
      _ = _ := by
        dsimp only [L,q,x]
        rw [← Real.exp_nat_mul, Real.exp_add]
        ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hp k)
  refine hs.trans ?_
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => q^k)]
  have hgeom : (∑ k ∈ Finset.range (n+1), q^k) ≤ 1/(1-q) := by
    have hh := geom_sum_mul q (n+1)
    exact (le_div_iff₀ (sub_pos.mpr hq1)).2 (by nlinarith only [hh,pow_nonneg hq0.le (n+1)])
  exact (mul_le_mul_of_nonneg_left hgeom hL0).trans_eq (by dsimp [q,L]; ring)

/-- The shell argument in §12.4(d), with a finite bound uniform in the
number of displacement shells. No independence of the chosen
displacement and the path is required. -/
theorem gaussian_displacement_fourth {Ω : Type*} [Fintype Ω] (n : ℕ)
    (w Θ : Ω → ℝ) (D : Ω → ℝ → ℝ) (A : Fin (n+1) → Ω → ℝ)
    (C E c τ : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hw : ∀ x, 0 ≤ w x) (hΘ : ∀ x, |Θ x| ≤ n)
    (hA : ∀ (k : Fin (n+1)) x (t : ℝ), |t| ≤ (k.val : ℝ) → |D x t| ≤ A k x)
    (hP : ∀ u ≥ 0, (∑ x, if u ≤ |Θ x| then w x else 0) ≤ C*Real.exp (-c*u^2))
    (hM : ∀ k : Fin (n+1), (∑ x, w x*(A k x)^8) ≤ E*τ^4*(1+(k.val : ℝ))^12) :
    (∑ x, w x*(D x (Θ x))^4) ≤
      Real.sqrt (C*Real.exp c*E)*τ^2 *
        (720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2))) := by
  let P (k : Fin (n+1)) := C*Real.exp c*Real.exp (-c*((k.val : ℝ)-1)^2)
  let V (k : Fin (n+1)) := E*τ^4*(1+(k.val : ℝ))^12
  have hP' (k : Fin (n+1)) : (∑ x, if (k.val : ℝ)-1 ≤ |Θ x| then w x else 0) ≤ P k := by
    by_cases hk : k.val = 0
    · have h := hP 0 le_rfl
      simp only [abs_nonneg,ite_true,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,Real.exp_zero,mul_one] at h
      simp only [P,hk,Nat.cast_zero,zero_sub,neg_one_sq,mul_one,neg_mul,neg_neg]
      have he : C*Real.exp c*Real.exp (-c) = C := by rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      rw [he]
      exact (Finset.sum_le_sum fun x _ => by split <;> simp [hw x]).trans h
    · have hk' : 0 ≤ (k.val : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk))
      refine (hP _ hk').trans ?_
      dsimp [P]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      exact le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp_iff.mpr hc.le)
  refine (random_displacement_shell_moment n w Θ D A P V hw hΘ hA hP' hM).trans ?_
  have he (k : Fin (n+1)) :
      Real.sqrt (P k*V k) = Real.sqrt (C*Real.exp c*E)*τ^2*
        ((1+(k.val : ℝ))^6*Real.exp (-(c/2)*((k.val : ℝ)-1)^2)) := by
    let x : ℝ := k.val
    have hx : 0 ≤ 1+x := by positivity
    dsimp [P,V]
    rw [show C*Real.exp c*Real.exp (-c*((k.val : ℝ)-1)^2)*
      (E*τ^4*(1+(k.val : ℝ))^12) =
        (C*Real.exp c*E)*(τ^4*((1+x)^12*Real.exp (-c*(x-1)^2))) by dsimp [x]; ring]
    rw [Real.sqrt_mul (by positivity : 0 ≤ C*Real.exp c*E),
      Real.sqrt_mul (pow_nonneg hτ 4),Real.sqrt_mul (pow_nonneg hx 12),
      show τ^4=(τ^2)^2 by ring, Real.sqrt_sq (sq_nonneg τ),
      show (1+x)^12=((1+x)^6)^2 by ring, Real.sqrt_sq (pow_nonneg hx 6), ← Real.exp_half]
    rw [show (-c*(x-1)^2)/2 = -(c/2)*(x-1)^2 by ring]
    dsimp only [x]
    ring
  simp only [he,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (gaussian_shell_sum n c hc)
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg τ))

end
end WindowMerge
