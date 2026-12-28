module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic

@[expose] public section

open Finset Filter
open scoped Topology

namespace Window.Pairs
noncomputable section

private theorem rpow_half_derivative (n : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n (fun y : ℝ => y ^ (1/2 : ℝ)) x =
      (∏ i ∈ range n, (1/2 - (i : ℝ))) * x ^ ((1/2 : ℝ) - n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he :
        iteratedDeriv n (fun y : ℝ => y ^ (1/2 : ℝ)) =ᶠ[𝓝 x]
          fun y => (∏ i ∈ range n, (1/2 - (i : ℝ))) * y ^ ((1/2 : ℝ) - n) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih y hy
    rw [he.deriv_eq]
    rw [((Real.hasDerivAt_rpow_const (p := (1/2 : ℝ) - n) (Or.inl hx.ne')).const_mul
      (∏ i ∈ range n, (1/2 - (i : ℝ)))).deriv]
    rw [prod_range_succ, Nat.cast_succ]
    rw [← mul_assoc, show (1/2 : ℝ) - ↑n - 1 = 1/2 - (↑n + 1) by ring]

private theorem sqrt_derivative_at_le (n N : ℕ) (hn : n ≤ N) (x B : ℝ)
    (hx : 1 ≤ x) (hB : Real.sqrt x ≤ B) :
    ‖iteratedFDeriv ℝ n Real.sqrt x‖ ≤ N.factorial * B := by
  have hp : 0 < x := by linarith
  have hb₀ : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hb : 1 ≤ B := hb₀.trans hB
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, show Real.sqrt = fun x : ℝ => x ^ (1/2 : ℝ) by
    funext x; exact Real.sqrt_eq_rpow x, rpow_half_derivative n x hp, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  have hprod : |∏ i ∈ range n, ((1/2 : ℝ) - i)| ≤ (n.factorial : ℝ) := by
    rw [abs_prod, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro i hi; positivity
    · intro i hi
      rw [Nat.cast_add, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) i]⟩
  have hpw : x ^ ((1/2 : ℝ)-n) ≤ B := by
    rw [Real.sqrt_eq_rpow] at hB
    exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans hB
  have hfac : (n.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hn
  exact mul_le_mul (hprod.trans hfac) hpw (Real.rpow_nonneg hp.le _) (by positivity)

/-- A polynomial bound for all amplitude derivatives used in the
contrast construction, for (A(t)=C\sqrt{1+t^2}). -/
theorem contrast_amplitude_derivative_bound (C t : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun x : ℝ => C * Real.sqrt (1+x^2)) t‖ ≤
      C * (n.factorial : ℝ)^2 * (1+|t|) * (3*(1+|t|))^n := by
  let f (x : ℝ) := 1+x^2
  let B := 1+|t|
  let D := 3*B
  have hD₁ : 1 ≤ D := by dsimp [D,B]; linarith [abs_nonneg t]
  have hf : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have ht : f t ∈ Set.Ioi (0 : ℝ) := by change (0:ℝ) < 1+t^2; positivity
  have hg : ContDiffOn ℝ ⊤ Real.sqrt (Set.Ioi 0) :=
    contDiffOn_id.sqrt (fun x hx => (Set.mem_Ioi.mp hx).ne')
  have hu := uniqueDiffOn_Ioi (0:ℝ)
  have hbound : ‖iteratedFDeriv ℝ n (Real.sqrt ∘ f) t‖ ≤
      n.factorial * (n.factorial * B) * D^n := by
    have hr : Set.range f ⊆ Set.Ioi (0:ℝ) := by
      rintro _ ⟨x,rfl⟩
      change (0:ℝ) < 1+x^2
      positivity
    apply norm_iteratedFDeriv_comp_le' hr hu hg hf (by simp) t
    · intro i hi
      have hc : ContDiffAt ℝ i Real.sqrt (f t) := contDiffAt_id.sqrt (Set.mem_Ioi.mp ht).ne'
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hu hc ht]
      apply sqrt_derivative_at_le i n hi (f t) B
      · dsimp [f]; linarith [sq_nonneg t]
      · apply (Real.sqrt_le_iff).2
        refine ⟨by dsimp [B]; positivity, ?_⟩
        dsimp [f,B]
        nlinarith [sq_abs t, abs_nonneg t]
    · intro i hi _
      have hi' : 0 < i := hi
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      change |iteratedDeriv i ((fun _ : ℝ => (1 : ℝ)) + fun x => x^2) t| ≤ _
      rw [iteratedDeriv_add (by fun_prop) (by fun_prop), iteratedDeriv_const, ite_eq_right (by omega : i ≠ 0),
        zero_add, iteratedDeriv_pow]
      refine le_trans ?_ (by simpa only [pow_one] using pow_le_pow_right₀ hD₁ hi)
      rcases Nat.eq_or_lt_of_le hi with rfl | h'
      · norm_num [D,B]; nlinarith [abs_nonneg t]
      rcases Nat.eq_or_lt_of_le (show 2 ≤ i by omega) with rfl | h'
      · norm_num [D,B]; nlinarith [abs_nonneg t]
      · rw [Nat.descFactorial_of_lt h']; simp; linarith
  let L : ℝ →L[ℝ] ℝ := C • ContinuousLinearMap.id ℝ ℝ
  change ‖iteratedFDeriv ℝ n (L ∘ (Real.sqrt ∘ f)) t‖ ≤ _
  have hL : ‖L‖ ≤ C := by
    dsimp [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    simp
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n (Real.sqrt ∘ f) t‖ :=
      L.norm_iteratedFDeriv_comp_left
        ((contDiffAt_id.sqrt (Set.mem_Ioi.mp ht).ne').comp t hf.contDiffAt) (by simp)
    _ ≤ C * (n.factorial * (n.factorial * B) * D^n) :=
      mul_le_mul hL hbound (norm_nonneg _) hC
    _ = _ := by dsimp [B,D]; ring

end
end Window.Pairs
