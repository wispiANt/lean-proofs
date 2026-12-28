module

public import FixedProof.Corner.Defs
public import FixedProof.Corner.CalcPsi

@[expose] public section

/-! Logarithmic derivatives of the binomial coefficient with real lower entry and of the layer weight. -/
open Finset
namespace Corner

theorem hasDerivAt_Gamma' {x : ℝ} (hx : 0 < x) : HasDerivAt Real.Gamma (Real.Gamma x * psi x) x := by
  have h1 : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma fun m => by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2 := h1.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'
  have h3 := h2.unique (hasDerivAt_logGamma hx)
  have h0 := (Real.Gamma_pos_of_pos hx).ne'
  refine h1.hasDerivAt.congr_deriv ?_
  rw [← h3]; field_simp

theorem gb_pos {N : ℕ} {x : ℝ} (h1 : 0 < x + 1) (h2 : 0 < (N : ℝ) - x + 1) : 0 < gb N x :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2))

theorem dgb {N : ℕ} {x : ℝ} (h1 : 0 < x + 1) (h2 : 0 < (N : ℝ) - x + 1) :
    HasDerivAt (gb N) (gb N x * (psi (N - x + 1) - psi (x + 1))) x := by
  have a : HasDerivAt (fun x : ℝ => Real.Gamma (x + 1)) (Real.Gamma (x + 1) * psi (x + 1)) x := by
    simpa using (hasDerivAt_Gamma' h1).comp_add_const x 1
  have b : HasDerivAt (fun x : ℝ => Real.Gamma (N - x + 1)) (-(Real.Gamma (N - x + 1) * psi (N - x + 1))) x := by
    have i : HasDerivAt (fun x : ℝ => (N : ℝ) - x + 1) (-1) x := ((hasDerivAt_id x).const_sub _).add_const _
    simpa [Function.comp_def] using (hasDerivAt_Gamma' h2).comp x i
  have g1 := (Real.Gamma_pos_of_pos h1).ne'
  have g2 := (Real.Gamma_pos_of_pos h2).ne'
  refine ((hasDerivAt_const x (Real.Gamma (N + 1))).fun_div (a.fun_mul b) (mul_ne_zero g1 g2)).congr_deriv ?_
  rw [gb]; field_simp; ring

section
variable (M N : ℕ) (D y : ℝ)
noncomputable def f0 : ℝ := psi (M - y + 1) - psi (y + 1) + (psi (D - y + 1) - psi (N - D + y + 1))
noncomputable def f1 : ℝ := -(Sk 2 (y + 1) + Sk 2 (M - y + 1) + Sk 2 (D - y + 1) + Sk 2 (N - D + y + 1))
noncomputable def f2 : ℝ := 2 * (Sk 3 (y + 1) - Sk 3 (M - y + 1) - Sk 3 (D - y + 1) + Sk 3 (N - D + y + 1))
noncomputable def f3 : ℝ := -(6 * (Sk 4 (y + 1) + Sk 4 (M - y + 1) + Sk 4 (D - y + 1) + Sk 4 (N - D + y + 1)))
/-- all four Gamma arguments are positive -/
def Pp : Prop := 0 < y + 1 ∧ 0 < (M:ℝ) - y + 1 ∧ 0 < D - y + 1 ∧ 0 < N - D + y + 1
end

theorem dsub {f : ℝ → ℝ} {f' c y : ℝ} (h : HasDerivAt f f' (c - y + 1)) : HasDerivAt (fun y => f (c - y + 1)) (-f') y := by
  have i : HasDerivAt (fun x : ℝ => c - x + 1) (-1) y := ((hasDerivAt_id y).const_sub _).add_const _
  simpa [Function.comp_def] using h.comp y i
theorem dadd {f : ℝ → ℝ} {f' c y : ℝ} (h : HasDerivAt f f' (c + y + 1)) : HasDerivAt (fun y => f (c + y + 1)) f' y := by
  have i : HasDerivAt (fun x : ℝ => c + x + 1) 1 y := ((hasDerivAt_id y).const_add _).add_const _
  simpa [Function.comp_def] using h.comp y i
theorem dadd0 {f : ℝ → ℝ} {f' y : ℝ} (h : HasDerivAt f f' (y + 1)) : HasDerivAt (fun y => f (y + 1)) f' y := by
  simpa using h.comp_add_const y 1

theorem dWgb {M N : ℕ} {D y : ℝ} (h : Pp M N D y) : 0 < gb M y * gb N (D - y) ∧
    HasDerivAt (fun y => gb M y * gb N (D - y)) (f0 M N D y * (gb M y * gb N (D - y))) y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h4' : 0 < (N:ℝ) - (D - y) + 1 := by linarith
  refine ⟨mul_pos (gb_pos h1 h2) (gb_pos h3 h4'), ?_⟩
  have i : HasDerivAt (fun x : ℝ => D - x) (-1) y := (hasDerivAt_id y).const_sub _
  have a := (dgb h3 h4').comp y i
  have e : (N:ℝ) - (D - y) + 1 = N - D + y + 1 := by ring
  rw [e] at a
  refine ((dgb h1 h2).fun_mul a).congr_deriv ?_
  rw [f0]; simp only [Function.comp]; ring

theorem df0 {M N : ℕ} {D y : ℝ} (h : Pp M N D y) : HasDerivAt (f0 M N D) (f1 M N D y) y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (((dsub (hasDerivAt_psi h2)).fun_sub (dadd0 (hasDerivAt_psi h1))).fun_add
    ((dsub (hasDerivAt_psi h3)).fun_sub (dadd (hasDerivAt_psi h4)))).congr_deriv ?_
  rw [f1]; ring

theorem df1 {M N : ℕ} {D y : ℝ} (h : Pp M N D y) : HasDerivAt (f1 M N D) (f2 M N D y) y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ((((dadd0 (hasDerivAt_Sk le_rfl h1)).fun_add (dsub (hasDerivAt_Sk le_rfl h2))).fun_add
    (dsub (hasDerivAt_Sk le_rfl h3))).fun_add (dadd (hasDerivAt_Sk le_rfl h4))).fun_neg.congr_deriv ?_
  rw [f2]; norm_num; ring

theorem df2 {M N : ℕ} {D y : ℝ} (h : Pp M N D y) : HasDerivAt (f2 M N D) (f3 M N D y) y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ((((dadd0 (hasDerivAt_Sk (by norm_num) h1)).fun_sub (dsub (hasDerivAt_Sk (by norm_num) h2))).fun_sub
    (dsub (hasDerivAt_Sk (by norm_num) h3))).fun_add (dadd (hasDerivAt_Sk (by norm_num) h4))).const_mul 2 |>.congr_deriv ?_
  rw [f3]; norm_num; ring

/-! ### Bounds in terms of the proportions `a = (y + 1) / (M + 2)`, `b = (D - y + 1) / (N + 2)` -/

theorem log_near {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [sum_range_one, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  have h2 : x ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg x]
  refine le_trans (le_of_eq ?_) (h.trans h2)
  congr 1; ring

theorem inv_near {c a q : ℝ} (hc : 0 < c) (hq : c ≤ q) (ha : c ≤ a) : |1 / a - 1 / q| ≤ |a - q| / c ^ 2 := by
  have a0 : 0 < a := by linarith
  have q0 : 0 < q := by linarith
  have e : 1 / a - 1 / q = -(a - q) / (a * q) := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (mul_pos a0 q0)]
  gcongr; nlinarith

/-- the logit near `q` -/
theorem logit_near {c a q : ℝ} (hc : 0 < c) (hq : c ≤ q) (hq1 : c ≤ 1 - q) (ha : |a - q| ≤ c / 2) :
    |Real.log (a / (1 - a)) - Real.log (q / (1 - q)) - (a - q) / (q * (1 - q))| ≤ 4 / c ^ 2 * (a - q) ^ 2 := by
  have q0 : 0 < q := by linarith
  have q1 : 0 < 1 - q := by linarith
  have ha' := abs_le.1 ha
  have a0 : 0 < a := by linarith
  have a1 : 0 < 1 - a := by linarith
  have key : ∀ p x : ℝ, c ≤ p → |x| ≤ c / 2 → |Real.log ((p + x) / p) - x / p| ≤ 2 / c ^ 2 * x ^ 2 := by
    intro p x hp hx
    have p0 : 0 < p := by linarith
    have e : (p + x) / p = 1 + x / p := by field_simp
    have h1 : |x / p| ≤ 1 / 2 := by rw [abs_div, abs_of_pos p0, div_le_iff₀ p0]; linarith
    rw [e]; refine (log_near h1).trans ?_
    rw [div_pow]
    calc 2 * (x ^ 2 / p ^ 2) ≤ 2 * (x ^ 2 / c ^ 2) := by gcongr
      _ = _ := by ring
  have k1 := key q (a - q) hq ha
  have k2 := key (1 - q) (-(a - q)) hq1 (by rwa [abs_neg])
  rw [add_sub_cancel, Real.log_div a0.ne' q0.ne'] at k1
  have e : 1 - q + -(a - q) = 1 - a := by ring
  rw [e, Real.log_div a1.ne' q1.ne', neg_sq] at k2
  rw [Real.log_div a0.ne' a1.ne', Real.log_div q0.ne' q1.ne']
  have e2 : (a - q) / (q * (1 - q)) = (a - q) / q - -(a - q) / (1 - q) := by field_simp; ring
  rw [e2]
  calc _ = |(Real.log a - Real.log q - (a - q) / q) - (Real.log (1 - a) - Real.log (1 - q) - -(a - q) / (1 - q))| := by
        congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ 2 / c ^ 2 * (a - q) ^ 2 + 2 / c ^ 2 * (a - q) ^ 2 := add_le_add k1 k2
    _ = _ := by ring

theorem psi_log {x : ℝ} (hx : 0 < x) : |psi x - Real.log x| ≤ 1 / x := by
  have := psi_le_log hx; have := log_le_psi hx; have : 0 < 1 / x := by positivity
  rw [abs_le]; constructor <;> linarith

end Corner
