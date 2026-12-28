module

public import FixedProof.Compose.Sep
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Smooth weights of the score vector of the rows: all derivatives up to a given order decay like `1 / (1 + ‖x‖²)`. -/
open MeasureTheory

namespace Last.Comp
variable {ι : Type*} [Fintype ι]

/-- `n` derivatives, each at most `C / (1 + ‖x‖²)` in every direction of norm at most one -/
def Wt : ℕ → ((ι → ℝ) → ℝ) → ℝ → Prop
  | 0, H, C => ∀ x, |H x| ≤ C / (1 + ‖x‖ ^ 2)
  | n + 1, H, C => (∀ x, |H x| ≤ C / (1 + ‖x‖ ^ 2)) ∧ Differentiable ℝ H ∧ ∀ ν : ι → ℝ, ‖ν‖ ≤ 1 → Wt n (fun x => fderiv ℝ H x ν) C

variable {H : (ι → ℝ) → ℝ} {C : ℝ} {n : ℕ}

theorem Wt.b (h : Wt n H C) (x : ι → ℝ) : |H x| ≤ C / (1 + ‖x‖ ^ 2) := by
  cases n with
  | zero => exact h x
  | succ n => exact h.1 x

theorem Wt.C0 (h : Wt n H C) : 0 ≤ C := by
  have := (abs_nonneg _).trans (h.b 0); simpa using this

theorem Wt.le (h : Wt n H C) (x : ι → ℝ) : |H x| ≤ C :=
  (h.b x).trans (div_le_self h.C0 (by nlinarith [sq_nonneg ‖x‖]))

theorem Wt.down : ∀ {n : ℕ} {H : (ι → ℝ) → ℝ}, Wt (n + 1) H C → Wt n H C
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, h.2.1, fun ν hν => (h.2.2 ν hν).down⟩

theorem Wt.mono {C' : ℝ} (hC : C ≤ C') : ∀ {n : ℕ} {H : (ι → ℝ) → ℝ}, Wt n H C → Wt n H C'
  | 0, _, h => fun x => (h x).trans (by gcongr)
  | _ + 1, _, h => ⟨fun x => (h.1 x).trans (by gcongr), h.2.1, fun ν hν => (h.2.2 ν hν).mono hC⟩

theorem Wt.smul (c : ℝ) : ∀ {n : ℕ} {H : (ι → ℝ) → ℝ}, Wt n H C → Wt n (fun x => c * H x) (|c| * C)
  | 0, _, h => fun x => by rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)
  | _ + 1, _, h => ⟨fun x => by rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (h.1 x) (abs_nonneg _), h.2.1.const_mul c, fun ν hν => by
      have := (h.2.2 ν hν).smul c
      convert this using 2 with x
      rw [fderiv_const_mul (h.2.1 x)]; rfl⟩

/-- `n` derivatives, each at most `C` in every direction of norm at most one -/
def Bw : ℕ → ((ι → ℝ) → ℝ) → ℝ → Prop
  | 0, H, C => ∀ x, |H x| ≤ C
  | n + 1, H, C => (∀ x, |H x| ≤ C) ∧ Differentiable ℝ H ∧ ∀ ν : ι → ℝ, ‖ν‖ ≤ 1 → Bw n (fun x => fderiv ℝ H x ν) C

theorem Wt.bw : ∀ {n : ℕ} {H : (ι → ℝ) → ℝ}, Wt n H C → Bw n H C
  | 0, _, h => h.le
  | _ + 1, _, h => ⟨h.le, h.2.1, fun ν hν => (h.2.2 ν hν).bw⟩

theorem Bw.le (h : Bw n H C) (x : ι → ℝ) : |H x| ≤ C := by
  cases n with
  | zero => exact h x
  | succ n => exact h.1 x

theorem Bw.C0 (h : Bw n H C) : 0 ≤ C := (abs_nonneg _).trans (h.le 0)

theorem Bw.mono {C' : ℝ} (hC : C ≤ C') : ∀ {n : ℕ} {H : (ι → ℝ) → ℝ}, Bw n H C → Bw n H C'
  | 0, _, h => fun x => (h x).trans hC
  | _ + 1, _, h => ⟨fun x => (h.1 x).trans hC, h.2.1, fun ν hν => (h.2.2 ν hν).mono hC⟩

theorem Bw.down : ∀ {n : ℕ} {H : (ι → ℝ) → ℝ}, Bw (n + 1) H C → Bw n H C
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, h.2.1, fun ν hν => (h.2.2 ν hν).down⟩

/-- the derivative in any direction -/
theorem Bw.dle (h : Bw (n + 1) H C) (x ν : ι → ℝ) : |fderiv ℝ H x ν| ≤ C * ‖ν‖ := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  · have h0 : 0 < ‖ν‖ := norm_pos_iff.mpr hν
    have := (h.2.2 (‖ν‖⁻¹ • ν) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])).le x
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h0), inv_mul_le_iff₀ h0] at this
    linarith

theorem Bw.lip (h : Bw (n + 1) H C) (x y : ι → ℝ) : |H y - H x| ≤ C * ‖y - x‖ := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := H) (C := C) (s := Set.univ) (x := x) (y := y) (fun z _ => h.2.1 z)
    (fun z _ => ContinuousLinearMap.opNorm_le_bound _ h.C0 fun ν => by rw [Real.norm_eq_abs]; exact h.dle z ν) convex_univ trivial trivial
  simpa [Real.norm_eq_abs] using this

theorem line (hd : Differentiable ℝ H) (x ν : ι → ℝ) (s : ℝ) : HasDerivAt (fun s : ℝ => H (x + s • ν)) (fderiv ℝ H (x + s • ν) ν) s := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • ν) ν s := by simpa using ((hasDerivAt_id s).smul_const ν).const_add x
  exact (hd _).hasFDerivAt.comp_hasDerivAt s h1

/-- the second-order error -/
theorem Bw.taylor (h : Bw (n + 2) H C) (x v : ι → ℝ) : |H (x + v) - H x - fderiv ℝ H x v| ≤ C * ‖v‖ ^ 2 := by
  have h1 := line h.2.1 x v
  have key : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(fun s : ℝ => H (x + s • v) - s * fderiv ℝ H x v) s - (fun s : ℝ => H (x + s • v) - s * fderiv ℝ H x v) 0‖ ≤ C * ‖v‖ ^ 2 * (s - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun s => fderiv ℝ H (x + s • v) v - fderiv ℝ H x v) (fun s _ => ?_) fun s hs => ?_
    · have := (h1 s).sub ((hasDerivAt_id s).mul_const (fderiv ℝ H x v))
      rw [one_mul] at this
      exact this.hasDerivWithinAt
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      have h0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have := (h.2.2 (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])).lip x (x + s • v)
      simp only [map_smul, smul_eq_mul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h0), inv_mul_le_iff₀ h0, abs_of_nonneg hs.1] at this
      rw [Real.norm_eq_abs]
      refine this.trans ?_
      nlinarith [mul_nonneg h.C0 (sq_nonneg ‖v‖), hs.2]
  have := key 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, mul_one, Real.norm_eq_abs] at this
  rwa [show H (x + v) - H x - fderiv ℝ H x v = H (x + v) - fderiv ℝ H x v - H x by ring]

theorem Wt.dle (h : Wt (n + 1) H C) (x ν : ι → ℝ) : |fderiv ℝ H x ν| ≤ C * ‖ν‖ := h.bw.dle x ν
theorem Wt.lip (h : Wt (n + 1) H C) (x y : ι → ℝ) : |H y - H x| ≤ C * ‖y - x‖ := h.bw.lip x y
theorem Wt.taylor (h : Wt (n + 2) H C) (x v : ι → ℝ) : |H (x + v) - H x - fderiv ℝ H x v| ≤ C * ‖v‖ ^ 2 := h.bw.taylor x v

theorem int_bump (c C : ℝ) : Integrable (fun s : ℝ => C / (1 + (c + s) ^ 2)) ∧ ∫ s : ℝ, C / (1 + (c + s) ^ 2) = C * Real.pi := by
  have h1 : Integrable fun s : ℝ => C * (1 + (c + s) ^ 2)⁻¹ := (integrable_inv_one_add_sq.comp_add_left c).const_mul C
  simp only [div_eq_mul_inv]
  refine ⟨h1, ?_⟩
  rw [integral_const_mul, integral_add_left_eq_self (fun s : ℝ => (1 + s ^ 2)⁻¹) c, integral_univ_inv_one_add_sq]

/-- a weight along two directions is a kernel -/
theorem Wt.ker (h : Wt (n + 2) H C) (x0 μ ν : ι → ℝ) (hν : ‖ν‖ ≤ 1) {k : ι} (hk : ν k = 1) (hm : μ k = 0) :
    Ker (fun t s => H (x0 + t • μ + s • ν)) (fun t s => fderiv ℝ H (x0 + t • μ + s • ν) ν) C (fun s => C / (1 + (x0 k + s) ^ 2)) where
  d t s := line h.2.1 _ _ _
  c t := by
    have := (h.2.2 ν hν).2.1.continuous
    exact this.comp (by fun_prop)
  b t s := h.le _
  g t s := by
    refine ((h.2.2 ν hν).b _).trans ?_
    have h1 : |x0 k + s| ≤ ‖x0 + t • μ + s • ν‖ := by
      have := norm_le_pi_norm (x0 + t • μ + s • ν) k
      simpa [hk, hm] using this
    have h2 : (x0 k + s) ^ 2 ≤ ‖x0 + t • μ + s • ν‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have := h.C0
    gcongr
  i := (int_bump _ _).1

end Last.Comp
