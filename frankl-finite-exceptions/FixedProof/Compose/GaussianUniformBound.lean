module

public import FixedProof.Compose.Gauss

@[expose] public section

open Finset
open scoped BigOperators

namespace Last.Comp

variable {ι : Type*} [Fintype ι]

private theorem weight_at_scale {H : (ι → ℝ) → ℝ} {C s : ℝ} (hs : 1 ≤ s)
    (hC : 0 ≤ C) (h : ∀ x, |H x| ≤ C / (1 + ‖x‖ ^ 2)) (x : ι → ℝ) :
    |H (s • x)| ≤ C / (1 + ‖x‖ ^ 2) := by
  refine (h (s • x)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ s)]
  have Hx : ‖x‖ ≤ s * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hs
  have H2 := pow_le_pow_left₀ (norm_nonneg _) Hx 2
  exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)

theorem Wt.scale_input {s C : ℝ} (hs : 1 ≤ s) :
    ∀ {n : ℕ} {H : (ι → ℝ) → ℝ}, Wt n H C → Wt n (fun x => H (s • x)) (C * s ^ n)
  | 0, H, h => by
    simpa only [pow_zero, mul_one, Wt] using (fun x => weight_at_scale hs h.C0 h x)
  | n + 1, H, h => by
    have s0 : 0 ≤ s := by linarith
    have hlin (x : ι → ℝ) : HasFDerivAt (fun y : ι → ℝ => s • y)
        (s • ContinuousLinearMap.id ℝ (ι → ℝ)) x :=
      (hasFDerivAt_id x).const_smul s
    have hc' : C ≤ C * s ^ (n + 1) :=
      le_mul_of_one_le_right h.C0 (one_le_pow₀ hs)
    refine ⟨fun x => (weight_at_scale hs h.C0 h.1 x).trans (by
      gcongr), fun x => ((h.2.1 (s • x)).hasFDerivAt.comp x (hlin x)).differentiableAt, ?_⟩
    intro ν hν
    have eq : (fun x => fderiv ℝ (fun y => H (s • y)) x ν) =
        fun x => s * fderiv ℝ H (s • x) ν := by
      funext x
      change fderiv ℝ (H ∘ (fun y : ι → ℝ => s • y)) x ν = _
      rw [((h.2.1 (s • x)).hasFDerivAt.comp x (hlin x)).fderiv]
      simp [smul_eq_mul]
    rw [eq]
    have hs' := (Wt.scale_input hs (h.2.2 ν hν)).smul s
    simpa only [abs_of_nonneg s0, pow_succ, mul_left_comm, mul_comm, mul_assoc] using hs'

/-- The smooth Gaussian bound is uniform when the rate ranges over a compact
positive interval. -/
theorem gw_wt_uniform {l u : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, l ≤ a → a ≤ u → Wt 3 (gw (ι := ι) a) C := by
  obtain ⟨C, hC⟩ := gw_wt (ι := ι) hl
  refine ⟨C * √(u / l) ^ 3, by have := hC.C0; positivity, ?_⟩
  intro a hla hau
  let s := √(a / l)
  have s2 : s ^ 2 = a / l := Real.sq_sqrt (div_nonneg (hl.le.trans hla) hl.le)
  have s1 : 1 ≤ s := by
    change 1 ≤ √(a / l)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hl).mpr (by simpa using hla))
  have sc : s ≤ √(u / l) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hau hl.le)
  have eq : (fun x : ι → ℝ => gw l (s • x)) = gw a := by
    funext x
    unfold gw
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, s2]
    congr 1
    field_simp
  have hs := Wt.scale_input s1 hC
  rw [eq] at hs
  exact hs.mono (by have := hC.C0; gcongr)

end Last.Comp
