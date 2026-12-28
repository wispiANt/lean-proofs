module

public import Chord.TiltIIDDerivative
public import Chord.TiltCrossingMGF

@[expose] public section

/-! The symmetrized derivative in centered coordinates. -/

open MeasureTheory ProbabilityTheory

namespace Chord

theorem hasDerivAt_iid_tilt_centered {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (s b m : ℝ) :
    let d := n+1
    let P := Measure.pi (fun _ : Fin d => μ)
    let S (y : Fin d → ℝ) := ∑ j, y j
    let A := {y | S y ≤ b}
    let δ := (d : ℝ)*m-b
    let M := mgf (fun y => y-m) μ s
    let C := mgf (crossingCoordinate b m) (crossingMeasure μ (iidSumLaw n μ) b) s
    HasDerivAt (tiltedProbability P S A) (-((d : ℝ)*Real.exp (-δ*s)*C)/M^(d+1)) s := by
  let d := n+1
  let P := Measure.pi (fun _ : Fin d => μ)
  let S (y : Fin d → ℝ) := ∑ j, y j
  let A := {y | S y ≤ b}
  let δ := (d : ℝ)*m-b
  let M := mgf (fun y => y-m) μ s
  let ρ := iidSumLaw n μ
  let C := mgf (crossingCoordinate b m) (crossingMeasure μ ρ b) s
  let W := ∫ p in {p : ℝ × ℝ | p.2 < p.1},
    (p.1-p.2)*Real.exp (s*(p.1+p.2)) *
      (∫ t in Set.Ioc (b-p.1) (b-p.2), Real.exp (s*t) ∂ρ) ∂μ.prod μ
  have hC : C = Real.exp (s*(-b-m))*W := crossing_mgf_eq_tilt_integral μ hμ b m s
  have hM : mgf id μ s = M*Real.exp (s*m) := by
    rw [← mgf_add_const (X := fun y : ℝ => y-m)]
    congr 2
    funext y
    simp
  have hExp : Real.exp (-δ*s)*Real.exp (s*(-b-m)) * Real.exp (s*m)^(d+1) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    dsimp [δ]
    push_cast
    ring
  have hpow : Real.exp (s*m)^(d+1) ≠ 0 := pow_ne_zero _ (Real.exp_pos _).ne'
  have hFactor : Real.exp (-δ*s)*Real.exp (s*(-b-m)) =
      1 / Real.exp (s*m)^(d+1) := (eq_div_iff hpow).mpr hExp
  have he : -((d : ℝ)*W)/(mgf id μ s)^(d+1) =
      -((d : ℝ)*Real.exp (-δ*s)*C)/M^(d+1) := by
    rw [hC, hM, mul_pow, ← mul_assoc, mul_assoc (d : ℝ), hFactor]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have h := hasDerivAt_iid_tilt (n := n) μ hμ s b
  change HasDerivAt (tiltedProbability P S A) (-((d : ℝ)*W)/(mgf id μ s)^(d+1)) s at h
  rw [he] at h
  exact h

end Chord
