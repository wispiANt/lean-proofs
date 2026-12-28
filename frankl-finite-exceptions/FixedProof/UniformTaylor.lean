module

public import FixedProof.UniformCharge
public import FixedProof.Exceptional

@[expose] public section

open Finset

namespace Nonlinear

/-- The finite Taylor deduction after the likelihood step, when the
reading uses the designation-independent charge. -/
theorem finite_taylor_after_uniform_reading {ι : Type*} (s : Finset ι)
    (p y e : ι → ℝ) {lam C₀ C₁ b δ tail tilt rhs err drift M N prob ε : ℝ}
    (hlam : 0 ≤ lam) (hC₀ : 8 * lam ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hδ' : 2 * δ ≤ 1) (hband : 3 * b * δ ≤ 1)
    (htail : 0 ≤ tail) (hp : ∀ i ∈ s, 0 ≤ p i)
    (r62 : ∑ i ∈ s, p i * Curved.moment lam C₁ (y i) (e i) ≤ M)
    (odd : ∑ i ∈ s, p i * (Curved.primitive lam (y i) - y i * Curved.weight lam (y i)) ≤ drift)
    (reading : (∑ i ∈ s, p i * ((y i + e i) * Curved.weight lam (y i) +
      uniformCharge lam C₀ C₁ δ tail (y i) (y i + e i))) - tilt ≤ rhs + err)
    (rare : (∑ i ∈ s, if |e i| ≤ 3 * b * δ then 0 else p i) ≤ prob)
    (sixth : ∑ i ∈ s, p i * (lam / 2 * (2 * |y i| + |e i|) * e i ^ 2) ^ 2 ≤ N)
    (hε : 0 ≤ ε) (budget : prob * N ≤ ε ^ 2) :
    (∑ i ∈ s, p i * Curved.primitive lam (y i + e i)) - tilt ≤
      rhs + err + drift + Curved.cost lam C₁ b * δ * M + ε + tail * M := by
  let A := fun i => Curved.slope C₀ (y i)
  let q := fun i => if 2 * δ ≤ |y i| then
    Curved.lowerWeight lam (y i) (A i) * penalty C₀ (y i) (e i) else 0
  have C0 : 0 ≤ C₀ := by linarith
  have q0 (i : ι) (_ : i ∈ s) : 0 ≤ q i := by
    unfold q
    split
    · have exp1 : Real.exp (-(A i) / 2) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hA : 0 ≤ A i := slope_nonneg C0 _
        linarith
      have w0 : 0 ≤ Curved.lowerWeight lam (y i) (A i) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      exact mul_nonneg w0 (penalty_nonneg C0 _ _)
    · exact le_rfl
  have heq (i : ι) : uniformCharge lam C₀ C₁ δ tail (y i) (y i + e i) =
      q i - tail * Curved.moment lam C₁ (y i) (e i) := by
    simp only [uniformCharge, q, A, slope, Curved.slope, add_sub_cancel_left]
  simp_rw [heq, ← add_sub_assoc, mul_sub, sum_sub_distrib, mul_left_comm (p _) tail, ← mul_sum] at reading
  have hr' : (∑ i ∈ s, p i * ((y i + e i) * Curved.weight lam (y i) + q i)) - tilt ≤
      rhs + (err + tail * M) := by
    linarith only [reading, mul_le_mul_of_nonneg_left r62 htail]
  have good (i : ι) (_ : i ∈ s) (he : |e i| ≤ 3 * b * δ) :
      Curved.charge lam δ (y i) (A i) (e i) ≤ q i := by
    have e1 := he.trans hband
    exact le_of_eq (by simp [Curved.charge, Curved.penalty, q, penalty_eq_unsaturated e1, A, slope, Curved.slope])
  have comp := Curved.comparison_tail s p y e A q hlam hC₁ hb hδ hδ' hband hp
    (fun i _ => Curved.slope_lower hlam (by linarith) (y i))
    q0 good r62 odd hr' rare sixth hε budget
  linarith only [comp]


/-- Sum the row transport estimates, divide the tilted comparison by the
number of rows, and apply the finite Taylor estimate. The moment and
exception terms remain explicit for the family application. -/
theorem finite_taylor_after_row_average {r : ℕ} (hr : 0 < r) {ι : Type*} (s : Finset ι)
    (p y e : ι → ℝ) (rowScore rowError : Fin r → ℝ)
    {lam C₀ C₁ b δ tail tilt rhs compErr drift M N prob ε : ℝ}
    (hlam : 0 ≤ lam) (hC₀ : 8 * lam ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hδ' : 2 * δ ≤ 1) (hband : 3 * b * δ ≤ 1)
    (htail : 0 ≤ tail) (hp : ∀ i ∈ s, 0 ≤ p i)
    (r62 : ∑ i ∈ s, p i * Curved.moment lam C₁ (y i) (e i) ≤ M)
    (odd : ∑ i ∈ s, p i * (Curved.primitive lam (y i) - y i * Curved.weight lam (y i)) ≤ drift)
    (hrow : ∀ j, (∑ i ∈ s, p i * uniformCharge lam C₀ C₁ δ tail (y i) (y i + e i)) ≤
      rowScore j + rowError j)
    (hcomp : (r : ℝ) * ((∑ i ∈ s, p i * (y i + e i) * Curved.weight lam (y i)) - tilt) +
      (∑ j, rowScore j) ≤ rhs + compErr)
    (rare : (∑ i ∈ s, if |e i| ≤ 3 * b * δ then 0 else p i) ≤ prob)
    (sixth : ∑ i ∈ s, p i * (lam / 2 * (2 * |y i| + |e i|) * e i ^ 2) ^ 2 ≤ N)
    (hε : 0 ≤ ε) (budget : prob * N ≤ ε ^ 2) :
    (∑ i ∈ s, p i * Curved.primitive lam (y i + e i)) - tilt ≤
      rhs / r + (compErr + ∑ j, rowError j) / r +
        drift + Curved.cost lam C₁ b * δ * M + ε + tail * M := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hs := sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => hrow j)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, sum_add_distrib] at hs
  have hread : (∑ i ∈ s, p i * ((y i + e i) * Curved.weight lam (y i) +
      uniformCharge lam C₀ C₁ δ tail (y i) (y i + e i))) - tilt ≤
      rhs / r + (compErr + ∑ j, rowError j) / r := by
    have eq : (∑ i ∈ s, p i * ((y i + e i) * Curved.weight lam (y i) +
        uniformCharge lam C₀ C₁ δ tail (y i) (y i + e i))) =
        (∑ i ∈ s, p i * (y i + e i) * Curved.weight lam (y i)) +
          ∑ i ∈ s, p i * uniformCharge lam C₀ C₁ δ tail (y i) (y i + e i) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [eq, ← add_div, le_div_iff₀ hr0]
    nlinarith only [hcomp, hs]
  exact finite_taylor_after_uniform_reading s p y e hlam hC₀ hC₁ hb hδ hδ' hband htail hp
    r62 odd hread rare sixth hε budget

end Nonlinear
