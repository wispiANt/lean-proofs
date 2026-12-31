module
public import Tangent

@[expose] public section
noncomputable section
namespace Barvinok
open Real Shape

/-- Sharp diffuse Frobenius bound, including zero permanent. -/
theorem sharp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1)
    (hg : budget A ≤ γ) (hp : 0 < γ / n) (hd : γ / n ≤ 1/1000000000) :
    A.permanent ≤ exp (n * (B (γ / n) - 1)) := by
  have ne : (n : ℝ) ≠ 0 := by intro h; simp [h] at hp
  have hb : 0 < deriv B (γ/n) := by linarith [slope_lower hp hd]
  exact (reduction A hn ha (hg.trans_eq (div_mul_cancel₀ γ ne).symm)
    hb row_estimate (comparison hp hd)).1

/-- The logarithmic version uses positivity because Real.log 0 = 0. -/
theorem sharp_log {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1)
    (hg : budget A ≤ γ) (hp : 0 < γ / n) (hd : γ / n ≤ 1/1000000000)
    (hper : 0 < A.permanent) :
    log A.permanent ≤ n * (B (γ / n) - 1) :=
  (log_le_iff_le_exp hper).mpr (sharp A γ hn ha hg hp hd)

/-- The factorization n = g*k records the integer divisibility condition. -/
theorem exact_maximum {n g k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1)
    (hg : budget A ≤ g) (hsize : n = g*k) (hk : 1000000000 ≤ k) :
    A.permanent ≤ ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g ∧
    (A.permanent = ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g ↔
      ∃ r c : Fin n ≃ Fin g × Fin k, A = blocks r c) := by
  have hp : 0 < k := by omega
  have hd : (k:ℝ)⁻¹ ≤ 1/1000000000 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  have hi : 0 < (k:ℝ)⁻¹ := by positivity
  exact exact_of_comparison A hn ha hg hsize hp
    (by linarith [slope_lower hi hd]) (comparison hi hd)

theorem attained {n g k : ℕ} (hsize : n = g*k) (hk : 0 < k) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ A i j) ∧
      (∀ i, ∑ j, A i j = 1) ∧ budget A = g ∧
      A.permanent = ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g := by
  let e : Fin n ≃ Fin g × Fin k := Fintype.equivOfCardEq (by simp [hsize])
  obtain ⟨hp,hr,hb⟩ := feasible e e hk
  exact ⟨blocks e e, hp, hr, hb, permanent_blocks e e⟩

/-- Explicit uniform upper half of OWR 44/2008 §9. For each fixed real γ ≥ 1
the two size restrictions eventually hold and the relative error is Oγ(1/n). -/
theorem asymptotic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1)
    (hg : budget A ≤ γ) (hγ : 1 ≤ γ) (hd : 1000000000*γ ≤ n) (hs : 6*γ^2 ≤ n) :
    A.permanent ≤ exp (-(n:ℝ)) * (2*π*n/γ)^(γ/2) * (1+6*γ^2/n) := by
  have np : 0 < (n:ℝ) := by linarith
  have gp : 0 < γ := by linarith
  have e : γ/n ≤ 1/1000000000 := by rw [div_le_iff₀ np]; linarith
  exact (sharp A γ hn ha hg (div_pos gp np) e).trans (explicit_asymptotic hγ hs)
end Barvinok
