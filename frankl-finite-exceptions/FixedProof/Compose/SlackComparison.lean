module

public import FixedProof.Compose.SlackWeight
public import FixedProof.Compose.UniformScore

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

/-- The derivative of the difference of the base test and the two Gaussian
tests of the lift vanishes linearly at zero. -/
theorem gaussian_difference_deriv (a a₁ a₂ b k : ℝ)
    (ha : 0 ≤ a) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    Differentiable ℝ (fun x : ℝ => Real.exp (-a * x ^ 2) -
      k * (Real.exp (-a₁ * x ^ 2) + b * Real.exp (-a₂ * x ^ 2))) ∧
    ∀ x : ℝ, |deriv (fun y => Real.exp (-a * y ^ 2) -
      k * (Real.exp (-a₁ * y ^ 2) + b * Real.exp (-a₂ * y ^ 2))) x| ≤
      (2 * a + k * (2 * a₁ + b * (2 * a₂))) * |x| := by
  obtain ⟨h, hd⟩ := gaussian_deriv_bound ha
  obtain ⟨h₁, hd₁⟩ := gaussian_deriv_bound ha₁
  obtain ⟨h₂, hd₂⟩ := gaussian_deriv_bound ha₂
  have h₂b := h₂.const_mul b
  have h₁₂ := h₁.add h₂b
  refine ⟨h.sub (h₁₂.const_mul k), fun x => ?_⟩
  have deriv_eq := ((h x).hasDerivAt.sub
    (((h₁ x).hasDerivAt.add ((h₂ x).hasDerivAt.const_mul b)).const_mul k)).deriv
  change deriv (fun y : ℝ => Real.exp (-a * y ^ 2) -
     k * (Real.exp (-a₁ * y ^ 2) + b * Real.exp (-a₂ * y ^ 2))) x = _ at deriv_eq
  rw [deriv_eq]
  have tri := abs_sub (deriv (fun y => Real.exp (-a * y ^ 2)) x)
    (k * (deriv (fun y => Real.exp (-a₁ * y ^ 2)) x +
          b * deriv (fun y => Real.exp (-a₂ * y ^ 2)) x))
  refine tri.trans ?_
  rw [abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ 2 * a * |x| + k * (2 * a₁ * |x| + b * (2 * a₂ * |x|)) := by
      refine add_le_add (hd x) (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hk)
      rw [abs_mul, abs_of_nonneg hb]
      exact add_le_add (hd₁ x) (mul_le_mul_of_nonneg_left (hd₂ x) hb)
    _ = _ := by ring

open Last.Comp

/-- The finite inequality of Proposition 60 at the true score at rank zero,
before the replacement by the layer mean. -/
theorem gaussian_majorant_comparison {r : ℕ} {A lo hi Qmax bmax : ℝ}
    (hr₃ : 3 ≤ r) (hl : 0 < lo) (hlh : lo ≤ hi) (hQmax : 0 ≤ Qmax) (hbmax : 0 ≤ bmax) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧
    ∀ {a a₁ a₂ b : ℝ}, lo ≤ a → a ≤ a₁ → a ≤ a₂ → a₁ ≤ hi → a₂ ≤ hi →
    0 ≤ b → b ≤ bmax → ∀ {n m d K L t u : ℕ}
    {S h ε U₄ : ℝ} {c : Fin n → ℝ} (U : Long r n t u d m K L c S h A)
    (f : Test n m d K ((r - 1) * L) L) (h2t : 2 ≤ t) (hQ : normSq c / m ≤ Qmax)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ (4 : ℕ)) ≤ U₄)
    (hmom : ∀ i < r, dmean n m t u (fun _ _ => 1)
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ (16 : ℕ)) ≤ A * S ^ (16 : ℕ))
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else 1) (fun _ => 1) ≤ ε),
      let p := fun y => scalarGaussian r a y -
        k * (scalarGaussian r a₁ y + b * scalarGaussian r a₂ y)
      let rate := (r : ℝ) / ((r : ℝ) - 1)
      let D := 2 * (a * rate) + k * (2 * (a₁ * rate) + b * (2 * (a₂ * rate)))
      let G := designationGap m A (A * h) 1 (fun _ => 0) c
      (r : ℝ) * chainTestAvg f c p ≤
        C * ((r * cst r (6 * A) + r * (6 * A)) *
          (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) +
        (r : ℝ) * (√√U₄ * √(D ^ (2 : ℕ) * (2 * G + 8 * (√√(scoreEight m c) * √G)))) := by
  obtain ⟨k, C, hk, hC, compare⟩ :=
    gaussian_difference_comp (A := A) (by omega : 2 ≤ r) hl hlh hQmax hbmax
  refine ⟨k, C, hk, hC, ?_⟩
  intro a a₁ a₂ b hla ha₁ ha₂ hh₁ hh₂ hb hbb n m d K L t u S h ε U₄ c U f h2t hQ
    rep hrep hrep2 hU hmom hε
  have ha := hl.trans_le hla
  have one : dmean n m t u (fun _ _ => 1) (fun _ => 1) ≤ 1 := by simp [dmean]
  have compare := compare hla ha₁ ha₂ hh₁ hh₂ hb hbb U f hQ hrep hrep2
    (fun _ _ => zero_le_one) one hmom hε
  let rate := (r : ℝ) / ((r : ℝ) - 1)
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast U.frame.hr
  have hr0 : 0 ≤ rate := by
    dsimp [rate]
    exact div_nonneg (by positivity) (by linarith)
  have ar : 0 ≤ a * rate := mul_nonneg ha.le hr0
  have ar₁ : 0 ≤ a₁ * rate := mul_nonneg (ha.le.trans ha₁) hr0
  have ar₂ : 0 ≤ a₂ * rate := mul_nonneg (ha.le.trans ha₂) hr0
  obtain ⟨hd, hbd⟩ := gaussian_difference_deriv (a * rate) (a₁ * rate) (a₂ * rate) b k
    ar ar₁ ar₂ hb hk.le
  have D0 : 0 ≤ 2 * (a * rate) + k * (2 * (a₁ * rate) + b * (2 * (a₂ * rate))) := by positivity
  have sc := uniform_score_compare U f h2t hrep hrep2
    (fun y => Real.exp (-(a * rate) * y ^ 2) -
      k * (Real.exp (-(a₁ * rate) * y ^ 2) + b * Real.exp (-(a₂ * rate) * y ^ 2)))
    D0 hd hbd hU
  have low := (abs_le.mp sc).1
  dsimp only [rate] at low
  simp only [rowScoreMean, scalarGaussian, ← neg_mul] at low compare ⊢
  linarith

end Last
