module

public import FixedProof.FinitePrescribedComparison
public import FixedProof.ErrorBudget

@[expose] public section

open Finset Last Last.Comp
open scoped Pointwise

namespace Nonlinear

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The prescribed comparison in the form consumed by
`Last.Signs.clipped_sign_for_rounding`. The clipping coefficient is
fixed before the clipping parameter. -/
theorem prescribed_comparison_for_rounding {r : ℕ} (hr : 3 ≤ r) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧
    ∀ {C₁ R₆₂ : ℝ}, 0 ≤ C₁ → 0 ≤ R₆₂ →
    ∃ Cclip : ℝ, 0 < Cclip ∧ ∀ {δ : ℝ}, 0 < δ →
    ∃ qmax A₀ C : ℝ, 0 < C ∧ 0 < qmax ∧ 0 < A₀ ∧
    ∀ {n m d K L t u : ℕ} {c : Fin n → ℝ} {S h A ε M₄ M₆ V E E₄ I μ cap : ℝ}
      (frame : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
      (ht : 2 ≤ t) (hA : A₀ ≤ A) (hQ : normSq c / m ≤ qmax)
      (hm : 0 < m) (hl : (r : ℝ) ≤ lam r n m) (hu : lam r n m ≤ 6 * (r : ℝ))
      (hδ' : 2 * δ ≤ 1) (hband : 3 * ((r : ℝ) - 1) * δ ≤ 1)
      {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
      (moment : (5 * (r : ℝ)) * avg n m (fun σ => (f.cut σ : ℝ) ^ 16) ≤ A * S ^ 16)
      (exc : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else 1)
        (fun _ => 1) ≤ ε)
      (data : ClippedMomentData (r := r) f c S M₄ M₆ V E)
      (Vi : ((t - 1 : ℕ) : ℝ) / m * normSq c ≤ I)
      (Vo : ((u + t - 1 : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) * normSq c ≤ I)
      (hE₄ : 0 ≤ E₄) (hμ : 0 < μ) (hε : 0 ≤ ε)
      (hcap : ∀ p, Signs.pinCap p n m t u ≤ cap),
      let P : ℝ := √(m : ℝ)
      let rate := lam r n m
      let y : Equiv.Perm (Fin n) → ℝ := fun σ => lin c (chain m d σ K) / P
      let z : Equiv.Perm (Fin n) → ℝ := fun σ => (f.cut σ : ℝ) / P
      P * avg n m (fun σ => Curved.moment rate C₁ (y σ) (z σ - y σ)) ≤ R₆₂ →
      avg n m (fun σ => if |z σ - y σ| ≤ 3 * ((r : ℝ) - 1) * δ then 0 else 1) ≤ E₄ / P ^ (6 : ℕ) →
      ∀ p : Signs.Prescription, ∀ G ⊆ p.side n m, μ ≤ (G.card : ℝ) →
        (r : ℝ) * avg n m (fun σ => P * Sc.psi rate (z σ)) -
          κ * ((r : ℝ) * Last.chainTestAvg f c
            (Last.scalarGaussian r (2 * rate * (((r : ℝ) - 1) / r)))) +
          (1 - κ) * (∑ i ∈ range r, dmean n m t u (Signs.pin p m G)
            (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) ≤
        Cclip * δ + prescribedReadoutBudget (r := r) (L := L)
          (m := m) c κ δ C C₁ S h A ε rate M₄ M₆ V E R₆₂ E₄ I μ cap := by
  obtain ⟨κ, κ0, κ4, family⟩ := finite_prescribed_comparison hr
  refine ⟨κ, κ0, κ4, ?_⟩
  intro C₁ R₆₂ C10 R620
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have b0 : 0 ≤ (r : ℝ) - 1 := by linarith
  let Cclip := 1 + r * Curved.cost (6 * (r : ℝ)) C₁ ((r : ℝ) - 1) * R₆₂
  refine ⟨Cclip, by dsimp [Cclip, Curved.cost]; positivity, ?_⟩
  intro δ δ0
  obtain ⟨qmax, A₀, C, C0, qmax0, A00, apply_finite⟩ := family C10 δ0
  refine ⟨qmax, A₀, C, C0, qmax0, A00, ?_⟩
  intro n m d K L t u c S h A ε M₄ M₆ V E E₄ I μ cap frame f ht hA hQ hm hl hu hδ' hband
    rep hrep hrep2 moment exc data Vi Vo hE₄ hμ hε hcap P rate y z r62 rare p G hG hcard
  have hne : G.Nonempty := card_pos.mp (by exact_mod_cast hμ.trans_le hcard)
  have hrate : 0 ≤ rate := r0.le.trans hl
  have comparison := apply_finite frame f ht p hG hne hA hl hu hQ hm hδ' hband hrep hrep2
    moment exc data Vi Vo hE₄ r62 rare
  have clip := clipping_budget (C₁ := C₁) hrate hu b0 δ0.le R620
  have clip' : r * (Curved.cost rate C₁ ((r : ℝ) - 1) * δ * R₆₂) ≤ Cclip * δ := by
    have h := mul_le_mul_of_nonneg_left clip r0.le
    dsimp [Cclip]
    nlinarith only [h, δ0]
  have ratio : √(5 * (r : ℝ) / G.card) ≤ √(5 * (r : ℝ) / μ) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left (by positivity) hμ hcard
  have P0 : 0 < P := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have Ct : 0 ≤ Comp.cst r (6 * A) := by
    have Apos : 0 ≤ A := A00.le.trans hA
    unfold Comp.cst Comp.kl Comp.ct
    have := frame.A1
    positivity
  have htail : 0 ≤ readingTail r (48 * (r : ℝ)) (5 / 6) δ (normSq c / m) := by
    unfold readingTail
    split <;> positivity
  have zcost : (r : ℝ) * (P * avg n m (fun σ => Sc.psi rate (z σ))) =
      (r : ℝ) * avg n m (fun σ => P * Sc.psi rate (z σ)) := by rw [avg_mul]
  have wt (x : ℝ) : scalarGaussian r (2 * rate * (((r : ℝ) - 1) / r)) x =
      Real.exp (-2 * rate * x ^ (2 : ℕ)) := by
    unfold scalarGaussian
    congr 1
    field_simp [r0.ne', (show (r : ℝ) - 1 ≠ 0 by linarith only [r3])]
  rw [mul_sub, zcost] at comparison
  have hweight : κ * ((r : ℝ) * chainTestAvg f c
      (scalarGaussian r (2 * rate * (((r : ℝ) - 1) / r)))) =
      r * (κ * avg n m (fun σ => (f.cut σ : ℝ) * Real.exp (-2 * rate * (y σ) ^ (2 : ℕ)))) := by
    simp only [chainTestAvg, wt, y, P]
    ring
  rw [hweight]
  refine comparison.trans ?_
  unfold prescribedReadoutBudget at comparison ⊢
  dsimp only at comparison ⊢
  -- The width and all row statistics are common to the two bounds.
  -- Only the designation cap and the inverse square root of the group
  -- cardinality vary with the prescription.
  have AA : 0 ≤ A := A00.le.trans hA
  grw [hcap p, ratio] <;> first | positivity | linarith only [clip']

end

end Nonlinear
