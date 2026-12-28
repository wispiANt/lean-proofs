module

public import Joined.MatchingJointPhase
public import Joined.MatchingPhaseRecovery

@[expose] public section

open Finset Window Filter
open scoped BigOperators Topology

namespace WindowRanks

/-- Mean linear phase for one part over its actual uniform observation
and uniformly relabelled canonical matching. -/
noncomputable def matchingMeanLinearPhase {n k : ℕ} (c : Fin n → ℝ) (S : ℝ) : ℂ :=
  ∑ x : Equiv.Perm (Fin n) × SlicePoint n k,
    matchingLinearPhase c S x.1 x.2/
      (Fintype.card (Equiv.Perm (Fin n) × SlicePoint n k) : ℂ)

/-- The uniform mean phase of the actual experiment has modulus at
most one, including an empty slice. -/
theorem matching_mean_linear_phase_norm_le_one {n k : ℕ} (c : Fin n → ℝ) (S : ℝ)
    (hS : 1 ≤ S) : ‖matchingMeanLinearPhase (k := k) c S‖ ≤ 1 := by
  let Ω := Equiv.Perm (Fin n) × SlicePoint n k
  have hPoint (x : Ω) : ‖matchingLinearPhase c S x.1 x.2‖ ≤ 1 := by
    have hW : 0 ≤ matchingActiveMass c S x.1 x.2.val := by
      unfold matchingActiveMass
      exact sum_nonneg fun _ _ => by dsimp only; split_ifs <;> simp [matchingPairWeight] <;> positivity
    exact (matching_active_mass_phase_bound c S hS x.1 x.2).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hW))
  let N := Fintype.card Ω
  have hBound (x : Ω) :
      ‖matchingLinearPhase c S x.1 x.2/(N : ℂ)‖ ≤ 1/(N : ℝ) := by
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hPoint x) (by positivity)
  unfold matchingMeanLinearPhase
  change ‖∑ x : Ω, matchingLinearPhase c S x.1 x.2/(N : ℂ)‖ ≤ 1
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => hBound x)).trans ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change (N : ℝ)*(1/(N : ℝ)) ≤ 1
  by_cases hN : (N : ℝ) = 0
  · simp [hN]
  · field_simp [hN]; rfl

/-- If the independent two-part noise phase converges to one, either
part's centered coefficients have vanishing normalized distance to
the integers. The other part enters through a bounded scalar phase. -/
theorem matching_left_part_recovers_integer_coefficients
    (n k : ℕ → ℕ) (c : (i : ℕ) → Fin (n i) → ℝ) (S r : ℕ → ℝ) (C D A : ℝ)
    (hn : ∀ i, 0 < n i) (hk : ∀ i, k i ≤ n i)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 < A) (hS : ∀ i, 1 ≤ S i)
    (hRoom : ∀ᶠ i in atTop, 2 ≤ k i ∧ (k i : ℝ)/n i ≤ 1/2 ∧
      1 ≤ S i ∧ 0 < r i ∧ (k i : ℝ)/n i ≤ D/r i ∧ (n i : ℝ) ≤ A*r i*k i)
    (hEnergy : ∀ᶠ i in atTop, ∑ x, (c i x)^2 ≤ C*r i*(S i)^2)
    (hCenter : ∀ᶠ i in atTop, ∑ x, c i x = 0)
    (hPop : Tendsto (fun i => r i*(S i)^2/(n i : ℝ)) atTop (𝓝 0))
    (ψ : ℕ → ℂ) (hψ : ∀ i, ‖ψ i‖ ≤ 1)
    (hLimit : Tendsto (fun i => matchingMeanLinearPhase (k := k i) (c i) (S i)*ψ i)
      atTop (𝓝 1)) :
    Tendsto (fun i => (∑ x, integerDistanceSq (c i x))/(r i*(S i)^2)) atTop (𝓝 0) := by
  let φ (i : ℕ) (x : Equiv.Perm (Fin (n i)) × SlicePoint (n i) (k i)) :=
    matchingLinearPhase (c i) (S i) x.1 x.2*ψ i
  have hφ (i : ℕ) (x : Equiv.Perm (Fin (n i)) × SlicePoint (n i) (k i)) :
      ‖φ i x‖ ≤ Real.exp (-matchingActiveMass (c i) (S i) x.1 x.2.val) := by
    change ‖matchingLinearPhase (c i) (S i) x.1 x.2*ψ i‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hψ i)).trans
      (matching_active_mass_phase_bound (c i) (S i) (hS i) x.1 x.2)
  refine matching_phase_recovers_integer_coefficients n k c S r C D A hn hk hC hD hA
    hRoom hEnergy hCenter hPop φ hφ ?_
  refine hLimit.congr' (Eventually.of_forall fun i => ?_)
  unfold matchingMeanLinearPhase φ
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end WindowRanks
