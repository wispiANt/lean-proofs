module

public import Joined.MatchingActiveMass
public import Joined.MatchingPairMassLimit
public import Joined.RoundingPhaseLimit

@[expose] public section

open Finset Window Filter
open scoped BigOperators Topology

namespace WindowRanks

set_option maxHeartbeats 600000

private theorem slice_subtype_expect {n k : ℕ} (F : Row n → ℝ) :
    (𝔼 X : SlicePoint n k, F X.val) = 𝔼 X ∈ slice n k, F X := by
  classical
  let S := slice n k
  have hS : (univ : Finset (SlicePoint n k)) = S.attach := by ext x; simp
  rw [hS,expect_eq_sum_div_card,expect_eq_sum_div_card,card_attach,sum_attach]

/-- A uniform matching phase that tends to one forces the
partwise coefficient distance to vanish at the energy scale.
The phase may include an independent second component, as long as
its conditional modulus satisfies the same active-mass bound. -/
theorem matching_phase_recovers_integer_coefficients
    (n k : ℕ → ℕ) (c : (i : ℕ) → Fin (n i) → ℝ) (S r : ℕ → ℝ) (C D A : ℝ)
    (hn : ∀ i, 0 < n i) (hk : ∀ i, k i ≤ n i)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 < A)
    (hRoom : ∀ᶠ i in atTop, 2 ≤ k i ∧ (k i : ℝ)/n i ≤ 1/2 ∧
      1 ≤ S i ∧ 0 < r i ∧ (k i : ℝ)/n i ≤ D/r i ∧ (n i : ℝ) ≤ A*r i*k i)
    (hEnergy : ∀ᶠ i in atTop, ∑ x, (c i x)^2 ≤ C*r i*(S i)^2)
    (hCenter : ∀ᶠ i in atTop, ∑ x, c i x = 0)
    (hPop : Tendsto (fun i => r i*(S i)^2/(n i : ℝ)) atTop (𝓝 0))
    (φ : (i : ℕ) → (Equiv.Perm (Fin (n i)) × SlicePoint (n i) (k i)) → ℂ)
    (hPhase : ∀ i x, ‖φ i x‖ ≤ Real.exp (-matchingActiveMass (c i) (S i) x.1 x.2.val))
    (hLimit : Tendsto (fun i => ∑ x, (φ i x)/
      ((Fintype.card (Equiv.Perm (Fin (n i)) × SlicePoint (n i) (k i)) : ℕ) : ℂ)) atTop (𝓝 1)) :
    Tendsto (fun i => (∑ x, integerDistanceSq (c i x))/(r i*(S i)^2)) atTop (𝓝 0) := by
  classical
  let Ω (i : ℕ) := Equiv.Perm (Fin (n i)) × SlicePoint (n i) (k i)
  have hΩ (i : ℕ) : Nonempty (Ω i) := by
    obtain ⟨X,hX⟩ := (powersetCard_nonempty.mpr (by simpa using hk i) : (slice (n i) (k i)).Nonempty)
    exact ⟨(Equiv.refl _,⟨X,hX⟩)⟩
  let w (i : ℕ) (_ : Ω i) : ℝ := (Fintype.card (Ω i) : ℝ)⁻¹
  let f (i : ℕ) (x : Ω i) := matchingActiveMass (c i) (S i) x.1 x.2.val
  have hw (i : ℕ) (x : Ω i) : 0 ≤ w i x := by unfold w; positivity
  have hw₁ (i : ℕ) : (∑ x, w i x) = 1 := by
    haveI := hΩ i
    simp only [w,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀
      (show (Fintype.card (Ω i) : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
  have hf (i : ℕ) (x : Ω i) : 0 ≤ f i x := by
    unfold f matchingActiveMass
    exact sum_nonneg fun _ _ => by dsimp only; split_ifs <;> simp [matchingPairWeight] <;> positivity
  have hChange (i : ℕ) (F : ℝ → ℝ) :
      (∑ x, w i x*F (f i x)) =
        𝔼 π : Equiv.Perm (Fin (n i)), 𝔼 X ∈ slice (n i) (k i),
          F (matchingActiveMass (c i) (S i) π X) := by
    calc
      _ = 𝔼 x : Ω i, F (f i x) := by
        simp only [expect_eq_sum_div_card,div_eq_inv_mul,mul_sum,card_univ,w]
      _ = _ := by
        change (𝔼 x : Equiv.Perm (Fin (n i)) × SlicePoint (n i) (k i),
          F (matchingActiveMass (c i) (S i) x.1 x.2.val)) = _
        rw [← univ_product_univ,expect_product]
        exact expect_congr rfl fun π _ => slice_subtype_expect (n := n i) (k := k i)
          (fun X => F (matchingActiveMass (c i) (S i) π X))
  let B := (2*D)*(2*C)+(4*D^2)*(2*C)^2
  have hMoment : ∀ᶠ i in atTop, ∑ x, w i x*(f i x)^2 ≤ B := by
    filter_upwards [hRoom,hEnergy] with i hr hE
    rw [hChange i (fun t => t^2)]
    exact matching_active_mass_second hr.1 (hk i) (c i) (S i) (r i) C D
      hr.2.2.1 hr.2.2.2.1 hD hr.2.2.2.2.1 hE
  have hPhase' : Tendsto (fun i => ∑ x, (w i x : ℂ)*φ i x) atTop (𝓝 1) := by
    simpa only [w,Complex.ofReal_inv,Complex.ofReal_natCast,← div_eq_inv_mul] using hLimit
  have hPhaseNorm : Tendsto (fun i => ‖(∑ x, (w i x : ℂ)*φ i x)-1‖) atTop (𝓝 0) := by
    simpa using (hPhase'.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
  have hMass := active_mass_of_phase_limit w f φ hw hw₁ hf hPhase B (by positivity) hMoment hPhaseNorm
  let U (i : ℕ) := r i*(S i)^2
  have hU : ∀ᶠ i in atTop, 0 < U i := hRoom.mono fun _ h => mul_pos h.2.2.2.1 (sq_pos_of_pos (by linarith only [h.2.2.1]))
  have hPair : Tendsto (fun i => ((∑ x, ∑ y, integerDistanceSq (c i x-c i y))/(n i : ℝ))/U i) atTop (𝓝 0) := by
    have hUpper : ∀ᶠ i in atTop, ((∑ x, ∑ y, integerDistanceSq (c i x-c i y))/(n i : ℝ))/U i ≤
        3*A*(∑ x, w i x*f i x) := by
      filter_upwards [hRoom] with i hi
      have hMean := hChange i id
      simp only [id_eq] at hMean
      rw [hMean]
      have hn' : n i ≤ 3*Fintype.card (Fin (n i/2)) := by
        rw [Fintype.card_fin]
        have := (hi.1.trans (hk i))
        omega
      exact matching_active_controls_pair_distance hi.1 (hk i) hi.2.1
        (r i) (S i) A hi.2.2.2.1 (by linarith only [hi.2.2.1]) hA
        hi.2.2.2.2.2 hn' (consecutiveMatchingEmbedding (n i)) (c i)
    have hLower : ∀ᶠ i in atTop, 0 ≤ ((∑ x, ∑ y, integerDistanceSq (c i x-c i y))/(n i : ℝ))/U i :=
      hU.mono fun i hi =>
        div_nonneg (div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _) (by positivity)) hi.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := 3*A)).mul hMass) hLower hUpper
  letI (i : ℕ) : Nonempty (Fin (n i)) := ⟨⟨0,hn i⟩⟩
  refine integer_distance_limit_of_pair_distance c U C hU hCenter ?_
    (by simpa only [Fintype.card_fin] using hPop) ?_
  · exact hEnergy.mono fun i hi => by simpa only [U,mul_assoc] using hi
  · simp only [Fintype.card_fin]
    refine hPair.congr' (Eventually.of_forall fun i => ?_)
    rw [sum_comm]

end WindowRanks
