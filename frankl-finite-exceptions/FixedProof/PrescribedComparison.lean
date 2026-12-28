module

public import FixedProof.ObservedRow
public import FixedProof.ResidualTransfer

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m d K L r t u : ℕ}

/-- The pin is a nonnegative normalized change of law. -/
theorem pin_probability (p : Prescription) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) {G : Finset (Fin n)} (sub : G ⊆ p.side n m) (nonempty : G.Nonempty) :
    (∀ H R, 0 ≤ pin p m G H R) ∧ dmean n m t u (pin p m G) (fun _ => 1) = 1 := by
  obtain ⟨R, _, hR, _, expect⟩ := clipped_ratio p s ht (D := 0) (.inr rfl) sub nonempty
  refine ⟨fun H RR => ?_, ?_⟩
  · unfold pin designationDensity labelDensity
    positivity
  · have eq := expect (fun _ => 1)
    simp only [mul_one] at eq
    exact eq.trans hR

/-- Pointwise cap for the complete designation, before observing a row. -/
noncomputable def pinCap (p : Prescription) (n m t u : ℕ) : ℝ :=
  Prescription.rec (motive := fun _ => ℝ) ((m : ℝ) / ((t - 1 : ℕ) : ℝ))
    (((n - m : ℕ) : ℝ) / ((u + t - 1 : ℕ) : ℝ)) p

/-- For events depending on all designations, use the full density cap
rather than the cap of the row marginal. -/
theorem designation_event (p : Prescription) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) {G : Finset (Fin n)} (hG : G.Nonempty)
    (U : Equiv.Perm (Fin n) → ℝ) (hU : ∀ σ ∈ sides n m, 0 ≤ U σ)
    {M : ℝ} (hM : avg n m U ≤ M) :
    dmean n m t u (pin p m G) U ≤ pinCap p n m t u * M := by
  unfold dmean
  refine transfer_row_moment (m := m) _ U ?_ ?_ hU hM
  · cases p <;> unfold pinCap <;> positivity
  · intro σ _
    let A := match p with
      | .hole => σ • holes n m t
      | .repeatLabel => σ • reps n (u + t - 1)
    let I := p.side n m
    have hc : (A.card : ℝ) =
        (match p with | .hole => ((t - 1 : ℕ) : ℝ) | .repeatLabel => ((u + t - 1 : ℕ) : ℝ)) := by
      have := s.hm
      have := s.mn
      have fit : u + t - 1 ≤ n := by omega
      cases p
      · simp only [A, card_smul', card_holes (by omega) s.mln s.ht]
      · simp only [A, card_smul', card_reps fit]
    have ac : (0 : ℝ) < A.card := by
      rw [hc]
      cases p
      · change (0 : ℝ) < ((t - 1 : ℕ) : ℝ)
        exact_mod_cast (by omega : 0 < t - 1)
      · change (0 : ℝ) < ((u + t - 1 : ℕ) : ℝ)
        exact_mod_cast (by omega : 0 < u + t - 1)
    have g0 : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG
    have hI : 0 ≤ (I.card : ℝ) := by positivity
    have bound : labelDensity I G A.card A ≤ (I.card : ℝ) / A.card := by
      unfold labelDensity
      rcases eq_or_lt_of_le hI with zero | pos
      · simp [← zero]
      · have hits_le : (hits G A : ℝ) ≤ G.card := by
          exact_mod_cast card_le_card (inter_subset_left (s₁ := G) (s₂ := A))
        refine (div_le_div_of_nonneg_right hits_le (by positivity)).trans_eq ?_
        field_simp
    have e : ((I.card : ℝ) / A.card) = pinCap p n m t u := by
      rw [hc]
      cases p
      · simp [pinCap, I, Prescription.side, card_inside s.mln]
      · simp [pinCap, I, Prescription.side, card_outside s.mln]
    have eq : pin p m G (σ • holes n m t) (σ • reps n (u + t - 1)) =
        labelDensity I G A.card A := by cases p <;> rfl
    exact eq.trans_le (bound.trans_eq e)

/-- Transfer a nonnegative statistic that is measurable from the clipped
row, with the smaller density cap that is uniform in the family. -/
theorem prescribed_row_moment (p : Prescription) (s : Frame r n t u d m K L) (ht : 2 ≤ t)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0)
    {G : Finset (Fin n)} (sub : G ⊆ p.side n m) (nonempty : G.Nonempty)
    (U : (Clip r L → Finset (Fin n)) → ℝ) (nonneg : ∀ X, 0 ≤ U X)
    {M : ℝ} (hM : avg n m (fun σ => U (chainSets n m d K L r σ)) ≤ M) :
    dmean n m t u (pin p m G) (fun σ => U (rowSets n m d K L r D σ)) ≤
      5 * (r : ℝ) * M := by
  obtain ⟨R, cap, _, _, expect⟩ := clipped_ratio p s ht hD sub nonempty
  rw [expect]
  exact transfer_row_moment _ _ (by positivity) (fun σ hσ => (cap σ hσ).2)
    (fun σ _ => nonneg (chainSets n m d K L r σ)) hM

/-- The comparison of the linear-score residual against the uniform chain.
For `U = T f(Y)`, the coefficient is `a = f 0`. The same form with
`a = 0` transfers the nonlinear row charge. -/
theorem prescribed_residual (p : Prescription) (s : Frame r n t u d m K L) (ht : 2 ≤ t)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0)
    {G : Finset (Fin n)} (sub : G ⊆ p.side n m) (nonempty : G.Nonempty)
    (U Z : (Clip r L → Finset (Fin n)) → ℝ) {a E : ℝ}
    (hE : avg n m (fun σ =>
      (U (chainSets n m d K L r σ) - a * Z (chainSets n m d K L r σ)) ^ 2) ≤ E) :
    |dmean n m t u (pin p m G) (fun σ => U (rowSets n m d K L r D σ)) -
      avg n m (fun σ => U (chainSets n m d K L r σ)) -
        a * (dmean n m t u (pin p m G) (fun σ => Z (rowSets n m d K L r D σ)) -
          avg n m (fun σ => Z (chainSets n m d K L r σ)))| ≤ √(5 * (r : ℝ) / G.card) * √E := by
  obtain ⟨R, _, _, variance, expect⟩ := clipped_ratio p s ht hD sub nonempty
  rw [expect, expect]
  exact weighted_residual _ _ _ variance hE

end Last.Signs
