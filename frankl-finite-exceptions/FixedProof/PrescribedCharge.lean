module

public import FixedProof.ActualScoreGap
public import FixedProof.PrescribedLinearReading
public import FixedProof.ClippedObservables
public import FixedProof.ScoreTransport
public import FixedProof.TiltedReading

@[expose] public section

open Finset Last
open scoped Pointwise

namespace Nonlinear

/-- The prescribed-label comparison uses its clipped-row marginal for the
residual moments and its actual designation law for the score gap. -/
theorem prescribed_charge_transport {r : ℕ} (hr : 2 ≤ r)
    {aMin aMax C₀ δ α' α : ℝ} (hmin : 0 < aMin) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀)
    (i : Fin r) :
    ∃ C > 0, ∀ {a κ : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      ∀ {n m d K L t u : ℕ} {c : Fin n → ℝ}
      (s : Frame r n t u d m K L) (f : Test n m d K ((r - 1) * L) L)
      (ht : 2 ≤ t) (hc : Centred m c) (rep : Finset ℕ)
      (p : Signs.Prescription) {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (hnG : G.Nonempty)
      {A V R₂ R₄ D : ℝ} (hA : 0 ≤ A) (hcb : ∀ x, |c x| ≤ A)
      (Vi : ((t - 1 : ℕ) : ℝ) / m * normSq c ≤ V)
      (Vo : ((u + t - 1 : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) * normSq c ≤ V)
      (hsmall : ∀ H R, 4 * a * freeQ m c H R ≤ 1 / 2)
      (j : Fin r) (F : ℝ → ℝ → ℝ) (D0 : 0 ≤ D)
      (bound : ∀ y z, |F y z| ≤ D * (z - y) ^ 2)
      (lower : ∀ H R y z,
        let Q := freeQ m c H R
        let W := matchedWeight j a κ Q
        F y z ≤ distinguishedMean δ α' α i Q W y * penalty C₀ y (z - y) -
          crossMean C₀ δ α' α i Q W y z),
      let y := fun σ => lin c (chain m d σ K) / √m
      let z := fun σ => (f.cut σ : ℝ) / √m
      avg n m (fun σ => (z σ - y σ) ^ 2) ≤ R₂ →
      avg n m (fun σ => (z σ - y σ) ^ 4) ≤ R₄ →
      let H₄ := 16 * Signs.fourthEnvelope A V / (m : ℝ) ^ 2
      √m * avg n m (fun σ => F (y σ) (z σ)) ≤
        dmean n m t u (Signs.pin p m G) (rowCharge t u c f rep δ α' α C₀ a κ j i) +
          √m * (C * (√(√H₄) * √(5 * (r : ℝ) * R₂) + √H₄) +
            D * (√(5 * (r : ℝ) / G.card) * √R₄)) := by
  obtain ⟨C, C0, variation⟩ := conditioned_charge_variation hr i
    (aMax := aMax) (α' := α') (α := α) hmin hδ hC₀
  refine ⟨C, C0, ?_⟩
  intro a κ ha ha' hκ hκ' n m d K L t u c s f ht hc rep p G hG hnG A V R₂ R₄ D hA hcb
    Vi Vo hsmall j F D0 bound lower y z res₂ res₄ H₄
  let g := Signs.pin p m G
  let s' := Signs.frameOf s
  let d' := repN t u rep i
  have hd : d' = u + t - 1 ∨ d' = 0 := by
    dsimp [d']
    rw [repN_cases]
    split <;> simp
  let w := fun σ : Equiv.Perm (Fin n) => (f.rowCut d' σ : ℝ) / √m
  let v := fun σ : Equiv.Perm (Fin n) => lin c (σ • rowPos n m d d' K) / √m
  let v' := fun σ : Equiv.Perm (Fin n) =>
    freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • rowPos n m d d' K)
  let N := fun (σ : Equiv.Perm (Fin n)) x =>
    let Q := freeQ m c (σ • holes n m t) (σ • reps n (u + t - 1))
    let W := matchedWeight j a κ Q
    distinguishedMean δ α' α i Q W x * penalty C₀ x (w σ - x) -
      crossMean C₀ δ α' α i Q W x (w σ)
  obtain ⟨T, hT, hT', hZ⟩ := cutoff_score_observable s f d'
  obtain ⟨Z, hZ, hZ'⟩ := hZ c
  have chT (σ : Equiv.Perm (Fin n)) : T (Signs.chainSets n m d K L r σ) = f.cut σ := hT σ
  have roT (σ : Equiv.Perm (Fin n)) : T (Signs.rowSets n m d K L r d' σ) = f.rowCut d' σ := hT' σ
  have chZ (σ : Equiv.Perm (Fin n)) : Z (Signs.chainSets n m d K L r σ) =
      lin c (chain m d σ K) := hZ σ
  have roZ (σ : Equiv.Perm (Fin n)) : Z (Signs.rowSets n m d K L r d' σ) =
      lin c (σ • rowPos n m d d' K) := hZ' σ
  let U := fun X => F (Z X / √m) (T X / √m)
  obtain ⟨g0, mass⟩ := Signs.pin_probability p s' ht hG hnG
  have gap : dmean n m t u g (fun σ => (v' σ - v σ) ^ 4) ≤ H₄ :=
    Signs.prescribed_score_gap p s' ht hd hG hnG hc hA hcb Vi Vo
  have r2 : dmean n m t u g (fun σ => (w σ - v σ) ^ 2) ≤ 5 * (r : ℝ) * R₂ := by
    have h := Signs.prescribed_row_moment p s' ht hd hG hnG
      (fun X => (T X / √m - Z X / √m) ^ 2) (fun _ => by positivity)
      (show avg n m (fun σ => (T (chainSets n m d K L r σ) / √m -
        Z (chainSets n m d K L r σ) / √m) ^ 2) ≤ R₂ by simpa only [hT, hZ] using res₂)
    simpa only [g, w, v, roT, roZ, signs_dmean_eq] using h
  have r2pos : 0 ≤ 5 * (r : ℝ) * R₂ :=
    (avg_nonneg (fun _ _ => mul_nonneg (g0 _ _) (sq_nonneg _))).trans r2
  have changeScore := dmean_recentering (n := n) (m := m) (t := t) (u := u) g0 mass.le v' v w N C0.le (Real.sqrt_nonneg _)
    gap (by rwa [Real.sq_sqrt r2pos]) (fun σ _ =>
      variation ha ha' hκ hκ' (by unfold freeQ; positivity) (hsmall _ _) j (w σ) (v' σ) (v σ))
  rw [dmean_sub] at changeScore
  have like0 := Signs.prescribed_residual p s' ht hd hG hnG U Z (a := 0) (E := D ^ 2 * R₄)
    (by
      simp only [U, chT, chZ, zero_mul, sub_zero]
      calc
        _ ≤ avg n m (fun σ => D ^ 2 * (z σ - y σ) ^ 4) := by
          apply avg_mono
          intro σ _
          have b := pow_le_pow_left₀ (abs_nonneg _) (bound (y σ) (z σ)) 2
          simpa only [y, z, sq_abs, mul_pow, ← pow_mul] using b
        _ ≤ D ^ 2 * R₄ := by rw [avg_mul]; gcongr)
  have like : |dmean n m t u g (fun σ => F (v σ) (w σ)) -
      avg n m (fun σ => F (y σ) (z σ))| ≤ D * (√(5 * (r : ℝ) / G.card) * √R₄) := by
    simpa only [U, g, v, w, y, z, chT, chZ, roT, roZ, signs_dmean_eq, zero_mul, sub_zero, Real.sqrt_mul (sq_nonneg D),
      Real.sqrt_sq D0, mul_left_comm _ D, mul_assoc] using like0
  have pointwise : dmean n m t u g (fun σ => F (v σ) (w σ)) ≤
      dmean n m t u g (fun σ => N σ (v σ)) :=
    dmean_mono g0 fun σ _ => lower _ _ (v σ) (w σ)
  have combined := (show avg n m (fun σ => F (y σ) (z σ)) ≤
      dmean n m t u g (fun σ => N σ (v' σ)) +
        (C * (√(√H₄) * √(5 * (r : ℝ) * R₂) + √H₄) +
          D * (√(5 * (r : ℝ) / G.card) * √R₄)) by
    linarith only [pointwise, (abs_le.mp like).1, (abs_le.mp changeScore).1])
  have scaled := mul_le_mul_of_nonneg_left combined (Real.sqrt_nonneg (m : ℝ))
  rw [mul_add, ← dmean_const_mul] at scaled
  exact scaled

end Nonlinear
