module

public import FixedProof.ChargeTransport
public import FixedProof.ClippedObservables
public import FixedProof.TiltedReading

@[expose] public section

open Finset Last
open scoped Pointwise

namespace Nonlinear

/-- Use the bounded-weight form of Lemma 58(a) in the nonlinear transfer.
The recentering constant is fixed before the cut data. -/
theorem bounded_tilt_charge_transport {r : ℕ} (hr : 2 ≤ r)
    {aMin aMax C₀ δ α' α : ℝ} (hmin : 0 < aMin) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀)
    (i : Fin r) :
    ∃ C > 0, ∀ {a κ : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      ∀ {n m d K L t u : ℕ} {c φ : Fin n → ℝ} {ε₀ κd β A W : ℝ}
        (s : Frame r n t u d m K L) (f : Test n m d K ((r - 1) * L) L)
        (g : Mildly r n t u m φ ε₀ κd β) (ht : 2 ≤ t) (hc : Centred m c)
        (A0 : 0 < A) (cb : ∀ x, |c x| ≤ A) (W0 : 0 ≤ W) (hW : ∀ x, wt m φ x ≤ W)
        (rep : Finset ℕ) (hsmall : ∀ H R, 4 * a * freeQ m c H R ≤ 1 / 2)
        (j : Fin r) (F : ℝ → ℝ → ℝ) {D M : ℝ}
        (D0 : 0 ≤ D) (M0 : 0 ≤ M)
        (bound : ∀ y z, |F y z| ≤ D * (z - y) ^ 2)
        (lower : ∀ H R y z,
          let Q := freeQ m c H R
          let w := matchedWeight j a κ Q
          F y z ≤ distinguishedMean δ α' α i Q w y * penalty C₀ y (z - y) -
            crossMean C₀ δ α' α i Q w y z),
      let y := fun σ => lin c (chain m d σ K) / √m
      let z := fun σ => (f.cut σ : ℝ) / √m
      avg n m (fun σ => (z σ - y σ) ^ 4) ≤ M ^ 2 →
      let H₄ := designationGap m A κd W φ c
      let R := √(√(1 + tiltVariance r κd ε₀ φ) * M)
      √m * avg n m (fun σ => F (y σ) (z σ)) ≤
        dmean n m t u (tilt n m t u φ) (rowCharge t u c f rep δ α' α C₀ a κ j i) +
          √m * (C * (√(√H₄) * R + √H₄) + D * (√(tiltVariance r κd ε₀ φ) * M)) := by
  obtain ⟨C, C0, variation⟩ := conditioned_charge_variation hr i
    (aMax := aMax) (α' := α') (α := α) hmin hδ hC₀
  refine ⟨C, C0, ?_⟩
  intro a κ ha ha' hκ hκ' n m d K L t u c φ ε₀ κd β A W s f g ht hc A0 cb W0 hW
    rep hsmall j F D M D0 M0 bound lower y z fourth H₄ R
  let D' := repN t u rep i
  have hd : D' = u + t - 1 ∨ D' = 0 := by
    dsimp [D']
    rw [repN_cases]
    split <;> simp
  let w := fun σ : Equiv.Perm (Fin n) => (f.rowCut D' σ : ℝ) / √m
  let v := fun σ : Equiv.Perm (Fin n) => lin c (σ • rowPos n m d D' K) / √m
  let v' := fun σ : Equiv.Perm (Fin n) =>
    freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • rowPos n m d D' K)
  let N := fun (σ : Equiv.Perm (Fin n)) x =>
    let Q := freeQ m c (σ • holes n m t) (σ • reps n (u + t - 1))
    let W := matchedWeight j a κ Q
    distinguishedMean δ α' α i Q W x * penalty C₀ x (w σ - x) -
      crossMean C₀ δ α' α i Q W x (w σ)
  let density := tilt n m t u φ
  have mass : dmean n m t u density (fun _ => 1) = 1 := by
    obtain ⟨ρ, _, hρ, _, law⟩ := row_ratio s g (D := 0) (.inr rfl)
    change dmean n m t u (tilt n m t u φ) (fun _ => 1) = 1
    rw [law (fun _ => 1)]
    simpa only [mul_one] using hρ
  have gap : dmean n m t u density (fun σ => (v' σ - v σ) ^ 4) ≤ H₄ := by
    have h := lemma58a_bounded s g ht hc A0 cb rep i (W := min W (1 + √(normSq φ)))
      (le_min W0 (by positivity)) (min_le_right _ _)
      (fun x => le_min (hW x) (wt_le m φ x))
    have he : (fun σ => (v' σ - v σ) ^ 4) = fun σ => (v σ - v' σ) ^ 4 := by
      funext σ
      ring
    rw [he]
    simpa only [H₄, designationGap, Nat.cast_ofNat] using h
  have res : dmean n m t u density (fun σ => (w σ - v σ) ^ 2) ≤ R ^ 2 := by
    have h := tilted_residual_second s g f hd fourth
    change _ ≤ √(√(1 + tiltVariance r κd ε₀ φ) * M) ^ 2
    rw [Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) M0)]
    simpa only [density, w, v, Real.sqrt_sq M0] using h
  have recentre := dmean_recentering (tilt_nonneg g) mass.le v' v w N C0.le
    (Real.sqrt_nonneg _) gap res (fun σ _ =>
      variation ha ha' hκ hκ' (by unfold freeQ; positivity) (hsmall _ _) j (w σ) (v' σ) (v σ))
  rw [dmean_sub] at recentre
  have like := transport_test_observable s g f hd F D0 M0 bound fourth
  have pointwise : dmean n m t u density (fun σ => F (v σ) (w σ)) ≤
      dmean n m t u density (fun σ => N σ (v σ)) :=
    dmean_mono (tilt_nonneg g) fun σ _ => lower _ _ (v σ) (w σ)
  have combined : avg n m (fun σ => F (y σ) (z σ)) ≤
      dmean n m t u density (fun σ => N σ (v' σ)) +
      (C * (√(√H₄) * R + √H₄) + D * (√(tiltVariance r κd ε₀ φ) * M)) := by
    change |dmean n m t u density (fun σ => F (v σ) (w σ)) -
      avg n m (fun σ => F (y σ) (z σ))| ≤ D * (√(tiltVariance r κd ε₀ φ) * M) at like
    linarith only [pointwise, (abs_le.mp like).1, (abs_le.mp recentre).1]
  have scaled := mul_le_mul_of_nonneg_left combined (Real.sqrt_nonneg (m : ℝ))
  rw [mul_add, ← dmean_const_mul] at scaled
  exact scaled

end Nonlinear
