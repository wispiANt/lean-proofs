module

public import FixedProof.ConditionedVariation
public import FixedProof.LinearReading
public import FixedProof.Compose.TiltMean
public import FixedProof.Transfer

@[expose] public section

open Finset Last
open scoped BigOperators Pointwise

namespace Nonlinear
noncomputable section

variable {n m d K L r t u : ℕ}

theorem dmean_recentering {g : Finset (Fin n) → Finset (Fin n) → ℝ}
    (hg : ∀ H R, 0 ≤ g H R) (mass : dmean n m t u g (fun _ => 1) ≤ 1)
    (y v z : Equiv.Perm (Fin n) → ℝ) (G : Equiv.Perm (Fin n) → ℝ → ℝ)
    {C R H₄ : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (gap : dmean n m t u g (fun σ => (y σ - v σ) ^ 4) ≤ H₄)
    (res : dmean n m t u g (fun σ => (z σ - v σ) ^ 2) ≤ R ^ 2)
    (variation : ∀ σ ∈ sides n m, |G σ (y σ) - G σ (v σ)| ≤
      C * |y σ - v σ| * (|z σ - v σ| + |y σ - v σ|)) :
    |dmean n m t u g (fun σ => G σ (y σ) - G σ (v σ))| ≤ C * (√(√H₄) * R + √H₄) := by
  let P : sides n m → ℝ := fun σ =>
    g (σ.1 • holes n m t) (σ.1 • reps n (u + t - 1)) / Fintype.card (sides n m)
  have hs (F : Equiv.Perm (Fin n) → ℝ) :
      dmean n m t u g F = ∑ σ : sides n m, P σ * F σ.1 := by
    unfold dmean avg P
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro σ _
    ring
  have h2 : dmean n m t u g (fun σ => (y σ - v σ) ^ 2) ≤ √H₄ := by
    have h := dmean_cs (n := n) (m := m) (t := t) (u := u) hg
      (fun σ => (y σ - v σ) ^ 2) (fun _ => 1)
    simp only [mul_one, one_pow, ← pow_mul] at h
    norm_num at h
    refine (le_abs_self _).trans (h.trans ?_)
    calc
      _ ≤ √H₄ * 1 :=
        mul_le_mul (Real.sqrt_le_sqrt gap) (by simpa using Real.sqrt_le_sqrt mass)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have h := score_replacement (univ : Finset (sides n m)) P
    (fun σ => v σ.1) (fun σ => y σ.1) (fun σ => z σ.1)
    (fun σ a _ => G σ.1 a) hC (fun _ _ => div_nonneg (hg _ _) (by positivity))
    hR (Real.sqrt_nonneg (√H₄))
    (by
      rw [Real.sq_sqrt (Real.sqrt_nonneg H₄)]
      exact (hs (fun σ => (y σ - v σ) ^ 2)).symm.le.trans h2)
    ((hs (fun σ => (z σ - v σ) ^ 2)).symm.le.trans res)
    (fun σ _ => variation σ.1 σ.2)
  rw [hs (fun σ => G σ (y σ) - G σ (v σ))]
  simpa only [Real.sq_sqrt (Real.sqrt_nonneg H₄)] using h

/-- The nonlinear comparison after the score replacement of Lemma 58(a).
The residual bound is the second moment of the original cutoff, at the
true row score under the designated law. -/
theorem transport_row_score {c φ : Fin n → ℝ} {ε₀ κd β A : ℝ}
    (s : Frame r n t u d m K L) (g : Mildly r n t u m φ ε₀ κd β)
    (f : Test n m d K ((r - 1) * L) L)
    (h2t : 2 ≤ t) (hc : Centred m c) (A0 : 0 < A) (cb : ∀ x, |c x| ≤ A)
    (rep : Finset ℕ) (i : Fin r)
    {aMin aMax C₀ δ α' α : ℝ} (hmin : 0 < aMin) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {a κ : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      (∀ H R, 4 * a * freeQ m c H R ≤ 1 / 2) → ∀ j : Fin r,
      ∀ {R : ℝ}, 0 ≤ R →
      let z := fun σ : Equiv.Perm (Fin n) => (f.rowCut (repN t u rep i) σ : ℝ) / √m
      let v := fun σ : Equiv.Perm (Fin n) =>
        lin c (σ • rowPos n m d (repN t u rep i) K) / √m
      let y := fun σ : Equiv.Perm (Fin n) =>
        freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
          (σ • rowPos n m d (repN t u rep i) K)
      let charge := fun (σ : Equiv.Perm (Fin n)) (x : ℝ) =>
        let Q := freeQ m c (σ • holes n m t) (σ • reps n (u + t - 1))
        let W := matchedWeight j a κ Q
        distinguishedMean δ α' α i Q W x * penalty C₀ x (z σ - x) -
          crossMean C₀ δ α' α i Q W x (z σ)
      dmean n m t u (tilt n m t u φ) (fun σ => (z σ - v σ) ^ 2) ≤ R ^ 2 →
      let H₄ := 16 * side4 A κd φ c / m ^ 2
      |dmean n m t u (tilt n m t u φ) (fun σ => charge σ (y σ) - charge σ (v σ))| ≤
        C * (√(√H₄) * R + √H₄) := by
  have hr : 2 ≤ r := by have := s.hr; omega
  obtain ⟨C, C0, hC⟩ := conditioned_charge_variation hr i (aMax := aMax)
    (α' := α') (α := α) hmin hδ hC₀
  refine ⟨C, C0, ?_⟩
  intro a κ ha ha' hκ hκ' hQ j R hR z v y charge res H₄
  have mass : dmean n m t u (tilt n m t u φ) (fun _ => 1) ≤ 1 := by
    obtain ⟨ρ, _, h₁, _, law⟩ := row_ratio s g (D := 0) (.inr rfl)
    rw [law (fun _ => 1)]
    simpa only [mul_one, h₁] using (le_refl (1 : ℝ))
  have gap : dmean n m t u (tilt n m t u φ) (fun σ => (y σ - v σ) ^ 4) ≤ H₄ := by
    have h := Last.lemma58a s g h2t hc A0 cb rep i
    convert h using 1
    apply avg_congr
    intro σ _
    dsimp [y, v]
    ring
  apply dmean_recentering (tilt_nonneg g) mass y v z charge C0.le hR gap res
  intro σ _
  have hQ0 : 0 ≤ freeQ m c (σ • holes n m t) (σ • reps n (u + t - 1)) := by
    unfold freeQ
    positivity
  exact hC ha ha' hκ hκ' hQ0 (hQ _ _) j (z σ) (y σ) (v σ)

end
end Nonlinear
