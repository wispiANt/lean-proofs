module

public import FixedProof.LikelihoodTransport
public import FixedProof.ScoreTransport

@[expose] public section

open Finset Last
open scoped BigOperators Pointwise

namespace Nonlinear

variable {n m d K L r t u : ℕ}

/-- Join the score and law changes for one row. A designation-independent
lower observable is applied only after the recentered score is replaced.
The fourth moment is measured on the uniform central chain. -/
theorem transfer_charge_to_uniform {c φ : Fin n → ℝ} {ε₀ κd β A : ℝ}
    (s : Frame r n t u d m K L) (g : Mildly r n t u m φ ε₀ κd β)
    (f : Test n m d K ((r - 1) * L) L)
    (h2t : 2 ≤ t) (hc : Centred m c) (A0 : 0 < A) (cb : ∀ x, |c x| ≤ A)
    (rep : Finset ℕ) (i : Fin r)
    {aMin aMax C₀ δ α' α : ℝ} (hmin : 0 < aMin) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {a κ : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      (∀ H R, 4 * a * freeQ m c H R ≤ 1 / 2) → ∀ j : Fin r,
      ∀ (p : ℝ → ℝ → ℝ) {D R M : ℝ}, 0 ≤ D → 0 ≤ R → 0 ≤ M →
      (∀ y z, |p y z| ≤ D * (z - y) ^ 2) →
      (∀ H R y z,
        let Q := freeQ m c H R
        let W := matchedWeight j a κ Q
        p y z ≤ distinguishedMean δ α' α i Q W y * penalty C₀ y (z - y) -
          crossMean C₀ δ α' α i Q W y z) →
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
      avg n m (fun σ => ((f.cut σ : ℝ) / √m - lin c (chain m d σ K) / √m) ^ 4) ≤ M ^ 2 →
      let H₄ := 16 * side4 A κd φ c / m ^ 2
      avg n m (fun σ => p (lin c (chain m d σ K) / √m) ((f.cut σ : ℝ) / √m)) ≤
        dmean n m t u (tilt n m t u φ) (fun σ => charge σ (y σ)) +
          C * (√(√H₄) * R + √H₄) +
          D * (√(5 * (10 * (r : ℝ) * κd / ε₀) ^ 2 * normSq φ) * M) := by
  obtain ⟨C, C0, hC⟩ := transport_row_score s g f h2t hc A0 cb rep i
    (aMax := aMax) (α' := α') (α := α) hmin hδ hC₀
  refine ⟨C, C0, ?_⟩
  intro a κ ha ha' hκ hκ' hQ j p D R M hD hR hM hquad hlower z v y charge res fourth H₄
  have hd : repN t u rep i = u + t - 1 ∨ repN t u rep i = 0 := by
    rw [repN_cases]
    split <;> simp
  have alike := transport_test_observable (c := c) s g f hd p hD hM hquad fourth
  have hscore := hC ha ha' hκ hκ' hQ j hR res
  change |dmean n m t u (tilt n m t u φ) (fun σ => charge σ (y σ) - charge σ (v σ))| ≤
    C * (√(√H₄) * R + √H₄) at hscore
  rw [dmean_sub] at hscore
  have pointwise : dmean n m t u (tilt n m t u φ) (fun σ => p (v σ) (z σ)) ≤
      dmean n m t u (tilt n m t u φ) (fun σ => charge σ (v σ)) := by
    apply dmean_mono (tilt_nonneg g)
    intro σ _
    exact hlower (σ • holes n m t) (σ • reps n (u + t - 1)) (v σ) (z σ)
  change |dmean n m t u (tilt n m t u φ) (fun σ => p (v σ) (z σ)) -
    avg n m (fun σ => p (lin c (chain m d σ K) / √m) ((f.cut σ : ℝ) / √m))| ≤ _ at alike
  linarith only [(abs_le.mp alike).1, (abs_le.mp hscore).1, pointwise]

end Nonlinear
