module

public import FixedProof.PrescribedComparison
public import FixedProof.PinnedMoment

@[expose] public section

open Finset LastTools
open scoped Pointwise

namespace Last.Signs

variable {n m : ℕ} {H R G : Finset (Fin n)}

/-- Conditioning a hole changes only the inside designation, and
conditioning a repeat changes only the outside designation. -/
theorem designation_marginals (p : Prescription)
    (subH : H ⊆ inside n m) (subR : R ⊆ (inside n m)ᶜ)
    (f g : Finset (Fin n) → ℝ) :
    avg n m (fun σ => pin p m G (σ • H) (σ • R) * f (σ • H) * g (σ • R)) =
      smean (inside n m) H.card
        (fun X => (if p = .hole then labelDensity (inside n m) G H.card X else 1) * f X) *
      smean (inside n m)ᶜ R.card
        (fun Y => (if p = .repeatLabel then labelDensity (inside n m)ᶜ G R.card Y else 1) * g Y) := by
  cases p
  · simp only [↓reduceIte, reduceCtorEq, one_mul]
    have eq :
        avg n m (fun σ => pin .hole m G (σ • H) (σ • R) * f (σ • H) * g (σ • R)) =
          avg n m (fun σ => (labelDensity (inside n m) G H.card (σ • H) * f (σ • H)) * g (σ • R)) := by
      refine avg_congr fun σ _ => ?_
      unfold pin designationDensity
      simp only [Prescription.side, card_smul']
    rw [eq]
    let w := fun X => labelDensity (inside n m) G H.card X * f X
    exact (avg_indep subH subR w g).trans
      (congrArg₂ (· * ·) (avg_side (.inl rfl) subH w) (avg_side (.inr rfl) subR g))
  · simp only [↓reduceIte, reduceCtorEq, one_mul]
    have eq :
        avg n m (fun σ => pin .repeatLabel m G (σ • H) (σ • R) * f (σ • H) * g (σ • R)) =
          avg n m (fun σ => f (σ • H) * (labelDensity (inside n m)ᶜ G R.card (σ • R) * g (σ • R))) := by
      refine avg_congr fun σ _ => ?_
      unfold pin designationDensity
      simp only [Prescription.side, card_smul']
      ring
    rw [eq]
    let w := fun Y => labelDensity (inside n m)ᶜ G R.card Y * g Y
    exact (avg_indep subH subR f w).trans
      (congrArg₂ (· * ·) (avg_side (.inl rfl) subH f) (avg_side (.inr rfl) subR w))

end Last.Signs
