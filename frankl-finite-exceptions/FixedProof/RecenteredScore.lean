module

public import FixedProof.ScoreGapEstimate
public import FixedProof.PrescribedComparison

@[expose] public section

open Finset

namespace Last.Signs

variable {n m d K L r t u : ℕ}

/-- Lemma 58(b) for a prescribed designation, in terms of the fourth
moment of the score gap and the residual on the ordinary uniform chain. -/
theorem prescribed_score_replacement (p : Prescription) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) {D : ℕ} (hD : D = u + t - 1 ∨ D = 0)
    {G : Finset (Fin n)} (sub : G ⊆ p.side n m) (nonempty : G.Nonempty)
    (T Y Z : (Clip r L → Finset (Fin n)) → ℝ) (Y' : Equiv.Perm (Fin n) → ℝ)
    (f : ℝ → ℝ) {C M J W E : ℝ} (C₀ : 0 ≤ C)
    (hf : ∀ x y, |f x - f y| ≤ C * |x - y| * (|x - y| + 2 * |y|))
    (hT : dmean n m t u (pin p m G) (fun σ => T (rowSets n m d K L r D σ) ^ 2) ≤ M)
    (hY : dmean n m t u (pin p m G) (fun σ => Y (rowSets n m d K L r D σ) ^ 4) ≤ J)
    (hW : dmean n m t u (pin p m G) (fun σ =>
      (Y' σ - Y (rowSets n m d K L r D σ)) ^ 4) ≤ W)
    (hE : avg n m (fun σ =>
      (T (chainSets n m d K L r σ) * f (Y (chainSets n m d K L r σ)) -
        f 0 * Z (chainSets n m d K L r σ)) ^ 2) ≤ E) :
    |dmean n m t u (pin p m G) (fun σ => T (rowSets n m d K L r D σ) * f (Y' σ)) -
      avg n m (fun σ => T (chainSets n m d K L r σ) * f (Y (chainSets n m d K L r σ))) -
      f 0 * (dmean n m t u (pin p m G) (fun σ => Z (rowSets n m d K L r D σ)) -
        avg n m (fun σ => Z (chainSets n m d K L r σ)))| ≤
      √M * √(C ^ 2 * (2 * W + 8 * (√J * √W))) + √(5 * (r : ℝ) / G.card) * √E := by
  let A₁ := dmean n m t u (pin p m G) (fun σ => T (rowSets n m d K L r D σ) * f (Y' σ))
  let A₂ := dmean n m t u (pin p m G)
    (fun σ => T (rowSets n m d K L r D σ) * f (Y (rowSets n m d K L r D σ)))
  let A₃ := avg n m (fun σ => T (chainSets n m d K L r σ) * f (Y (chainSets n m d K L r σ)))
  let a := f 0 * (dmean n m t u (pin p m G) (fun σ => Z (rowSets n m d K L r D σ)) -
    avg n m (fun σ => Z (chainSets n m d K L r σ)))
  have hg := (pin_probability p s ht sub nonempty).1
  have scoreGap : |A₁ - A₂| ≤ √M * √(C ^ 2 * (2 * W + 8 * (√J * √W))) :=
    dmean_test_gap hg _ _ Y' f C₀ hf hT hY hW
  have residual : |A₂ - A₃ - a| ≤ √(5 * (r : ℝ) / G.card) * √E :=
    prescribed_residual p s ht hD sub nonempty (fun X => T X * f (Y X)) Z hE
  change |A₁ - A₃ - a| ≤ _
  rw [show A₁ - A₃ - a = (A₁ - A₂) + (A₂ - A₃ - a) by ring]
  exact (abs_add_le _ _).trans (add_le_add scoreGap residual)

end Last.Signs
