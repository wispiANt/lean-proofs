module

public import FixedProof.ShiftBound

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m d K L r t u : ℕ}

/-- Finite (18.9) for the actual pinned experiment. The comparison
premise is the prescribed-law output of Proposition 63, before
substituting the exact total score shift. -/
theorem inequality18_9_of_pinned_readout (p : Prescription) (s : Frame r n t u d m K L)
    (ht : 2 ≤ t) (rep : Finset ℕ) (hrep : rep ⊆ range r) (two : rep.card = 2)
    {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (hG₀ : G.Nonempty)
    {c : Fin n → ℝ} (centre : Centred m c)
    {h A ψ weighted κ δ C err uniformError : ℝ}
    (h₀ : 0 ≤ h) (A₀ : 0 ≤ A) (bound : ∀ x, |c x| ≤ A)
    (insideScale : (t : ℝ) ≤ A * h * m)
    (outsideScale : (t : ℝ) + u ≤ A * h * ((n - m : ℕ) : ℝ))
    (hκ₀ : 0 ≤ κ) (hκ : κ ≤ 1)
    (comparison : r * ψ - κ * weighted + (1 - κ) *
      (∑ i ∈ range r, dmean n m t u (pin p m G)
        (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) ≤ C * δ + err)
    (uniform : weighted ≤ uniformError) :
    r * ψ - (1 - κ) * signedMean p G c ≤
      C * δ + err + (1 - κ) * (2 * A ^ 2 * h) + κ * uniformError := by
  exact inequality18_9 hκ₀ hκ comparison
    (pinned_shift_bound p s ht rep hrep two hG hG₀ centre h₀ A₀ bound insideScale outsideScale) uniform

end Last.Signs
