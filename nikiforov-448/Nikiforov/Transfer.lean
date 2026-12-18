module

public import Nikiforov.ResolventBound
public import Nikiforov.Integral

public section
namespace Nikiforov.Balanced

/-- Strict positivity of the normalized spectral transfer sum at every
positive receiving size. Other sizes may coincide or vanish. -/
theorem transfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ) (a b : ι) (hz : ∀ i, 0 ≤ z i) (hy : 0 < z b) (h : z b < z a)
    {p : ℝ} (hp : 2 < p) :
    0 < ∑ i, W z a b i * |lam z i|^(p-2) := by
  rcases lt_or_ge p 4 with h₄ | h₄
  · apply transfer_of_resolvent _ _ hp h₄
    intro t ht
    simpa only [Real.sq_sqrt ht.le] using
      resolvent_pos z (Real.sqrt t) hz a b (Real.sqrt_pos.mpr ht) hy h
  exact high_transfer z a b hz hy h h₄

end Nikiforov.Balanced
