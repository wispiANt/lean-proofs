module

public import FixedProof.Greedy.Lemma32

@[expose] public section

open Finset

namespace Last

/-- The same cutoff distribution and all its moments hold for the
uniform designated rows, by the exact cyclic change of outside order. -/
theorem Test.avg_rowCut {r n t u d m K L : ℕ} (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) {D : ℕ} (hD : D ≤ u + t - 1) (g : ℤ → ℝ) :
    avg n m (fun σ => g (f.rowCut D σ)) = avg n m (fun σ => g (f.cut σ)) := by
  obtain ⟨τ, hτ, _, row⟩ := f.exists_row s hD
  calc
    _ = avg n m (fun σ => g (f.cut (σ * τ))) := avg_congr fun σ _ => congrArg g (row σ)
    _ = _ := avg_mul_right hτ (fun σ => g (f.cut σ))

end Last
