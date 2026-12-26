module

-- Trimmed copy for the unequal-bias theorem: only the general positive-weight lemmas.
-- Adapted from EF.WeightedCover (Apache-2.0). Local dependencies, only biased interfaces.
public import Many.WeightedBall
public import Many.Reversal
public import Many.Sections

@[expose] public section


open Finset
noncomputable section
namespace EF.Weighted
variable {r n t l : ℕ} {q : ℝ} {F G : Family n}

theorem nonneg (hq : 0 < q) (F : Family n) : 0 ≤ weight q F :=
  sum_nonneg fun _ _ => by positivity

theorem positive (hq : 0 < q) (h : F.Nonempty) : 0 < weight q F :=
  sum_pos (fun _ _ => by positivity) h

theorem ne_of_pos (h : 0 < weight q F) : F.Nonempty := by
  by_contra! he
  simp [he,weight] at h

theorem mono (hq : 0 < q) (h : F ⊆ G) : weight q F ≤ weight q G :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem rigid (hq : 0 < q) (h : F ⊆ G) (he : weight q G ≤ weight q F) : F = G := by
  by_contra hn
  have sub : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨h,hn⟩
  have hp := positive hq (sdiff_nonempty.mpr (not_subset.mpr (exists_of_ssubset sub)))
  have e : weight q (G \ F) + weight q F = weight q G := sum_sdiff h
  linarith

def N (q : ℝ) (H : Fin r → Family n) := ∏ i, weight q (H i)

theorem factor_pos {H : Fin r → Family n} (hq : 0 < q) (h : 0 < N q H) (i : Fin r) :
    0 < weight q (H i) :=
  lt_of_le_of_ne (nonneg hq _) (prod_ne_zero_iff.mp h.ne' i (mem_univ i)).symm

end EF.Weighted
