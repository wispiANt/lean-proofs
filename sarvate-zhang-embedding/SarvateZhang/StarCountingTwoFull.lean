module

public import SarvateZhang.StarCountingTwo
public import SarvateZhang.StarHighLayers
public import SarvateZhang.SaturatedStar

@[expose] public section

namespace SarvateZhang

/-- Counting-bound attainment in the full large star residue with sizes
two modulo six and index five modulo six. -/
theorem countingBound_star_two {m n lam : ℕ} (h : OpenClass m n lam)
    (hlarge : 26 ≤ countingBound m n lam) (hwithin : countingBound m n lam ≤ n - 1)
    (hs2 : countingBound m n lam % 6 = 2) (hl : lam % 6 = 5) :
    IsMinimum m n lam (countingBound m n lam) := by
  by_cases hlo : m ≤ lam * (countingBound m n lam - 3)
  · exact countingBound_star_two_low h hlarge hwithin hs2 hl hlo
  obtain ⟨hp, _, _, _⟩ := countingBound_spec h
  set s := countingBound m n lam
  have hn := h.2.2.1
  have hm := h.2.1
  have heven := hp.1
  have horder := hp.2.1
  have hm1 : m % 6 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, hn, hs2] at horder
    rcases hm with hm | hm <;> simp_all
  have hmod : (m - lam * (s - 3)) % 6 = 0 := by
    have he : (lam * (s - 3)) % 6 = 1 := by
      rw [Nat.mul_mod, hl, show (s - 3) % 6 = 5 by omega]
    omega
  have hb := hp.2.2.1
  rw [countingGroupPairs_two_mod_five hn hs2 hl hwithin] at hb
  have hP := starPartition_high_of_saturated heven (by omega) (by omega) hmod hb
    (starPartition_saturated heven (by omega))
  apply isMinimum_of_works h
  change Works m n lam s
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  have hsize : s + 3 ≤ n := by omega
  exact IsLocalFill.liftIndexBySix (localStarFive_mod_two hs2 hlarge hn hsize)
    (emptyLayer_two hs2 (by omega) hn hsize) (by omega) (by omega)

#print axioms countingBound_star_two

end SarvateZhang
