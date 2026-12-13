module

public import SarvateZhang.StarLayer
public import SarvateZhang.ReducedStarLayers
public import SarvateZhang.UniformFillsTwo

@[expose] public section

namespace SarvateZhang

/-- For sizes two modulo six, the lower part of the star range uses only
the ordinary layer and the layer with six fewer colors. -/
theorem countingBound_star_two_low {m n lam : ℕ} (h : OpenClass m n lam)
    (hlarge : 26 ≤ countingBound m n lam) (hwithin : countingBound m n lam ≤ n - 1)
    (hs2 : countingBound m n lam % 6 = 2) (hl : lam % 6 = 5)
    (hupper : m ≤ lam * (countingBound m n lam - 3)) :
    IsMinimum m n lam (countingBound m n lam) := by
  obtain ⟨hp, _, _, hleast⟩ := countingBound_spec h
  set s := countingBound m n lam
  have hn := h.2.2.1
  have hm := h.2.1
  have hEven := hp.1
  have horder := hp.2.1
  have hm1 : m % 6 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, hn, hs2] at horder
    rcases hm with hm | hm <;> simp_all
  let t := s - 4
  have ht4 : t % 6 = 4 := by omega
  have htCost : countingGroupPairs n lam t = t / 2 + 1 := by
    rw [countingGroupPairs_residue hn (by omega), show lam % 3 = 2 by omega,
      show t % 3 = 1 by omega, show t / 2 % 3 = 2 by omega]
  have hlower : lam * (s - 9) < m := by
    by_contra! hlow
    have hbudget : m * countingGroupPairs n lam t ≤ lam * t.choose 2 := by
      rw [htCost]
      have htcount : 2 * (t / 2 + 1) = t + 2 := by omega
      have hprod : (s - 9) * (t + 2) ≤ t * (t - 1) := by
        have ht_sub : t - 1 + 1 = t := by omega
        have hs_sub : s - 9 + 5 = t := by omega
        zify at ht_sub hs_sub ⊢
        nlinarith only [congrArg (fun k : ℤ => k * (t : ℤ)) ht_sub,
          congrArg (fun k : ℤ => k * ((t : ℤ) + 2)) hs_sub, show (0 : ℤ) ≤ t by positivity]
      have hb : 2 * (m * (t / 2 + 1)) ≤ 2 * (lam * t.choose 2) := by
        calc
          _ = m * (t + 2) := by rw [← htcount]; ring
          _ ≤ (lam * (s - 9)) * (t + 2) := Nat.mul_le_mul_right _ hlow
          _ = lam * ((s - 9) * (t + 2)) := by ring
          _ ≤ lam * (t * (t - 1)) := Nat.mul_le_mul_left _ hprod
          _ = _ := by rw [← twice_choose]; ring
      omega
    have hprev : (m * n + t) % 6 = 1 ∨ (m * n + t) % 6 = 3 := by
      rw [Nat.add_mod, Nat.mul_mod, hm1, hn, ht4]
      decide
    exact (by omega : ¬ s ≤ t) (hleast t (by omega) ⟨by omega, hprev, hbudget, Or.inl (by omega)⟩)
  let j := (lam * (s - 3) - m) / 6
  have hmod : (lam * (s - 3) - m) % 6 = 0 := by
    have he : (lam * (s - 3)) % 6 = 1 := by
      rw [Nat.mul_mod, hl, show (s - 3) % 6 = 5 by omega]
    omega
  have hsum (a : ℕ) : a * (s - 3) = a * (s - 9) + 6 * a := by
    have he : s - 3 = (s - 9) + 6 := by omega
    rw [he, Nat.mul_add, Nat.mul_comm a 6]
  have hj : j ≤ lam := by
    have h := hsum lam
    dsimp [j]
    omega
  have heq : (lam - j) * (s - 3) + j * (s - 9) = m := by
    have h := hsum j
    have hj_def : 6 * j + m = lam * (s - 3) := by dsimp [j]; omega
    rw [Nat.sub_mul]
    have hb := Nat.mul_le_mul_right (s - 3) hj
    omega
  have hA := (starPartition_roundRobin hEven (by omega)).nsmul (lam - j)
  have hB := (starPartition_gap_six hEven (by omega)).nsmul j
  have hP : NewPairPartition lam s m (· = .star) := (hA.add hB).cast (by simp; omega) heq
  apply isMinimum_of_works h
  change Works m n lam s
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  have hsize : s + 3 ≤ n := by omega
  exact IsLocalFill.liftIndexBySix (localStarFive_mod_two hs2 hlarge hn hsize)
    (emptyLayer_two hs2 (by omega) hn hsize) (by omega) (by omega)

#print axioms countingBound_star_two_low

end SarvateZhang
