module

public import SarvateZhang.CountingCongruence
public import SarvateZhang.CountingAttainment
public import SarvateZhang.ReducedMatchingLayer

@[expose] public section

namespace SarvateZhang

/-- The full matching residue above the finite certificate range. -/
theorem countingBound_matching_residue {m n lam : ℕ} (h : OpenClass m n lam)
    (hlarge : 14 ≤ countingBound m n lam)
    (hwithin : countingBound m n lam ≤ n - 1)
    (hs2 : countingBound m n lam % 6 = 2) (hl : lam % 6 = 1) :
    IsMinimum m n lam (countingBound m n lam) := by
  obtain ⟨hp, hpos, _, hleast⟩ := countingBound_spec h
  set s := countingBound m n lam
  have hn := h.2.2.1
  have hm := h.2.1
  have ha := hp.2.1
  have hpairs := hp.2.2.1
  have hm1 : m % 6 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, hn, hs2] at ha
    rcases hm with hm | hm <;> simp_all
  have hmain : countingGroupPairs n lam s = s / 2 := by
    rw [countingGroupPairs_residue hn hwithin, show lam % 3 = 1 by omega,
      show s % 3 = 2 by omega, show s / 2 % 3 = 1 by omega]
    simp
  have hm_upper : m ≤ lam * (s - 1) := by
    rw [hmain] at hpairs
    have hh := Nat.mul_le_mul_left 2 hpairs
    rw [show 2 * (m * (s / 2)) = m * (2 * (s / 2)) by ring,
      show 2 * (s / 2) = s by omega,
      show 2 * (lam * s.choose 2) = lam * (2 * s.choose 2) by ring,
      twice_choose] at hh
    rw [show m * s = s * m by ring, show lam * (s * (s - 1)) = s * (lam * (s - 1)) by ring] at hh
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  let t := s - 4
  have ht4 : t % 6 = 4 := by omega
  have ht3 : t % 3 = 1 := by omega
  have hprev : countingGroupPairs n lam t = t / 2 + 1 := by
    rw [countingGroupPairs_residue hn (by omega), show lam % 3 = 1 by omega,
      ht3, show t / 2 % 3 = 2 by omega]
  have hm_lower : lam * (s - 7) ≤ m := by
    by_contra! htooSmall
    have hcost : m * countingGroupPairs n lam t ≤ lam * t.choose 2 := by
      rw [hprev]
      have htcount : 2 * (t / 2 + 1) = t + 2 := by omega
      have hprod : (s - 7) * (t + 2) ≤ t * (t - 1) := by
        have ht_sub : t - 1 + 1 = t := by omega
        have hs_sub : s - 7 + 3 = t := by omega
        have hdiff : t * (t - 1) = (s - 7) * (t + 2) + 6 := by
          zify at ht_sub hs_sub ⊢
          nlinarith only [congrArg (fun k : ℤ => k * (t : ℤ)) ht_sub,
            congrArg (fun k : ℤ => k * ((t : ℤ) + 2)) hs_sub]
        omega
      have hb : 2 * (m * (t / 2 + 1)) ≤ 2 * (lam * t.choose 2) := by
        calc
          _ = m * (t + 2) := by rw [← htcount]; ring
          _ ≤ (lam * (s - 7)) * (t + 2) := Nat.mul_le_mul_right _ htooSmall.le
          _ = lam * ((s - 7) * (t + 2)) := by ring
          _ ≤ lam * (t * (t - 1)) := Nat.mul_le_mul_left _ hprod
          _ = _ := by rw [← twice_choose]; ring
      omega
    have horder : (m * n + t) % 6 = 1 ∨ (m * n + t) % 6 = 3 := by
      rw [Nat.add_mod, Nat.mul_mod, hm1, hn, ht4]
      decide
    exact (by omega : ¬s ≤ t) (hleast t (by omega) ⟨by omega, horder, hcost, Or.inl (by omega)⟩)
  let j := (lam * (s - 1) - m) / 6
  have hmod : (lam * (s - 1) - m) % 6 = 0 := by
    have he : (lam * (s - 1)) % 6 = 1 := by
      rw [Nat.mul_mod, hl, show (s - 1) % 6 = 1 by omega]
    omega
  have hj_def : 6 * j + m = lam * (s - 1) := by dsimp [j]; omega
  have hj : j ≤ lam := by
    have he : lam * (s - 1) = lam * (s - 7) + 6 * lam := by
      have hs : s - 1 = s - 7 + 6 := by omega
      rw [hs, Nat.mul_add, Nat.mul_comm lam 6]
    omega
  have heq : (lam - j) * (s - 1) + j * (s - 7) = m := by
    have ha : j * (s - 1) = j * (s - 7) + 6 * j := by
      have hs : s - 1 = s - 7 + 6 := by omega
      rw [hs, Nat.mul_add, Nat.mul_comm j 6]
    rw [Nat.sub_mul]
    have hb := Nat.mul_le_mul_right (s - 1) hj
    omega
  have heven := hp.1
  have hpart := matchingPartition_of_reduced_layer heven (by omega) hj
    (matchingPartition_reduced heven (by omega))
  apply isMinimum_of_works h
  change Works m n lam s
  exact works_of_matchingPartition hs2 (by omega) hn (by omega) hl (hpart.cast rfl heq)

#print axioms countingBound_matching_residue

end SarvateZhang
