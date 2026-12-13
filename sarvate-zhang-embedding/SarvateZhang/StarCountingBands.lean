module

public import SarvateZhang.StarLowLayers
public import SarvateZhang.StarHighLayers
public import SarvateZhang.SaturatedStar

@[expose] public section

namespace SarvateZhang

/-- Failure of the immediately preceding admissible size excludes a
group count at or below lam * (s - 9). -/
theorem countingBound_groups_gt_lowerBand {m n lam : ℕ} (h : OpenClass m n lam)
    (hlarge : 26 ≤ countingBound m n lam) (hwithin : countingBound m n lam ≤ n - 1) :
    lam * (countingBound m n lam - 9) < m := by
  obtain ⟨hp, _, _, hleast⟩ := countingBound_spec h
  set s := countingBound m n lam
  have hn := h.2.2.1
  obtain ⟨t, ht, htmod⟩ : ∃ t, (t = s - 2 ∨ t = s - 4) ∧
      ((m * n + t) % 6 = 1 ∨ (m * n + t) % 6 = 3) := by
    rcases hp.2.1 with h1 | h3
    · refine ⟨s - 4, Or.inr rfl, Or.inr ?_⟩
      omega
    · refine ⟨s - 2, Or.inl rfl, Or.inl ?_⟩
      omega
  have htEven : t % 2 = 0 := by have := hp.1; rcases ht with he | he <;> omega
  have ht22 : 22 ≤ t := by rcases ht with he | he <;> omega
  have hts : t < s := by rcases ht with he | he <;> omega
  have hEt : countingGroupPairs n lam t ≤ t / 2 + 2 := by
    rw [countingGroupPairs_residue hn (by omega)]
    omega
  by_contra! hlow
  have hprod : (s - 9) * (t + 4) ≤ t * (t - 1) := by
    have hst : s - 9 ≤ t - 5 := by rcases ht with he | he <;> omega
    apply (Nat.mul_le_mul_right _ hst).trans
    zify [show 5 ≤ t by omega, show 1 ≤ t by omega]
    nlinarith
  have hbudget : m * countingGroupPairs n lam t ≤ lam * t.choose 2 := by
    have hb : 2 * (m * (t / 2 + 2)) ≤ 2 * (lam * t.choose 2) := by
      have h2 : 2 * (t / 2 + 2) = t + 4 := by omega
      calc
        _ = m * (t + 4) := by rw [← h2]; ring
        _ ≤ (lam * (s - 9)) * (t + 4) := Nat.mul_le_mul_right _ hlow
        _ = lam * ((s - 9) * (t + 4)) := by ring
        _ ≤ lam * (t * (t - 1)) := Nat.mul_le_mul_left _ hprod
        _ = _ := by rw [← twice_choose]; ring
    exact (Nat.mul_le_mul_left m hEt).trans (by omega)
  exact (by omega : ¬s ≤ t) (hleast t (by omega) ⟨htEven, htmod, hbudget, Or.inl (by omega)⟩)

/-- The ordinary layer and the gap-six layer exhaust the lower range
when the deficit is a multiple of six. -/
theorem starPartition_low_mod_six {m s lam : ℕ} (hs : s % 2 = 0) (hs16 : 16 ≤ s)
    (hm : m ≤ lam * (s - 3)) (hlow : lam * (s - 9) ≤ m)
    (hmod : (lam * (s - 3) - m) % 6 = 0) :
    NewPairPartition lam s m (· = .star) := by
  let j := (lam * (s - 3) - m) / 6
  have hj_def : 6 * j + m = lam * (s - 3) := by dsimp [j]; omega
  have hsum (a : ℕ) : a * (s - 3) = a * (s - 9) + 6 * a := by
    rw [show s - 3 = (s - 9) + 6 by omega, Nat.mul_add, Nat.mul_comm a 6]
  have hj : j ≤ lam := by have := hsum lam; omega
  have heq : (lam - j) * (s - 3) + j * (s - 9) = m := by
    have h := hsum j
    rw [Nat.sub_mul]
    have hb := Nat.mul_le_mul_right (s - 3) hj
    omega
  have hA := (starPartition_roundRobin hs (by omega)).nsmul (lam - j)
  have hB := (starPartition_gap_six hs hs16).nsmul j
  exact (hA.add hB).cast (by simp; omega) heq

/-- At sizes zero modulo six and index five modulo six, the new-pair
partition is available on both sides of the ordinary star layer. -/
theorem countingBound_star_zero_partition {m n lam : ℕ} (h : OpenClass m n lam)
    (hlarge : 30 ≤ countingBound m n lam) (hwithin : countingBound m n lam ≤ n - 1)
    (hs0 : countingBound m n lam % 6 = 0) (hl : lam % 6 = 5) :
    NewPairPartition lam (countingBound m n lam) m (· = .star) := by
  have hlow := countingBound_groups_gt_lowerBand h (by omega) hwithin
  have hp := (countingBound_spec h).1
  set s := countingBound m n lam
  have hn := h.2.2.1
  have hm := h.2.1
  have heven := hp.1
  have horder := hp.2.1
  have hm3 : m % 6 = 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hn, hs0] at horder
    rcases hm with hm | hm <;> simp_all
  have hbase : (lam * (s - 3)) % 6 = 3 := by
    rw [Nat.mul_mod, hl, show (s - 3) % 6 = 3 by omega]
  by_cases hb : m ≤ lam * (s - 3)
  · exact starPartition_low_mod_six heven (by omega) hb (by omega) (by omega)
  have hbudget := hp.2.2.1
  rw [countingGroupPairs_zero_mod_five hn hs0 hl hwithin] at hbudget
  exact starPartition_high_of_saturated heven (by omega) (by omega) (by omega) hbudget
    (starPartition_saturated heven (by omega))

#print axioms countingBound_star_zero_partition

end SarvateZhang
