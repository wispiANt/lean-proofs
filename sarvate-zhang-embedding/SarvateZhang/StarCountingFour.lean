module

public import SarvateZhang.StarCountingBands
public import SarvateZhang.StarIndexTwoFour
public import SarvateZhang.FillsFour

@[expose] public section

namespace SarvateZhang

/-- The primitive saturated star layer adds two allocations beyond the
ordinary count per copy. -/
theorem starPartition_high_of_primitive {s m lam : ℕ} (hs : s % 6 = 4) (hs28 : 28 ≤ s)
    (hm : lam * (s - 3) ≤ m) (hpar : m % 2 = (lam * (s - 3)) % 2)
    (hbudget : m * (s / 2 + 1) ≤ lam * s.choose 2)
    (hSat : NewPairPartition ((s+2)/3) s (s*((s-1)/3)) (· = .star)) :
    NewPairPartition lam s m (· = .star) := by
  let i := (s+2)/3
  let j := (m - lam * (s - 3))/2
  have hmj : m = lam * (s - 3) + 2*j := by dsimp [j]; omega
  have hi : 3*i = s+2 := by omega
  have hji : j*i ≤ lam := by
    rw [choose_two_star s (by omega) (by omega), hmj, Nat.add_mul, Nat.mul_add lam ((s / 2 + 1) * (s - 3)) 3] at hbudget
    have h₁ : lam * (s - 3) * (s / 2 + 1) = lam * ((s / 2 + 1) * (s - 3)) := by ring
    have h₂ : 2*j * (s/2+1) = 3*(j*i) := by
      calc
        _ = j*(2*(s/2+1)) := by ring
        _ = j*(3*i) := by congr 1; omega
        _ = _ := by ring
    rw [h₁,h₂,Nat.mul_comm lam 3] at hbudget
    omega
  have hgroups : s*((s-1)/3) = i*(s-3)+2 := by
    have hz : (s-1)/3 = i-1 := by omega
    have hi₁ : 1 ≤ i := by omega
    rw [hz, Nat.mul_sub, Nat.mul_one, Nat.mul_comm s i]
    have hsum : i*s = i*(s-3)+3*i := by
      rw [Nat.mul_comm 3 i, ← Nat.mul_add, show s-3+3=s by omega]
    omega
  have hSat' := hSat.cast (show (s+2)/3 = i from rfl) hgroups
  have hP := (hSat'.nsmul j).add
    ((starPartition_roundRobin (by omega : s % 2 = 0) (by omega : 4 ≤ s)).nsmul (lam-j*i))
  refine hP.cast (by omega) ?_
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.sub_mul, Nat.mul_comm j 2]
  have := Nat.mul_le_mul_right (s-3) hji
  omega

/-- Any new-pair partition by stars at this size extends to an embedding
at the actual odd index. -/
theorem countingBound_four_of_partition {m n lam : ℕ} (h : OpenClass m n lam)
    (hs : countingBound m n lam % 6 = 4) (hlarge : 28 ≤ countingBound m n lam)
    (hwithin : countingBound m n lam ≤ n-1)
    (hP : NewPairPartition lam (countingBound m n lam) m (· = .star)) :
    IsMinimum m n lam (countingBound m n lam) := by
  have hn := h.2.2.1
  have hl := h.2.2.2
  let s := countingBound m n lam
  have hsize : s+1 ≤ n := by dsimp [s]; omega
  have hnv : (n+s) % 6 = 1 ∨ (n+s) % 6 = 3 := by dsimp [s]; omega
  apply isMinimum_of_works h
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact oddStarFill hs (by omega) hnv hsize (by omega) (emptyLayer_four hs hn hsize)

theorem countingBound_star_four_of_layers {m n lam : ℕ} (h : OpenClass m n lam)
    (hs : countingBound m n lam % 6 = 4) (hlarge : 28 ≤ countingBound m n lam)
    (hwithin : countingBound m n lam ≤ n-1) (hl : 5 ≤ lam)
    (h₁ : let s := countingBound m n lam
      NewPairPartition 2 s (2*(s-4)) (· = .star))
    (hSat : let s := countingBound m n lam
      NewPairPartition ((s+2)/3) s (s*((s-1)/3)) (· = .star)) :
    IsMinimum m n lam (countingBound m n lam) := by
  let s := countingBound m n lam
  have hn := h.2.2.1
  have hmod := h.2.2.2
  have hm := h.2.1
  have hpar : m % 2 = (lam*(s-3)) % 2 := by
    rw [Nat.mul_mod, show (s-3) % 2 = 1 by omega]
    omega
  apply countingBound_four_of_partition h hs hlarge hwithin
  by_cases hb : m ≤ lam*(s-3)
  · exact starPartition_low_of_two_layers (by omega) hlarge hl hb
      (countingBound_groups_gt_lowerBand h (by omega) hwithin) hpar h₁
      (starPartition_indexTwo_four hs hlarge)
  · have hbudget := (countingBound_spec h).1.2.2.1
    rw [countingGroupPairs_residue hn hwithin] at hbudget
    have hsm : s % 3 = 1 := by omega
    have hsd : (s/2) % 3 = 2 := by omega
    change m * (s/2 + (3 - ((lam % 3) * ((1+2*(s % 3)) % 3) + s/2 % 3) % 3) % 3) ≤ _ at hbudget
    norm_num [hsm,hsd] at hbudget
    exact starPartition_high_of_primitive (s := s) hs hlarge (Nat.le_of_lt (Nat.lt_of_not_ge hb)) hpar hbudget hSat

#print axioms countingBound_star_four_of_layers

end SarvateZhang
