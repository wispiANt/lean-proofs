module

public import SarvateZhang.StarLayer
public import SarvateZhang.ShapeBudget

@[expose] public section

namespace SarvateZhang

theorem choose_two_star (s : ℕ) (hs : s % 2 = 0) (hs4 : 4 ≤ s) :
    s.choose 2 = (s / 2 + 1) * (s - 3) + 3 := by
  have hm : 2 * (s / 2) = s := by omega
  have hh : (2 : ℤ) * (↑(s / 2) : ℤ) = s := by exact_mod_cast hm
  have hcast : 2 * ((s.choose 2 : ℕ) : ℤ) = ↑(s * (s - 1)) := by exact_mod_cast twice_choose s
  have htwice : 2 * ((s.choose 2 : ℕ) : ℤ) = s * ((s : ℤ) - 1) := by
    simpa [Nat.cast_sub (show 1 ≤ s by omega)] using hcast
  have he : ((s.choose 2 : ℕ) : ℤ) = (↑(s / 2) + 1) * ((s : ℤ) - 3) + 3 := by
    nlinarith only [htwice, congrArg (fun x : ℤ => x * ((s : ℤ) - 3)) hh]
  have he' : ((s.choose 2 : ℕ) : ℤ) = ↑((s / 2 + 1) * (s - 3) + 3) := by
    push_cast [Nat.cast_sub (show 3 ≤ s by omega)]
    exact he
  exact_mod_cast he'

/-- A saturated layer and the ordinary index-one layer cover the high end
whenever their allocation counts differ by six per saturated layer. -/
theorem starPartition_high_of_saturated {s m lam : ℕ} (hs : s % 2 = 0) (hs4 : 4 ≤ s)
    (hm : lam * (s - 3) ≤ m) (hmod : (m - lam * (s - 3)) % 6 = 0)
    (hbudget : m * (s / 2 + 1) ≤ lam * s.choose 2)
    (hSat : NewPairPartition (s + 2) s (s * (s - 1)) (· = .star)) :
    NewPairPartition lam s m (· = .star) := by
  let j := (m - lam * (s - 3)) / 6
  have hmj : m = lam * (s - 3) + 6 * j := by dsimp [j]; omega
  have h6 : 6 * (s / 2 + 1) = 3 * (s + 2) := by omega
  have hj : j * (s + 2) ≤ lam := by
    rw [choose_two_star s hs hs4, hmj, Nat.add_mul,
      Nat.mul_add lam ((s / 2 + 1) * (s - 3)) 3] at hbudget
    have hcom : lam * (s - 3) * (s / 2 + 1) = lam * ((s / 2 + 1) * (s - 3)) := by ring
    have he : 6 * j * (s / 2 + 1) = j * (6 * (s / 2 + 1)) := by ring
    rw [hcom, he, h6, show j * (3 * (s + 2)) = 3 * (j * (s + 2)) by ring,
      Nat.mul_comm lam 3] at hbudget
    omega
  have hgroups : s * (s - 1) = (s + 2) * (s - 3) + 6 := by
    zify [show 1 ≤ s by omega, show 3 ≤ s by omega]
    ring
  have hP := (hSat.nsmul j).add ((starPartition_roundRobin hs hs4).nsmul (lam - j * (s + 2)))
  refine hP.cast (by simp; omega) ?_
  rw [hgroups, Nat.mul_add, ← Nat.mul_assoc, Nat.sub_mul, Nat.mul_comm j 6]
  have hz := Nat.mul_le_mul_right (s - 3) hj
  omega

#print axioms starPartition_high_of_saturated

end SarvateZhang
