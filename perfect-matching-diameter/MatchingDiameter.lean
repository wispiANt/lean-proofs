module

public import MatchingDiameter.Fidelity
public import MatchingDiameter.Small

@[expose] public section

/-! # Diameter of perfect matching relations

The main theorems are `MatchingDiameter.switch_largest`, `MatchingDiameter.bounds`,
`MatchingDiameter.strict_bound` and `MatchingDiameter.maximizers`; `Solution.lean` restates them
under the names of `Challenge.lean`.
-/

namespace MatchingDiameter
variable {n : ℕ} {μ : Nat.Partition n}

/-- Uniform Θ(n/r) with an explicit ceiling and a division-free lower estimate. -/
theorem diameter_scale (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    n ≤ 2 * ((X μ).diam * rank μ) ∧ (X μ).diam ≤ 4 * ceil n (rank μ) := by
  have hr := rank_pos hm
  have hq := capacity_pos hm
  have h1 := (ceil_spec (n-1) _ hr).trans (Nat.mul_le_mul_right _ (diameter_lower hn hm))
  refine ⟨by omega,(uniform_upper hm).trans (Nat.mul_le_mul_left _ ?_)⟩
  obtain ⟨s,hs⟩ := realize μ
  have h := len_capacity s
  rw [hs,len_eq hs] at h
  have h2 := (ceil_spec n _ hr).trans (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc] at h2
  apply (Nat.div_le_iff_le_mul hq).mpr
  unfold capacity at *
  omega
end MatchingDiameter
