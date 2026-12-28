module

public import FixedProof.RowGeometry

@[expose] public section

open Finset

namespace Last.Signs

variable {n m d K L r t u : ℕ}

/-- Actual zero-rank row geometry for the two prescribed statuses. -/
theorem designation_positions (s : Frame r n t u d m K L)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) :
    Disjoint (rowPos n m d D K) (holes n m t) ∧
      (Disjoint (rowPos n m d D K) (reps n (u + t - 1)) ∨
        reps n (u + t - 1) ⊆ rowPos n m d D K) := by
  have hm := s.hm
  have hN := s.mn
  have hk := s.hK
  have hBd := s.Bd
  have hN' := s.N3'
  have rK : K ≤ r * K := by have := s.hr; simpa only [one_mul] using Nat.mul_le_mul_right K (show 1 ≤ r by omega)
  have hd : D ≤ u + t - 1 := by omega
  constructor
  · refine disjoint_left.mpr fun x row hole => ?_
    simp only [rowPos, holes, mem_filter, mem_univ, true_and] at row hole
    omega
  · rcases hD with hd' | hd'
    · refine .inr fun x hx => ?_
      simp only [rowPos, reps, mem_filter, mem_univ, true_and] at hx ⊢
      omega
    · refine .inl (disjoint_left.mpr fun x row rep => ?_)
      simp only [rowPos, reps, mem_filter, mem_univ, true_and] at row rep
      have := x.isLt
      omega

end Last.Signs
