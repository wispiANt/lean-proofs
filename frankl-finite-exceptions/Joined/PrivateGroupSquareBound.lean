module

public import Joined.PrivateGroupGreedyLaw
public import Joined.PrivateGroupJumpBound

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The actual greedy square moment is the independent square moment
plus twice the exact disjoint-rank covariance, up to the cubic width
cost from §24.1. -/
theorem private_group_greedy_square_bound :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L), f.Valid → b.m ≤ a.n →
      6*(M+1) ≤ b.K → 6*(M+1) ≤ b.g →
      9*b.K ≤ b.m → 9*b.g ≤ b.N → K₀ ≤ b.K → 0 < M →
      let D := privateGroupTests f
      let Q : Finset (ℤ × ℤ) := Icc D.low D.high ×ˢ Icc D.low D.high
      |mergedMean D D (fun x => (x : ℝ)^2)-
        independentGroupMean D D (fun x => (x : ℝ)^2)-
        2*Q.sum (fun z : ℤ × ℤ => groupJoint D D false z.1 z.2-groupSurvival D z.1*groupSurvival D z.2)|
        ≤ C*(M : ℝ)^3/b.K := by
  obtain ⟨K₀,C,hC,H⟩ := private_group_jump_bound
  refine ⟨K₀,63*C,by positivity,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀ hM D Q
  have hLo : D.low = -(M : ℤ) := by simp [GroupRankTests.low]
  have hHi : D.high = (M : ℤ) := by simp [GroupRankTests.high]
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hRange (z : ℤ × ℤ) (hz : z ∈ Q) :
      |2*((z.1 : ℝ)+(z.2 : ℝ))-3| ≤ 7*(M : ℝ) := by
    have hZ : z ∈ Icc (-(M : ℤ)) (M : ℤ) ×ˢ Icc (-(M : ℤ)) (M : ℤ) := by
      simpa only [Q,hLo,hHi] using hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hZ
    obtain ⟨ha,hb⟩ := mem_Icc.mp h₁
    obtain ⟨hc,hd⟩ := mem_Icc.mp h₂
    have h₁' : -(M : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast ha
    have h₂' : (z.1 : ℝ) ≤ M := by exact_mod_cast hb
    have h₃' : -(M : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hc
    have h₄' : (z.2 : ℝ) ≤ M := by exact_mod_cast hd
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hJump (z : ℤ × ℤ) (hz : z ∈ Q) :
      |groupJoint D D false z.1 z.2-groupJoint D D true z.1 z.2| ≤ C/b.K := by
    have h : z ∈ Icc (-(M : ℤ)) (M : ℤ) ×ˢ Icc (-(M : ℤ)) (M : ℤ) := by
      simpa only [Q,hLo,hHi] using hz
    exact H f hf hm hKM hgM hKi hgi hK₀ z.1 (mem_product.mp h).1 z.2 (mem_product.mp h).2
  have hId := private_group_merger_identity f hf hm (by omega) (by omega) (fun x => (x : ℝ)^2)
  refine (pair_greedy_square_comparison D D (C/b.K) (7*(M : ℝ))
    (by positivity) (by positivity) hRange hJump hId).trans ?_
  have hCard : Q.card ≤ (3*M)^2 := by
    have h : (Icc D.low D.high).card ≤ 3*M := by
      rw [hLo,hHi,Int.card_Icc]
      apply Int.toNat_le.mpr
      push_cast
      omega
    rw [show Q = Icc D.low D.high ×ˢ Icc D.low D.high from rfl,card_product,sq]
    exact Nat.mul_le_mul h h
  have hCard' : (Q.card : ℝ) ≤ (3*(M : ℝ))^2 := by exact_mod_cast hCard
  calc
    _ ≤ (3*(M : ℝ))^2*(7*(M : ℝ))*(C/b.K) := by gcongr
    _ = _ := by ring

end WindowRanks
