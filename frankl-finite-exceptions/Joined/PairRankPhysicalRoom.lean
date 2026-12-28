module

public import Joined.PairProjectionWindow

@[expose] public section

open Finset Window Filter
open scoped Topology

namespace WindowRanks

/-- The short-cutoff margins make the full first-row search and the
rank remainder physically feasible on every pair aggregate. -/
theorem pair_rank_physical_room {a : Parameters} (b : Split a) (M : ℕ)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (i z : ℤ) (hi : i ∈ Icc (-(M : ℤ)) (M : ℤ))
    (hz : z ∈ Icc (-2*(M : ℤ)) (2*(M : ℤ))) :
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    let k' := ((b.K : ℤ)+(z-i)).toNat
    let l' := ((b.g : ℤ)-(z-i)).toNat
    let K := (2*(b.K : ℤ)+z).toNat
    let G := (2*(b.g : ℤ)-z).toNat
    (k : ℤ) = (b.K : ℤ)+i ∧ (l : ℤ) = (b.g : ℤ)-i ∧
      k+k' = K ∧ l+l' = G ∧ K ≤ b.m ∧ G ≤ b.N ∧
      2 ≤ k' ∧ 0 < l' ∧ (b.K : ℝ)/2 ≤ k' ∧
      (∀ j ∈ Icc (-(M : ℤ)) (M : ℤ), ((b.K : ℤ)+j).toNat ≤ K ∧ ((b.g : ℤ)-j).toNat ≤ G) := by
  intro k l k' l' K G
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hz₁,hz₂⟩ := mem_Icc.mp hz
  have hK : (K : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg (by omega)
  have hG : (G : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg (by omega)
  have hk : (k : ℤ) = (b.K : ℤ)+i := Int.toNat_of_nonneg (by omega)
  have hl : (l : ℤ) = (b.g : ℤ)-i := Int.toNat_of_nonneg (by omega)
  have hk' : (k' : ℤ) = (b.K : ℤ)+(z-i) := Int.toNat_of_nonneg (by omega)
  have hl' : (l' : ℤ) = (b.g : ℤ)-(z-i) := Int.toNat_of_nonneg (by omega)
  have hHalf : (b.K : ℝ)/2 ≤ k' := by
    have H : b.K ≤ 2*k' := by omega
    have H' : (b.K : ℝ) ≤ 2*(k' : ℝ) := by exact_mod_cast H
    linarith
  refine ⟨hk,hl,by omega,by omega,by omega,by omega,by omega,by omega,hHalf,?_⟩
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  exact ⟨by omega,by omega⟩

end WindowRanks
