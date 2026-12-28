module

public import Joined.ArtificialRankRounding

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_round_clip (b z L : ℤ) (hb : 0 < b) (hl : - (b*L) < z) (ht : z ≤ b*L) :
    let i := (z+b-1)/b
    i ∈ Ioc (-L) L ∧ z ≤ b*i ∧ b*i < z+b ∧ b*i ≤ b*L := by
  intro i
  have hdiv := Int.ediv_mul_add_emod (z+b-1) b
  have h₀ := Int.emod_nonneg (z+b-1) (ne_of_gt hb)
  have h₁ := Int.emod_lt_of_pos (z+b-1) hb
  change i*b + (z+b-1)%b = z+b-1 at hdiv
  rw [mul_comm i] at hdiv
  have hi : -L < i := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left hn hb.le
    rw [mul_neg] at h
    omega
  have hj : i ≤ L := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left (show L+1 ≤ i by omega) hb.le
    rw [mul_add,mul_one] at h
    omega
  exact ⟨mem_Ioc.mpr ⟨hi,hj⟩,by omega,by omega,mul_le_mul_of_nonneg_left hj hb.le⟩

end Window.Pairs
