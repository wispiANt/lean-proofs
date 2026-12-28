module

public import FixedProof.Last.Cutoff

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

/-- The block baseline on the clipped interval contributes exactly the
dummy offset. Thus the centrally paired rank discrepancy is the
covariance with the original cutoff of Lemma 61. -/
theorem cutoff_pairing {r n m d K L : ℕ} (F : Finset (Finset (Fin n)))
    (Z : Equiv.Perm (Fin n) → ℝ) :
    let B := (r - 1) * L
    (∑ j ∈ Ioc (-(B : ℤ)) (L : ℤ), avg n m (fun σ =>
      (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) * Z σ)) =
      avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * Z σ) := by
  let B := (r - 1) * L
  let J := Ioc (-(B : ℤ)) (L : ℤ)
  change (∑ j ∈ J, avg n m (fun σ =>
    (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) * Z σ)) = _
  rw [← avg_sum]
  apply avg_congr
  intro σ _
  rw [← sum_mul, sum_sub_distrib]
  congr 1
  have baseline : (∑ j ∈ J, (if j ≤ 0 then (1 : ℝ) else 0)) = B := by
    rw [← sum_filter]
    have S : J.filter (fun j => j ≤ 0) = Ioc (-(B : ℤ)) 0 := by
      ext j
      simp only [J, mem_filter, mem_Ioc]
      omega
    rw [S, sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc]
    simp only [zero_sub, neg_neg, Int.toNat_natCast]
  rw [baseline]
  unfold cutoff
  push_cast
  simp only [← Nat.cast_mul]
  change (∑ j ∈ J, ind F (chain m d σ (rank K j))) - B =
    -(B : ℝ) + ((J.filter fun j => chain m d σ (rank K j) ∈ F).card : ℝ)
  unfold ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  ring

end Last
