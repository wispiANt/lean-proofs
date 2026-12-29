module

public import GeneralPosition.Packing

@[expose] public section

open Set Module
namespace Cascade
noncomputable section
variable {d r k : ℕ} {X : Finset (Point d)} {x : Point d}
  {A : Fin r → Set (Point d)}

def rowRank (S : Set (Point d)) := d + 1 - S.ncard

def transverse (X : Finset (Point d)) (x : Point d) :=
  d - finrank ℝ (vectorSpan ℝ (cell X x))

theorem Support.rank {S : Set (Point d)} (h : Support x S) :
    finrank ℝ (Point d ⧸ vectorSpan ℝ S) = rowRank S := by
  have he := (vectorSpan ℝ S).finrank_quotient_add_finrank
  rw [show finrank ℝ (Point d) = d by simp [Point]] at he
  rw [rowRank,h.size]
  rw [Nat.add_sub_add_right]
  exact Nat.eq_sub_of_add_eq he

theorem Packing.rank_sum (h : Packing X x A) (hm : dimH (cell X x) = dimH (T X r)) :
    transverse X x ≤ ∑ i, rowRank (A i) := by
  let F := LinearMap.pi (fun i => (vectorSpan ℝ (A i)).mkQ)
  have hk : F.ker = vectorSpan ℝ (cell X x) := by
    simp only [F, LinearMap.ker_pi, Submodule.ker_mkQ, h.directions hm]
  have hr := F.finrank_range_add_finrank_ker
  rw [hk, show finrank ℝ (Point d) = d by simp [Point]] at hr
  have hl := F.range.finrank_le
  rw [Module.finrank_pi_fintype] at hl
  simp_rw [fun i => (h.supp i).rank] at hl
  unfold transverse at *
  omega

theorem Packing.unused (h : Packing X x A) :
    ((X : Set (Point d)) \ ⋃ i, A i).ncard = X.card - ∑ i, (A i).ncard := by
  have hf (i) := X.finite_toSet.subset (h.sub i)
  rw [ncard_sdiff (iUnion_subset h.sub) (finite_iUnion hf), ncard_coe_finset,
    ncard_iUnion_of_finite hf h.disj, finsum_eq_sum_of_fintype]

theorem Packing.pool (h : Packing X x A) (hm : dimH (cell X x) = dimH (T X r)) (hr : 1 ≤ r)
    (hn : (r-1)*(d+1)+k+1 ≤ X.card)
    (hk : finrank ℝ (vectorSpan ℝ (cell X x)) < k) :
    ∃ U ⊆ (X : Set (Point d)) \ ⋃ i, A i,
      U.Finite ∧ U.ncard = (∑ i, rowRank (A i)) - transverse X x + 1 := by
  have he : ∑ i, rowRank (A i) + ∑ i, (A i).ncard = r*(d+1) := by
    rw [← Finset.sum_add_distrib]
    have hb (i) : rowRank (A i) + (A i).ncard = d+1 := by
      have hl := (vectorSpan ℝ (A i)).finrank_le
      rw [show finrank ℝ (Point d) = d by simp [Point]] at hl
      rw [rowRank, (h.supp i).size]
      omega
    simp [hb]
  have ht : r*(d+1) = (r-1)*(d+1)+(d+1) := by
    rw [← Nat.succ_mul, show (r-1).succ = r by omega]
  have hl := h.rank_sum hm
  apply exists_subset_ncard_eq
  rw [h.unused]
  unfold transverse at *
  omega
end
end Cascade
