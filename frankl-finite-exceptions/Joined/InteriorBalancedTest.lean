module

public import Joined.InteriorBalancedProjection
public import Joined.InteriorTestMoment

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators

namespace WindowSlices

private def pairAt {m b : ℕ} (labels : Fin b × Bool ↪ Fin m) (i : Fin b) :
    Fin 1 × Bool ↪ Fin m :=
  ⟨fun a => labels (i,a.2), fun a d h =>
    Prod.ext (Subsingleton.elim a.1 d.1) (congrArg (fun p : Fin b × Bool => p.2) (labels.injective h))⟩

private theorem balanced_member_in_assigned_block {m k b : ℕ} (hb : 0 < b)
    (X : BlockRows m k b hb) {i : Fin b} {a : Fin m} (ha : a ∈ balancedBlock m b hb i) :
    a ∈ (assembleBlockRow X).val ↔ a ∈ (X i).val := by
  classical
  change a ∈ univ.biUnion (fun j => (X j).val) ↔ _
  constructor
  · intro hX
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hX
    have haj := (mem_powersetCard.mp (X j).property).1 hj
    have hji : j = i := ((mem_balanced_block_iff hb a j).mp haj).symm.trans
      ((mem_balanced_block_iff hb a i).mp ha)
    rwa [← hji]
  · intro hX
    exact mem_biUnion.mpr ⟨i,mem_univ _,hX⟩

/-- When every prescribed pair lies in its assigned block, the alternating
test keeps a fixed fraction of its ambient normalized second moment. -/
theorem balanced_test_moment_compare {m k b : ℕ} (hb : 0 < b)
    (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m) (labels : Fin b × Bool ↪ Fin m)
    (hl : ∀ i t, labels (i,t) ∈ balancedBlock m b hb i) :
    (1/30 : ℝ)^b * ms (univ : Finset (Fin m)) k (alternatingTest labels) ≤
      (𝔼 X : BlockRows m k b hb, (alternatingTest labels (assembleBlockRow X).val)^2) := by
  classical
  let S (i : Fin b) := (balancedBlock m b hb i).powersetCard (balancedPart k b i)
  let f (i : Fin b) (X : S i) : ℝ := alternatingTest (pairAt labels i) X.val
  have he (X : BlockRows m k b hb) :
      alternatingTest labels (assembleBlockRow X).val = ∏ i, f i (X i) := by
    unfold alternatingTest
    refine prod_congr rfl fun i _ => ?_
    have ht := balanced_member_in_assigned_block hb X (hl i true)
    have hf := balanced_member_in_assigned_block hb X (hl i false)
    simp only [f,alternatingTest,Fin.prod_univ_one,pairDifference]
    change sliceBit (assembleBlockRow X).val (labels (i,true)) -
      sliceBit (assembleBlockRow X).val (labels (i,false)) =
        sliceBit (X i).val (labels (i,true)) - sliceBit (X i).val (labels (i,false))
    simp [sliceBit,ht,hf]
  have hd (i : Fin b) : balancedPart k b i < (balancedBlock m b hb i).card := by
    rw [balanced_block_card]
    exact (balanced_slice_fractions hlarge hhalf i).2.1
  have hp (i : Fin b) : (4/15 : ℝ) * ((k : ℝ)/m) ≤ 𝔼 X : S i, (f i X)^2 := by
    obtain ⟨hpos,_,hmax,hmin,_⟩ := balanced_slice_fractions hlarge hhalf i
    have ht := pair_test_moment_lower (pairAt labels i) (fun a => hl i a.2)
      hpos (hd i) (by simpa only [balanced_block_card] using hmax)
    have hmean : (𝔼 X : S i, (f i X)^2) =
        ms (balancedBlock m b hb i) (balancedPart k b i) (alternatingTest (pairAt labels i)) := by
      rw [ms_apply,expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,Fintype.card_coe]
      change (∑ X : S i, (alternatingTest (pairAt labels i) X.val)^2) / _ = _
      have hh := Finset.sum_coe_sort (S i) (fun Y => (alternatingTest (pairAt labels i) Y)^2)
      exact congrArg (fun x : ℝ => x / ((S i).card : ℝ)) hh
    rw [hmean]
    refine le_trans ?_ ht
    rw [balanced_block_card]
    linarith only [hmin]
  have hprod : (𝔼 X : BlockRows m k b hb, (∏ i, f i (X i))^2) =
      ∏ i, 𝔼 X : S i, (f i X)^2 := by
    simp only [← prod_pow,expect_eq_sum_div_card,card_univ,Fintype.card_pi,Nat.cast_prod]
    have hx := Fintype.prod_sum (fun i (x : S i) => (f i x)^2)
    rw [show (∑ X : BlockRows m k b hb, ∏ i, (f i (X i))^2) =
      (∏ i, ∑ X : S i, (f i X)^2) from hx.symm,prod_div_distrib]
  simp_rw [he]
  rw [hprod]
  calc
    _ ≤ (1/30 : ℝ)^b * (8*((k : ℝ)/m))^b := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [card_univ,Fintype.card_fin] using
        (alternating_test_moment_upper labels (fun _ => mem_univ _) (by simpa using hhalf)
          (by omega) (by simpa using (show 0 < m by omega)))
    _ = ((4/15 : ℝ)*((k : ℝ)/m))^b := by
      rw [← mul_pow]
      congr 1
      ring
    _ = ∏ _ : Fin b, (4/15 : ℝ)*((k : ℝ)/m) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hp i)

/-- Favorable placements make the alternating test an actual vector in
the range of the conditional tensor projection. -/
theorem balanced_project_alternating {m k b : ℕ} (hb : 0 < b)
    (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m) (labels : Fin b × Bool ↪ Fin m)
    (hl : ∀ i t, labels (i,t) ∈ balancedBlock m b hb i) (X : BlockRows m k b hb) :
    (∑ Y : BlockRows m k b hb,
      tensorKernel (balancedProjectionKernel (k := k) hb) X Y *
        alternatingTest labels (assembleBlockRow Y).val) =
      alternatingTest labels (assembleBlockRow X).val := by
  let S (i : Fin b) := (balancedBlock m b hb i).powersetCard (balancedPart k b i)
  let f (i : Fin b) (Y : S i) : ℝ := alternatingTest (pairAt labels i) Y.val
  have he (Y : BlockRows m k b hb) :
      alternatingTest labels (assembleBlockRow Y).val = ∏ i, f i (Y i) := by
    unfold alternatingTest
    refine prod_congr rfl fun i _ => ?_
    have ht := balanced_member_in_assigned_block hb Y (hl i true)
    have hf := balanced_member_in_assigned_block hb Y (hl i false)
    simp only [f,alternatingTest,Fin.prod_univ_one,pairDifference]
    change sliceBit (assembleBlockRow Y).val (labels (i,true)) -
      sliceBit (assembleBlockRow Y).val (labels (i,false)) =
        sliceBit (Y i).val (labels (i,true)) - sliceBit (Y i).val (labels (i,false))
    simp [sliceBit,ht,hf]
  simp_rw [he]
  rw [tensor_kernel_product_score]
  refine prod_congr rfl fun i _ => ?_
  let I := balancedBlock m b hb i
  let r := balancedPart k b i
  let u : I := ⟨labels (i,true),hl i true⟩
  let v : I := ⟨labels (i,false),hl i false⟩
  have hr : r ≤ I.card := by
    unfold r I
    rw [balanced_block_card]
    exact (balanced_slice_fractions hlarge hhalf i).2.1.le
  have hf (Y : S i) : f i Y =
      (res I r (sub {u.val}) - res I r (sub {v.val})) Y := by
    simp only [f,alternatingTest,Fin.prod_univ_one,pairDifference]
    change sliceBit Y.val (labels (i,true)) - sliceBit Y.val (labels (i,false)) =
      (if {u.val} ⊆ Y.val then 1 else 0) - (if {v.val} ⊆ Y.val then 1 else 0)
    simp [u,v,sliceBit]
  have hpr : pr I r 1 (res I r (sub {u.val}) - res I r (sub {v.val})) =
      res I r (sub {u.val}) - res I r (sub {v.val}) := by
    rw [map_sub,block_project_bit hr u,block_project_bit hr v,← map_sub,← map_sub]
    congr 1
    funext Y
    simp only [sub,singleton_subset_iff,Pi.sub_apply]
    ring
  simp only [hf]
  change (finiteKernelMap (operatorKernel (pr I r 1))
    (res I r (sub {u.val}) - res I r (sub {v.val}))) (X i) = _
  rw [finite_kernel_map_operator,hpr]

end WindowSlices
