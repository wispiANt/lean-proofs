module

public import Mathlib.Order.Fin.Basic
public import Joined.Location.GridMarginals

@[expose] public section

namespace Window.Location

open Finset

private theorem grid_rev_div (m n : ℕ) (hn : 0 < n) (v : Fin (m*n)) :
    v.rev.val/n + v.val/n + 1 = m := by
  let d := v.val/n
  let r := v.val%n
  have hd : d < m := (Nat.div_lt_iff_lt_mul hn).2 v.isLt
  have hr : r < n := Nat.mod_lt _ hn
  have he : v.val = r+n*d := (Nat.mod_add_div _ _).symm
  have hv : v.rev.val = (n-1-r)+n*(m-1-d) := by
    rw [Fin.val_rev]
    apply (Nat.sub_eq_iff_eq_add (by have := v.isLt; omega)).2
    rw [he]
    have hSum : n*(m-1-d) + n*(d+1) = n*m := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [Nat.mul_add,Nat.mul_one] at hSum
    have hr' : (n-1-r)+r+1 = n := by omega
    calc
      _ = n*m := Nat.mul_comm _ _
      _ = _ := by
        rw [← hSum]
        omega
  rw [hv,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt (by omega : n-1-r < n)]
  change 0+(m-1-d)+d+1 = m
  omega

private theorem source_grid_reflect {l M : ℕ} (hl : 0 < l)
    (i : Fin l) (v : Fin (l*M)) :
    embeddingSourceGrid i.rev v.rev + embeddingSourceGrid i v + 1 = l*M := by
  let v' : Fin (M*l) := finCongr (Nat.mul_comm l M) v
  have hv : v.rev.val/l + v.val/l + 1 = M := by
    simpa only [v', finCongr_apply, Fin.val_cast, Fin.val_rev, Nat.mul_comm M l] using grid_rev_div M l hl v'
  have hi : i.rev.val+i.val+1 = l := by rw [Fin.val_rev]; omega
  unfold embeddingSourceGrid
  calc
    _ = M*(i.rev.val+i.val)+(v.rev.val/l+v.val/l+1) := by ring
    _ = M*l := by rw [hv]; nth_rw 2 [← Nat.mul_one M]; rw [← Nat.mul_add,hi]
    _ = _ := Nat.mul_comm _ _

/-- Reflection of an increasing embedding reverses both orders. -/
def reflectingEmbedding {l M : ℕ} (R : Fin l ↪o Fin M) : Fin l ↪o Fin M :=
  OrderEmbedding.ofStrictMono (fun i => (R i.rev).rev)
    (fun _ _ hij => Fin.rev_lt_rev.mpr (R.strictMono (Fin.rev_lt_rev.mpr hij)))

private theorem target_grid_reflect {l M : ℕ} (hM : 0 < M)
    (R : Fin l ↪o Fin M) (i : Fin l) (v : Fin (l*M)) :
    embeddingTargetGrid (reflectingEmbedding R) i.rev v.rev + embeddingTargetGrid R i v + 1 = l*M := by
  have hv := grid_rev_div l M hM v
  have hi : (R i).rev.val+(R i).val+1 = M := by rw [Fin.val_rev]; have := (R i).isLt; omega
  unfold embeddingTargetGrid
  change l*(R i.rev.rev).rev.val + v.rev.val/M + (l*(R i).val + v.val/M) + 1 = _
  rw [Fin.rev_rev]
  calc
    _ = l*((R i).rev.val+(R i).val)+(v.rev.val/M+v.val/M+1) := by ring
    _ = l*((R i).rev.val+(R i).val+1) := by rw [hv]; ring
    _ = l*M := congrArg (l*·) hi

private theorem retained_reflect {l M : ℕ} (I : Row M) (hI : I.card = l) :
    reflectingEmbedding (I.orderEmbOfFin hI) =
      (I.map Fin.revPerm.toEmbedding).orderEmbOfFin (by rw [Finset.card_map, hI]) := by
  refine orderEmbOfFin_unique' _ fun i => ?_
  exact mem_map.mpr ⟨(I.orderEmbOfFin hI) i.rev,orderEmbOfFin_mem _ _ _,rfl⟩

private theorem reflected_left_cross_count {l M : ℕ} (hl : 0 < l) (hM : 0 < M)
    (R : Fin l ↪o Fin M) (s : ℕ) (hs : s ≤ l*M) :
    ((Finset.univ : Finset (Fin l × Fin (l*M))).filter fun iv =>
        embeddingTargetGrid R iv.1 iv.2 < s ∧ s ≤ embeddingSourceGrid iv.1 iv.2).card =
      ((Finset.univ : Finset (Fin l × Fin (l*M))).filter fun iv =>
        embeddingSourceGrid iv.1 iv.2 < l*M-s ∧
        l*M-s ≤ embeddingTargetGrid (reflectingEmbedding R) iv.1 iv.2).card := by
  let e : (Fin l × Fin (l*M)) ≃ (Fin l × Fin (l*M)) := Fin.revPerm.prodCongr Fin.revPerm
  have hEq (iv : Fin l × Fin (l*M)) :
      (embeddingTargetGrid R iv.1 iv.2 < s ∧ s ≤ embeddingSourceGrid iv.1 iv.2) ↔
      (embeddingSourceGrid (e iv).1 (e iv).2 < l*M-s ∧
        l*M-s ≤ embeddingTargetGrid (reflectingEmbedding R) (e iv).1 (e iv).2) := by
    have hS := source_grid_reflect hl iv.1 iv.2
    have hT := target_grid_reflect hM R iv.1 iv.2
    change _ ↔ (embeddingSourceGrid iv.1.rev iv.2.rev < l*M-s ∧
      l*M-s ≤ embeddingTargetGrid (reflectingEmbedding R) iv.1.rev iv.2.rev)
    exact ⟨fun ⟨_,_⟩ => ⟨by omega,by omega⟩,fun ⟨_,_⟩ => ⟨by omega,by omega⟩⟩
  have hmap : ((Finset.univ : Finset (Fin l × Fin (l*M))).filter fun iv =>
        embeddingTargetGrid R iv.1 iv.2 < s ∧ s ≤ embeddingSourceGrid iv.1 iv.2).map e.toEmbedding =
      ((Finset.univ : Finset (Fin l × Fin (l*M))).filter fun iv =>
        embeddingSourceGrid iv.1 iv.2 < l*M-s ∧
        l*M-s ≤ embeddingTargetGrid (reflectingEmbedding R) iv.1 iv.2) := by
    ext iv
    simp only [mem_map,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply]
    exact ⟨fun ⟨j,hj,he⟩ => he ▸ (hEq j).mp hj, fun hi =>
      ⟨e.symm iv,(hEq _).mpr (by simpa only [e.apply_symm_apply] using hi),e.apply_symm_apply _⟩⟩
  rw [← hmap,card_map]


def gridRightCount {l M : ℕ} (R : Fin l ↪o Fin M) (s : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin l × Fin (l*M))).filter fun iv =>
    embeddingSourceGrid iv.1 iv.2 < s ∧ s ≤ embeddingTargetGrid R iv.1 iv.2).card

def gridLeftCount {l M : ℕ} (R : Fin l ↪o Fin M) (s : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin l × Fin (l*M))).filter fun iv =>
    embeddingTargetGrid R iv.1 iv.2 < s ∧ s ≤ embeddingSourceGrid iv.1 iv.2).card

private theorem grid_count_partition {l M : ℕ} (R : Fin l ↪o Fin M) (s : ℕ) :
    gridRightCount R s + (∑ iv : Fin l × Fin (l*M),
      if embeddingSourceGrid iv.1 iv.2 < s ∧ embeddingTargetGrid R iv.1 iv.2 < s then 1 else 0) =
      (∑ iv : Fin l × Fin (l*M), if embeddingSourceGrid iv.1 iv.2 < s then 1 else 0) ∧
    gridLeftCount R s + (∑ iv : Fin l × Fin (l*M),
      if embeddingSourceGrid iv.1 iv.2 < s ∧ embeddingTargetGrid R iv.1 iv.2 < s then 1 else 0) =
      (∑ iv : Fin l × Fin (l*M), if embeddingTargetGrid R iv.1 iv.2 < s then 1 else 0) := by
  unfold gridRightCount gridLeftCount
  simp_rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro iv _ <;> split_ifs <;> omega

theorem retained_cross_counts_equal {l M : ℕ} (hl : 0 < l) (hlM : l ≤ M) (s : ℕ) :
    (∑ I ∈ (slice M l).attach, gridRightCount
      (I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2) s) =
    (∑ I ∈ (slice M l).attach, gridLeftCount
      (I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2) s) := by
  have h₁ := sum_congr (s₁ := (slice M l).attach) rfl (fun I _ =>
    (grid_count_partition (I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2) s).1)
  have h₂ := sum_congr (s₁ := (slice M l).attach) rfl (fun I _ =>
    (grid_count_partition (I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2) s).2)
  rw [sum_add_distrib] at h₁ h₂
  have h := retained_grid_marginals hl hlM (fun z => if z < s then 1 else 0)
  dsimp only at h
  rw [h] at h₁
  omega

private def reflectRetained {l M : ℕ} (I : ↥(slice M l)) :
    ↥(slice M l) :=
  ⟨I.val.map Fin.revPerm.toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_map]; exact (mem_powersetCard.mp I.property).2⟩⟩

private theorem reflectRetained_inv {l M : ℕ} (I : ↥(slice M l)) :
    reflectRetained (reflectRetained I) = I := by
  apply Subtype.ext
  change (I.val.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = I.val
  rw [map_map,show Fin.revPerm.toEmbedding.trans Fin.revPerm.toEmbedding =
    Function.Embedding.refl (Fin M) by ext i; simp, map_refl]

theorem retained_cross_counts_reflect {l M : ℕ} (hl : 0 < l) (hlM : l ≤ M)
    (s : ℕ) (hs : s ≤ l*M) :
    (∑ I ∈ (slice M l).attach, gridLeftCount
      (I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2) s) =
    (∑ I ∈ (slice M l).attach, gridRightCount
      (I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2) (l*M-s)) := by
  classical
  refine sum_nbij' reflectRetained reflectRetained (fun _ _ => mem_attach _ _)
    (fun _ _ => mem_attach _ _) (fun _ _ => reflectRetained_inv _)
    (fun _ _ => reflectRetained_inv _) (fun I _ => ?_)
  have h := reflected_left_cross_count hl (hl.trans_le hlM)
    (I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2) s hs
  unfold gridLeftCount gridRightCount
  rw [h,retained_reflect]
  rfl

/-- Both crossing directions together are controlled by the shorter
distance of the cut to an endpoint of the common grid. -/
theorem retained_grid_crossing_sum {l M : ℕ} (hl : 0 < l) (hlM : l ≤ M)
    (s : ℕ) (hs₀ : 0 < s) (hs : s < l*M) :
    (∑ I ∈ (slice M l).attach,
      let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
      gridRightCount R s+gridLeftCount R s) ≤
      6*M*min s (l*M-s)*(M-1).choose l := by
  have h₁ := retained_right_grid_crossings hl hlM s hs
  have h₂ := retained_right_grid_crossings hl hlM (l*M-s) (by omega)
  have hEq := retained_cross_counts_equal hl hlM s
  have hR := retained_cross_counts_reflect hl hlM s hs.le
  dsimp only at h₁ h₂ ⊢
  rw [sum_add_distrib]
  rcases le_total s (l*M-s) with h | h
  · rw [min_eq_left h,← hEq]
    exact (add_le_add h₁ h₁).trans_eq (by ring)
  · rw [min_eq_right h,hEq,hR]
    exact (add_le_add h₂ h₂).trans_eq (by ring)

end Window.Location
