module

public import Joined.Location.EmbeddingPrefix

@[expose] public section

namespace Window.Location

open Finset

/-- Source grid index for the common refinement into l*M cells. -/
def embeddingSourceGrid {l M : ℕ} (i : Fin l) (v : Fin (l*M)) : ℕ :=
  M*i.val+v.val/l

/-- Target grid index with the same fractional location inside the cell. -/
def embeddingTargetGrid {l M : ℕ} (R : Fin l ↪o Fin M) (i : Fin l) (v : Fin (l*M)) : ℕ :=
  l*(R i).val+v.val/M

private theorem embedding_grid_div_bounds {l M : ℕ} (v : Fin (l*M))
    (hl : 0 < l) (hM : 0 < M) : v.val/l < M ∧ v.val/M < l := by
  refine ⟨(Nat.div_lt_iff_lt_mul hl).mpr ?_,(Nat.div_lt_iff_lt_mul hM).mpr v.isLt⟩
  simpa only [Nat.mul_comm] using v.isLt

private theorem embedding_source_below_iff {l M : ℕ} (s : ℕ)
    (hl : 0 < l) (hM : 0 < M) (i : Fin l) (v : Fin (l*M)) :
    embeddingSourceGrid i v < s ↔ i.val < s/M ∨
      (i.val = s/M ∧ v.val < (s%M)*l) := by
  have hv := (embedding_grid_div_bounds v hl hM).1
  unfold embeddingSourceGrid
  have hs := Nat.mod_add_div s M
  have hw := Nat.mod_lt s hM
  constructor
  · intro h
    rcases lt_trichotomy i.val (s/M) with hlt | he | hgt
    · exact Or.inl hlt
    · right
      refine ⟨he,(Nat.div_lt_iff_lt_mul hl).mp ?_⟩
      rw [he] at h
      omega
    · have h' := Nat.mul_le_mul_left M (show s/M+1 ≤ i.val by omega)
      rw [Nat.mul_add, Nat.mul_one] at h'
      have hh : s ≤ M*i.val := by omega
      exact False.elim (not_lt_of_ge (hh.trans (Nat.le_add_right _ _)) h)
  · rintro (h | ⟨rfl',h⟩)
    · have h' := Nat.mul_le_mul_left M (show i.val+1 ≤ s/M by omega)
      rw [Nat.mul_add, Nat.mul_one] at h'
      omega
    · have h' := (Nat.div_lt_iff_lt_mul hl).mpr h
      rw [rfl']
      omega

private theorem embedding_target_above_imp {l M : ℕ} (s : ℕ)
    (hl : 0 < l) (hM : 0 < M) (R : Fin l ↪o Fin M) (i : Fin l) (v : Fin (l*M))
    (h : s ≤ embeddingTargetGrid R i v) : s/l ≤ (R i).val := by
  have hv := (embedding_grid_div_bounds v hl hM).2
  have hs := Nat.mod_add_div s l
  unfold embeddingTargetGrid at h
  by_contra! hn
  have hh := Nat.mul_le_mul_left l (show (R i).val+1 ≤ s/l by omega)
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

private theorem embedding_partial_move {l M : ℕ} (R : Fin l ↪o Fin M)
    (hlM : l ≤ M) (hl : 0 < l) (i : Fin l) (v : Fin (l*M))
    (h : embeddingSourceGrid i v < embeddingTargetGrid R i v) : i.val < (R i).val := by
  by_contra! hn
  have h' := Nat.mul_le_mul hlM hn
  have hh : v.val/M ≤ v.val/l := Nat.div_le_div_left hlM hl
  unfold embeddingSourceGrid embeddingTargetGrid at h
  omega

/-- A rightward crossing is charged either to a missed full target cell,
or to the unique partial source cell. `s` is the number of grid cells
on the left of the cut. -/
theorem right_grid_crossing_count {l M : ℕ} (R : Fin l ↪o Fin M) (hl : 0 < l)
    (hlM : l ≤ M) (s : ℕ) (hs : s ≤ l*M) :
    ((Finset.univ : Finset (Fin l × Fin (l*M))).filter fun iv =>
      embeddingSourceGrid iv.1 iv.2 < s ∧ s ≤ embeddingTargetGrid R iv.1 iv.2).card ≤
      (l*M) * ((initialSegment M (s/l)) \ ((Finset.univ : Row l).map R.toEmbedding)).card +
        (s%M)*l * ((initialSegment M (s/M+1)) \ ((Finset.univ : Row l).map R.toEmbedding)).card := by
  let N := l*M
  let q := s/l
  let k := s/M
  let D := (Finset.univ : Row l).map R.toEmbedding
  let A := (initialSegment l k).filter fun i => q ≤ (R i).val
  let I := (Finset.univ : Row l).filter fun i => i.val = k ∧ i.val < (R i).val
  let V := initialSegment (l*M) ((s%M)*l)
  have hM : 0 < M := hl.trans_le hlM
  have hk : k ≤ l := by
    dsimp [k]
    have h := Nat.div_le_div_right (c := M) hs
    rwa [Nat.mul_div_cancel _ hM] at h
  have hq : q ≤ M := by
    dsimp [q]
    have hh := Nat.div_le_div_right (c := l) hs
    rwa [Nat.mul_comm l M, Nat.mul_div_cancel _ hl] at hh
  have hkq : k ≤ q := Nat.div_le_div_left hlM hl
  have hA : A.card ≤ ((initialSegment M q) \ D).card := embedding_prefix_crossings R hk hkq hq
  have hV : V.card = (s%M)*l := card_initialSegment
    (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right l (Nat.mod_lt s hM).le)
  have hI : I.card ≤ ((initialSegment M (k+1)) \ D).card := by
    by_cases hh : I.Nonempty
    · obtain ⟨i,hi⟩ := hh
      obtain ⟨-,hi₁,hi₂⟩ := mem_filter.mp hi
      have hsing : I ⊆ {i} := by
        intro j hj
        exact mem_singleton.mpr (Fin.ext ((mem_filter.mp hj).2.1.trans hi₁.symm))
      have hcard : I.card ≤ 1 := (card_le_card hsing).trans_eq (card_singleton _)
      refine hcard.trans (card_pos.mpr ?_)
      rw [← hi₁]
      exact embedding_partial_crossing R i (by have := i.isLt; omega) hi₂
    · rw [not_nonempty_iff_eq_empty.mp hh,card_empty]
      exact Nat.zero_le _
  let W := (Finset.univ : Finset (Fin l × Fin N)).filter fun iv =>
    embeddingSourceGrid iv.1 iv.2 < s ∧ s ≤ embeddingTargetGrid R iv.1 iv.2
  have hW : W ⊆ (A ×ˢ Finset.univ) ∪ (I ×ˢ V) := by
    intro ⟨i,v⟩ hp
    obtain ⟨-,hx,hy⟩ := mem_filter.mp hp
    rcases (embedding_source_below_iff s hl hM i v).mp hx with hi | ⟨hi,hv⟩
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_initialSegment.mpr hi, embedding_target_above_imp s hl hM R i v hy⟩,mem_univ _⟩))
    · exact mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,hi,embedding_partial_move R hlM hl i v (hx.trans_le hy)⟩,mem_initialSegment.mpr hv⟩))
  have hcard := (card_le_card hW).trans (card_union_le _ _)
  rw [card_product,card_product,card_univ,Fintype.card_fin,hV] at hcard
  exact hcard.trans (by
    simpa [N,q,k,D,mul_comm] using add_le_add (Nat.mul_le_mul_right N hA)
      (Nat.mul_le_mul_right ((s%M)*l) hI))


/-- Sum the right-crossing bound over the uniform retained sets. -/
theorem retained_right_grid_crossings {l M : ℕ} (hl : 0 < l) (hlM : l ≤ M)
    (s : ℕ) (hs : s < l*M) :
    (∑ I ∈ (slice M l).attach,
      let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
      ((Finset.univ : Finset (Fin l × Fin (l*M))).filter fun iv =>
        embeddingSourceGrid iv.1 iv.2 < s ∧ s ≤ embeddingTargetGrid R iv.1 iv.2).card) ≤
      3*M*s*(M-1).choose l := by
  let N := l*M
  let q := s/l
  let k := s/M
  let r := s%M
  have hM : 0 < M := hl.trans_le hlM
  have hq : q ≤ M := (Nat.div_lt_iff_lt_mul hl).2 (by simpa [Nat.mul_comm] using hs) |>.le
  have hk : k < l := (Nat.div_lt_iff_lt_mul hM).2 hs
  have hkj : k+1 ≤ M := (Nat.succ_le_of_lt hk).trans hlM
  have ho (m : ℕ) (hm : m ≤ M) :
      (∑ I ∈ (slice M l).attach, ((initialSegment M m) \ I.val).card) =
        m*(M-1).choose l := by
    rw [sum_attach (slice M l) (fun I : Row M => ((initialSegment M m) \ I).card)]
    unfold slice
    rw [retained_omitted_count _ _ (subset_univ _) l, card_initialSegment hm, card_univ,
      Fintype.card_fin]
  have h₁ : N*q ≤ M*s := by
    calc
      _ = M*(l*(s/l)) := by dsimp [N,q]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have h₂ : (r*l)*(k+1) ≤ 2*M*s := by
    have hkr : r*k ≤ s := (Nat.mul_le_mul_right k (Nat.mod_lt s hM).le).trans (Nat.mul_div_le _ _)
    have hr : r ≤ s := Nat.mod_le _ _
    calc
      _ = l*(r*k+r) := by ring
      _ ≤ M*(s+s) := Nat.mul_le_mul hlM (Nat.add_le_add hkr hr)
      _ = _ := by ring
  calc
    _ ≤ ∑ I ∈ (slice M l).attach,
        (N * ((initialSegment M q) \ I.val).card +
          (r*l) * ((initialSegment M (k+1)) \ I.val).card) := by
      apply sum_le_sum
      intro I _
      have h := right_grid_crossing_count (I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2)
        hl hlM s hs.le
      rw [map_orderEmbOfFin_univ] at h
      exact h
    _ = N*(q*(M-1).choose l)+(r*l)*((k+1)*(M-1).choose l) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ho q hq, ho (k+1) hkj]
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc,← add_mul]
      exact Nat.mul_le_mul_right _ (by linarith only [h₁,h₂])

end Window.Location
