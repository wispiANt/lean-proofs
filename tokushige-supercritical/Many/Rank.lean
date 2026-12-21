module

public import Many.Witness

@[expose] public section

open Finset
namespace EF
variable {n : ℕ}

def rank (A : Family n) (k : ℕ) := A.filter fun X => X.card = k

lemma rank_sub (A : Family n) (k : ℕ) : rank A k ⊆ univ.powersetCard k :=
  fun _ hx => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩

lemma rank_bound (A : Family n) (k : ℕ) : (rank A k).card ≤ n.choose k := by
  simpa using card_le_card (rank_sub A k)

lemma weight_rank {A : Family n} {k : ℕ} (h : ∀ X ∈ A, X.card ≤ k) (w : ℝ) :
    weight w A = ∑ j ∈ range (k+1), ((rank A j).card : ℝ)*w^j := by
  unfold weight
  rw [← sum_fiberwise_of_maps_to (g := Finset.card)
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (h i hi)))]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ _X ∈ rank A j, w^j :=
      sum_congr rfl fun X hx => by rw [(mem_filter.mp hx).2]
    _ = _ := by simp

lemma transport {A B : PointSet n} (h : A.card = B.card) :
    ∃ e : Equiv.Perm (Fin n), A.map e.toEmbedding = B := by
  let f : {x // x ∈ A} ≃ {x // x ∈ B} := Fintype.equivOfCardEq (by simpa)
  let g : {x // x ∉ A} ≃ {x // x ∉ B} := Fintype.equivOfCardEq (by
    simp [Fintype.card_subtype_compl,h])
  let e := ((Equiv.sumCompl (· ∈ A)).symm.trans (f.sumCongr g)).trans (Equiv.sumCompl (· ∈ B))
  refine ⟨e,eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  change e ((Equiv.sumCompl (· ∈ A)) (Sum.inl ⟨y,hy⟩)) ∈ B
  simp only [e, Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (f ⟨y,hy⟩).property

def pull (e : Equiv.Perm (Fin n)) (A : Family n) :=
  (univ : Family n).filter fun X => X.map e.toEmbedding ∈ A

@[simp] lemma mem_pull {e : Equiv.Perm (Fin n)} {A : Family n} {X : PointSet n} :
    X ∈ pull e A ↔ X.map e.toEmbedding ∈ A := by simp [pull]

lemma rank_pull (e : Equiv.Perm (Fin n)) (A : Family n) (k : ℕ) :
    (rank (pull e A) k).card = (rank A k).card := by
  apply card_bij (fun X _ => X.map e.toEmbedding)
  · simp [rank]
  · exact fun _ _ _ _ h => map_injective _ h
  · intro Y hy
    have he : (Y.map e.symm.toEmbedding).map e.toEmbedding = Y := by
      ext; simp
    exact ⟨_,mem_filter.mpr ⟨mem_pull.mpr (he.symm ▸ (mem_filter.mp hy).1 : _ ∈ A),
      by simpa using (mem_filter.mp hy).2⟩,he⟩

end EF
