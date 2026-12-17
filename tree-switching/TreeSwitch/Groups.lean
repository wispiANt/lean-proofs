module
public import TreeSwitch.Pairs
public import TreeSwitch.Assembly

@[expose] public section
namespace TreeSwitch
open Cut Finset Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Group the ordered estimate by disjoint root sets with common support.
The diagonal term includes all pairs within a root set. -/
theorem grouped_pairs (ht : G.IsTree) (H : Finset ℝ) (roots : ℝ → Finset ℝ)
    (S : ℝ → Finset V) (x : ℝ → V → ℝ)
    (disj : Set.PairwiseDisjoint (↑H : Set ℝ) roots)
    (ne : ∀ i ∈ H, (S i).Nonempty)
    (hx : ∀ i ∈ H, ∀ l ∈ roots i, G.adjMatrix ℝ *ᵥ x l = l • x l)
    (supp : ∀ i ∈ H, ∀ l ∈ roots i, (univ.filter fun v => x l v ≠ 0) = S i) :
    PairBound H S (fun i => ∑ l ∈ roots i, l ^ 2) := by
  intro I sub
  have d : Set.PairwiseDisjoint (↑I : Set ℝ) roots :=
    fun _ hi _ hj h => disj (sub hi) (sub hj) h
  have bound := ordered_pairs ht (I.biUnion roots) x (by
    intro l hl
    obtain ⟨i,hi,a⟩ := mem_biUnion.mp hl
    exact hx i (sub hi) l a)
  unfold weight at bound
  rw [sum_biUnion d, sum_biUnion d] at bound
  refine le_trans ?_ (bound.trans ?_)
  · apply sum_le_sum
    intro i hi
    let J := insert i (touching S I i)
    have ji : J ⊆ I := insert_subset hi ((filter_subset _ _).trans (erase_subset i I))
    have no : i ∉ touching S I i := by simp [touching]
    have exp : (∑ l ∈ roots i, l ^ 2) ^ 2 +
        (∑ l ∈ roots i, l ^ 2) * ∑ j ∈ touching S I i, ∑ m ∈ roots j, m ^ 2 =
        (∑ l ∈ roots i, l ^ 2) * ∑ j ∈ J, ∑ m ∈ roots j, m ^ 2 := by
      rw [show J = insert i (touching S I i) from rfl, sum_insert no, mul_add, sq]
    rw [exp,sum_mul]
    apply sum_le_sum
    intro l hl
    rw [mul_sum, sum_biUnion d]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ji (fun j _ _ => ?_))
    · apply sum_le_sum
      intro j hj
      have inter : (S i ∩ S j).Nonempty := by
        rcases mem_insert.mp hj with rfl | e
        · simpa using ne _ (sub hi)
        exact (mem_filter.mp e).2
      obtain ⟨v,hv⟩ := inter
      obtain ⟨a,b⟩ := mem_inter.mp hv
      rw [mul_sum]
      apply sum_le_sum
      intro m hm
      rw [← supp i (sub hi) l hl] at a
      rw [← supp j (sub (ji hj)) m hm] at b
      have yes : overlap x l m := ⟨v,(mem_filter.mp a).2,(mem_filter.mp b).2⟩
      simp [yes]
    exact sum_nonneg fun m _ => by split; exact mul_nonneg (sq_nonneg _) (sq_nonneg _); exact le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i hi
  rw [sum_mul]
  exact sum_le_sum fun l hl => by rw [supp i (sub hi) l hl]
end TreeSwitch
