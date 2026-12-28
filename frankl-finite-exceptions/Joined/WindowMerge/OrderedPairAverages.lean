module

public import Joined.WindowMerge.DisjointPairMoment
public import Joined.WindowMerge.OrderedEmbeddingSum
public import Joined.WindowMerge.PoolNormalization

@[expose] public section

open scoped BigOperators

namespace WindowMerge

private theorem image_cons {α : Type*} [DecidableEq α] {n : ℕ}
    (x : α) (v : Fin n → α) :
    (Finset.univ : Finset (Fin (n+1))).image (Fin.cons x v) =
      insert x (Finset.univ.image v) := by
  ext y
  simp [Fin.exists_fin_succ, eq_comm]

private theorem sdiff_insert_erase {α : Type*} [DecidableEq α]
    (S T : Finset α) (x : α) :
    S \ insert x T = (S \ T).erase x := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  tauto

theorem sum_embedding_fin_two {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α → ℝ) :
    (∑ e : Fin 2 ↪ α, f (e 1) (e 0)) =
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
  rw [sum_embedding_fin_succ (n := 1) (fun v => f (v 1) (v 0))]
  simp only [Fin.cons_zero, Fin.cons_one]
  refine Fintype.sum_equiv (Equiv.embeddingUnique (α := Fin 1) (β := α)) _ _ ?_
  intro e
  have h : Finset.univ.image e = {e 0} := by
    ext x
    simp
  rw [h]
  have hs (i : α) : Finset.univ \ {i} = Finset.univ.erase i := by
    ext x
    simp
  rw [hs]
  rfl

theorem sum_embedding_fin_four {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α → α → α → ℝ) :
    (∑ e : Fin 4 ↪ α, f (e 3) (e 2) (e 1) (e 0)) =
    ∑ i, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ w ∈ ((Finset.univ.erase i).erase j).erase k, f i j k w := by
  have hc₂ (i : α) (v : Fin 3 → α) :
      @Fin.cons 3 (fun _ => α) i v 2 = v 1 := @Fin.cons_succ 3 (fun _ => α) i v 1
  have hc₂' (i : α) (v : Fin 2 → α) :
      @Fin.cons 2 (fun _ => α) i v 2 = v 1 := @Fin.cons_succ 2 (fun _ => α) i v 1
  have hc₃ (i : α) (v : Fin 3 → α) : @Fin.cons 3 (fun _ => α) i v 3 = v 2 :=
    @Fin.cons_succ 3 (fun _ => α) i v 2
  rw [sum_embedding_fin_succ (n := 3) (fun v => f (v 3) (v 2) (v 1) (v 0))]
  simp only [hc₃, hc₂, Fin.cons_one, Fin.cons_zero]
  rw [sum_embedding_fin_succ (n := 2) (fun v =>
    ∑ w ∈ Finset.univ \ Finset.univ.image v, f (v 2) (v 1) (v 0) w)]
  simp only [hc₂', Fin.cons_one, Fin.cons_zero, image_cons, sdiff_insert_erase]
  rw [sum_embedding_fin_succ (n := 1) (fun v =>
    ∑ k ∈ Finset.univ \ Finset.univ.image v,
      ∑ w ∈ (Finset.univ \ Finset.univ.image v).erase k, f (v 1) (v 0) k w)]
  simp only [Fin.cons_one, Fin.cons_zero, image_cons, sdiff_insert_erase]
  refine Fintype.sum_equiv (Equiv.embeddingUnique (α := Fin 1) (β := α)) _ _ ?_
  intro e
  have h : Finset.univ.image e = {e 0} := by
    ext x
    simp
  rw [h]
  have hs (i : α) : Finset.univ \ {i} = Finset.univ.erase i := by
    ext x
    simp
  rw [hs]
  rfl

/-- The finite disjoint-pair covariance numerator is the sum over all samples
of four distinct labels. The diagonal convention permits the inner sum to
include the remaining label of the second pair. -/
theorem disjoint_embedding_cross_sum {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α → ℝ) (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0)
    (hcenter : ∑ i, ∑ j, f i j = 0) :
    (∑ e : Fin 4 ↪ α, f (e 3) (e 2) * f (e 1) (e 0)) =
      2*(∑ i, ∑ j, (f i j)^2) - 4*(∑ i, (∑ j, f i j)^2) := by
  rw [sum_embedding_fin_four (fun i j k w => f i j * f k w),
    ← disjoint_pair_cross_sum f hsym hdiag hcenter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum, ← Finset.sum_erase_add _ (fun w => f i j * f k w) hk,
    hdiag, mul_zero, add_zero]

/-- Sampling four distinct positions gives the disjoint-pair covariance bound
relative to the second moment of the first pair. -/
theorem reference_disjoint_pair_covariance {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)]
    (e : Fin 4 ↪ PoolPositions K I O)
    (f : α → α → ℝ) (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0)
    (hcenter : ∑ i, ∑ j, f i j = 0) (hN : 4 ≤ Fintype.card α) :
    referenceMean (fun p : PoolPositions K I O ≃ α =>
      f (p (e 3)) (p (e 2)) * f (p (e 1)) (p (e 0))) ≤
    2 * referenceMean (fun p : PoolPositions K I O ≃ α => (f (p (e 3)) (p (e 2)))^2) /
      (((Fintype.card α : ℝ)-2)*((Fintype.card α : ℝ)-3)) := by
  let t : Fin 2 ↪ PoolPositions K I O := ⟨fun i => e (Fin.natAdd 2 i), by
    intro i j h
    have hn := congrArg Fin.val (e.injective h)
    apply Fin.ext
    simpa using hn⟩
  let H (b : Fin 4 ↪ α) := f (b 3) (b 2) * f (b 1) (b 0)
  let J (b : Fin 2 ↪ α) := (f (b 1) (b 0))^2
  have h₂ :
      (Fintype.card (Fin 2 ↪ α) : ℝ) = Fintype.card α * ((Fintype.card α : ℝ)-1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
    ring
  have h₄ : (Fintype.card (Fin 4 ↪ α) : ℝ) =
      Fintype.card α * ((Fintype.card α : ℝ)-1) * ((Fintype.card α : ℝ)-2) *
        ((Fintype.card α : ℝ)-3) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card α),
      Nat.cast_sub (by omega : 2 ≤ Fintype.card α), Nat.cast_sub (by omega : 3 ≤ Fintype.card α),
      Nat.cast_ofNat, Nat.cast_one]
    ring
  have hsum : (∑ b : Fin 2 ↪ α, J b) = ∑ i, ∑ j, (f i j)^2 := by
    rw [sum_embedding_fin_two (fun i j => (f i j)^2)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_erase_add Finset.univ (fun j => (f i j)^2) (Finset.mem_univ i)]
    simp [hdiag]
  change referenceMean (fun p => H (e.trans p.toEmbedding)) ≤
    2 * referenceMean (fun p => J (t.trans p.toEmbedding)) /
      (((Fintype.card α : ℝ)-2)*((Fintype.card α : ℝ)-3))
  rw [reference_embedding_mean e H, reference_embedding_mean t J, h₂, h₄, hsum]
  have hfull := disjoint_pair_covariance_bound f hsym hdiag hcenter hN
  have heq := disjoint_embedding_cross_sum f hsym hdiag hcenter
  rw [disjoint_pair_cross_sum f hsym hdiag hcenter] at hfull
  dsimp only [H]
  rw [heq]
  exact hfull

end WindowMerge
