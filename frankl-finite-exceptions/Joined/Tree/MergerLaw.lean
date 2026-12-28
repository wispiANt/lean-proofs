module

public import Joined.MergerPoolSampling
public import Joined.Tree.GreedyOrders

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

variable {Ω : Type*}

/-- The event that the first child stops at i and the second child
passes at j is the difference between the two consecutive first
tests, keeping the second test at the same reading position. -/
theorem greedy_joint_cutoff_event (S : Finset Ω) (w : Ω → ℝ)
    (P : Ω → ℤ → Prop) (Q : Ω → Prop)
    [∀ x, DecidablePred (P x)] [DecidablePred Q]
    (lo hi i : ℤ) (hi₀ : lo < i) (hi₁ : i+1 ≤ hi)
    (hnest : ∀ x ∈ S, ∀ z t, lo < z → z ≤ t → t ≤ hi → P x t → P x z) :
    let X := fun x => lastPassing lo hi (P x)
    (∑ x ∈ S, w x * (if X x = i ∧ Q x then (1 : ℝ) else 0)) =
      (∑ x ∈ S, w x * (if P x i ∧ Q x then (1 : ℝ) else 0)) -
        (∑ x ∈ S, w x * (if P x (i+1) ∧ Q x then (1 : ℝ) else 0)) := by
  intro X
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have h1 := lastPassing_survival (P x) (mem_Ioc.mpr ⟨hi₀,by omega⟩) (hnest x hx)
  have h2 := lastPassing_survival (P x) (mem_Ioc.mpr ⟨by omega,hi₁⟩) (hnest x hx)
  change i ≤ X x ↔ P x i at h1
  change i+1 ≤ X x ↔ P x (i+1) at h2
  simp only [← h1, ← h2]
  have he : X x = i ↔ i ≤ X x ∧ ¬ i+1 ≤ X x := by omega
  simp only [he]
  by_cases h : Q x <;> by_cases h₁ : i ≤ X x <;> by_cases h₂ : i+1 ≤ X x
  all_goals simp [h,h₁,h₂]
  omega

/-- The first inside block at i+1 and the second inside block still
at i have precisely the first label of the second block in common. -/
theorem greedy_inside_one_overlap {m n : ℕ} (σ : Fin m ↪ Fin n)
    (a c : ℕ) (ha : a < m) (hc : 0 < c) :
    orderPrefix σ (a+1) ∩ orderInterval σ a c = {σ ⟨a,ha⟩} := by
  simp only [orderPrefix, orderInterval, ← map_inter, ← map_singleton]
  congr 1
  ext z
  simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
  omega

/-- On the outside, decreasing the first size while keeping the second
block fixed leaves the two blocks disjoint. -/
theorem greedy_outside_disjoint {N n : ℕ} (τ : Fin N ↪ Fin n)
    (b d : ℕ) : Disjoint (orderPrefix τ (b-1)) (orderInterval τ b d) := by
  rw [orderPrefix, orderInterval, disjoint_map, disjoint_left]
  intro k hk hq
  have hp := (mem_filter.mp hk).2
  have hq' := (mem_filter.mp hq).2.1
  omega


theorem orderInterval_card {m n a c : ℕ} (σ : Fin m ↪ Fin n)
    (hac : a+c ≤ m) : (orderInterval σ a c).card = c := by
  obtain ⟨he,hd⟩ := orderPrefix_interval σ a c
  have h := card_union_of_disjoint hd
  rw [he, orderPrefix_card _ hac, orderPrefix_card _ (by omega : a ≤ m)] at h
  omega

private theorem prefix_using_permutation {m : ℕ} (π : Equiv.Perm (Fin m)) (a : ℕ) :
    orderPrefix π.toEmbedding a = π • orderPrefix (Function.Embedding.refl (Fin m)) a := by
  rw [orderPrefix, orderPrefix, map_refl, ← image_smul, map_eq_image]
  rfl

theorem interval_using_permutation {m : ℕ} (π : Equiv.Perm (Fin m)) (a c : ℕ) :
    orderInterval π.toEmbedding a c = π • orderInterval (Function.Embedding.refl (Fin m)) a c := by
  rw [orderInterval, orderInterval, map_refl, ← image_smul, map_eq_image]
  rfl

/-- The actual inside pair of the shifted first rank has the uniform
one-overlap law, with the correct two sizes. -/
theorem greedy_inside_one_overlap_law {m a c : ℕ} (hac : a+c ≤ m) (hc : 0 < c)
    (f : Row m × Row m → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m), f (orderPrefix π.toEmbedding (a+1), orderInterval π.toEmbedding a c)) =
      𝔼 P ∈ (slice m (a+1) ×ˢ slice m c).filter (fun P => (P.1 ∩ P.2).card = 1), f P := by
  let id := Function.Embedding.refl (Fin m)
  have hA : orderPrefix id (a+1) ∈ slice m (a+1) :=
    mem_powersetCard.mpr ⟨subset_univ _,orderPrefix_card _ (by omega)⟩
  have hB : orderInterval id a c ∈ slice m c :=
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ hac⟩
  have hcard : (orderPrefix id (a+1) ∩ orderInterval id a c).card = 1 := by
    rw [greedy_inside_one_overlap id a c (by omega) hc, card_singleton]
  simp only [prefix_using_permutation, interval_using_permutation]
  exact uniform_permuted_occupancy_pair hA hB hcard f

/-- The actual outside pair after the offset step is a uniform
disjoint pair, with one unused slot between the two blocks. -/
theorem greedy_outside_disjoint_law {N b d : ℕ} (hbd : b+d ≤ N)
    (f : Row N × Row N → ℝ) :
    (𝔼 π : Equiv.Perm (Fin N), f (orderPrefix π.toEmbedding (b-1), orderInterval π.toEmbedding b d)) =
      𝔼 P ∈ (slice N (b-1) ×ˢ slice N d).filter (fun P => (P.1 ∩ P.2).card = 0), f P := by
  let id := Function.Embedding.refl (Fin N)
  have hA : orderPrefix id (b-1) ∈ slice N (b-1) :=
    mem_powersetCard.mpr ⟨subset_univ _,orderPrefix_card _ (by omega)⟩
  have hB : orderInterval id b d ∈ slice N d :=
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ hbd⟩
  have hcard : (orderPrefix id (b-1) ∩ orderInterval id b d).card = 0 :=
    card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (greedy_outside_disjoint id b d))
  simp only [prefix_using_permutation, interval_using_permutation]
  exact uniform_permuted_occupancy_pair hA hB hcard f


/-- Before the first rank increments, its original block and the next
block have the uniform disjoint law. -/
theorem greedy_disjoint_blocks_law {m a c : ℕ} (hac : a+c ≤ m)
    (f : Row m × Row m → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m), f (orderPrefix π.toEmbedding a, orderInterval π.toEmbedding a c)) =
      𝔼 P ∈ (slice m a ×ˢ slice m c).filter (fun P => (P.1 ∩ P.2).card = 0), f P := by
  let id := Function.Embedding.refl (Fin m)
  have hA : orderPrefix id a ∈ slice m a :=
    mem_powersetCard.mpr ⟨subset_univ _,orderPrefix_card _ (by omega)⟩
  have hB : orderInterval id a c ∈ slice m c :=
    mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ hac⟩
  have hcard : (orderPrefix id a ∩ orderInterval id a c).card = 0 :=
    card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (orderPrefix_interval id a c).2)
  simp only [prefix_using_permutation, interval_using_permutation]
  exact uniform_permuted_occupancy_pair hA hB hcard f

set_option maxHeartbeats 800000 in
/-- The exact q′ law in (24.1) before summation by parts. The two
parts have independent uniform permutation orders, yielding one
inside overlap and disjoint outside rows at their prescribed sizes. -/
theorem greedy_increment_product_law {m N a b c d : ℕ} (hc : 0 < c)
    (hac : a+c ≤ m) (hbd : b+d ≤ N)
    (f : (Row m × Row m) → (Row N × Row N) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      f (orderPrefix π.1.toEmbedding (a+1), orderInterval π.1.toEmbedding a c)
        (orderPrefix π.2.toEmbedding (b-1), orderInterval π.2.toEmbedding b d)) =
      𝔼 P ∈ (slice m (a+1) ×ˢ slice m c).filter (fun P => (P.1 ∩ P.2).card = 1),
        𝔼 Q ∈ (slice N (b-1) ×ˢ slice N d).filter (fun Q => (Q.1 ∩ Q.2).card = 0), f P Q := by
  rw [← univ_product_univ, expect_product]
  calc
    _ = 𝔼 i : Equiv.Perm (Fin m), 𝔼 Q ∈ (slice N (b-1) ×ˢ slice N d).filter
        (fun Q => (Q.1 ∩ Q.2).card = 0),
        f (orderPrefix i.toEmbedding (a+1), orderInterval i.toEmbedding a c) Q :=
      expect_congr rfl (fun i _ => greedy_outside_disjoint_law hbd _)
    _ = _ := by
      let F : Row m × Row m → ℝ := fun P =>
        𝔼 Q ∈ (slice N (b-1) ×ˢ slice N d).filter
          (fun Q => (Q.1 ∩ Q.2).card = 0), f P Q
      exact @greedy_inside_one_overlap_law m a c hac hc F

end WindowTree
