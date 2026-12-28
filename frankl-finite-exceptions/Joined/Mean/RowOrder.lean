module

public import Joined.TrialConditionalCutoff
public import Joined.TrialPermutationTestNorm
public import Joined.TrialPriorMarginal

@[expose] public section

/-! A conditional cutoff law of one row, averaged over its central sets, is the law of the
last passing rank along one uniform order. The chain of the order is the image of fixed
nested sets `rowSets`. -/

open Finset Window Window.Pairs
open scoped BigOperators

namespace WindowMean

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The set `A` with `n` more or `n` fewer labels. -/
noncomputable def blockSet (A : Finset α) (grow : Bool) (n : ℕ) : Finset α :=
  if grow then A ∪ (trialPrefix ↥(univ \ A) n).map (Function.Embedding.subtype _)
  else A \ (trialPrefix ↥A n).map (Function.Embedding.subtype _)

/-- The positions of the row at offset `i`. -/
noncomputable def rowSets (A : Finset α) (B : Finset β) (i : ℤ) : Finset α × Finset β :=
  (blockSet A (decide (0 ≤ i)) i.natAbs, blockSet B (!(decide (0 ≤ i))) i.natAbs)

/-- The last rank of `[l,h]` which passes, and `l` if there is none. -/
noncomputable def lastPass (l h : ℤ) (pass : ℤ → Bool) : ℤ :=
  (insert l ((Icc l h).filter fun i => pass i = true)).max' (insert_nonempty _ _)

theorem lastPass_eq {l h T : ℤ} {pass : ℤ → Bool} (hT : T ∈ Icc l h)
    (hp : ∀ i ∈ Icc l h, pass i = true ↔ i ≤ T) : lastPass l h pass = T := by
  apply le_antisymm
  · refine max'_le _ _ _ fun i hi => ?_
    rcases mem_insert.mp hi with rfl | hi
    · exact (mem_Icc.mp hT).1
    · obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact (hp i h₁).mp h₂
  · exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hT,(hp T hT).mpr le_rfl⟩))

/-- One order made of the order of the central set and the private orders of its two sides. -/
noncomputable def joinOrder (A : Finset α) (o : TrialBlockOrders A) : Equiv.Perm α :=
  Equiv.Perm.ofSubtype o.1 * Equiv.Perm.ofSubtype o.2

theorem joinOrder_mem (A : Finset α) (o : TrialBlockOrders A) (x : ↥A) :
    joinOrder A o x = o.1 x := by
  have h : (x:α) ∉ univ \ A := by simp
  unfold joinOrder
  rw [Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_of_not_mem o.2 h,
    Equiv.Perm.ofSubtype_apply_of_mem o.1 x.2]

theorem joinOrder_not_mem (A : Finset α) (o : TrialBlockOrders A) (x : ↥(univ \ A)) :
    joinOrder A o x = o.2 x := by
  unfold joinOrder
  rw [Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_of_mem o.2 x.2]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem o.1 (mem_sdiff.mp (o.2 x).2).2

theorem joinOrder_map (A : Finset α) (o : TrialBlockOrders A) (π : Equiv.Perm α) :
    A.map (π * joinOrder A o).toEmbedding = A.map π.toEmbedding := by
  refine eq_of_subset_of_card_le (fun y hy => ?_) (by simp)
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  refine mem_map.mpr ⟨joinOrder A o x,?_,rfl⟩
  rw [joinOrder_mem A o ⟨x,hx⟩]
  exact (o.1 ⟨x,hx⟩).2

theorem trialBlock_eq (A : Finset α) (π : Equiv.Perm α) (o : TrialBlockOrders A) (grow : Bool)
    (n : ℕ) : trialBlock A π o grow n = (blockSet A grow n).map (π * joinOrder A o).toEmbedding := by
  cases grow
  · simp only [trialBlock,blockSet,Bool.false_eq_true,↓reduceIte]
    rw [Finset.map_sdiff,joinOrder_map]
    congr 1
    rw [map_map,map_map]
    refine congrArg (fun e => (trialPrefix ↥A n).map e) (Function.Embedding.ext fun x => ?_)
    exact congrArg π (joinOrder_mem A o x).symm
  · simp only [trialBlock,blockSet,↓reduceIte]
    rw [map_union,joinOrder_map]
    congr 1
    rw [map_map,map_map]
    refine congrArg (fun e => (trialPrefix ↥(univ \ A) n).map e) (Function.Embedding.ext fun x => ?_)
    exact congrArg π (joinOrder_not_mem A o x).symm

/-- The conditional cutoff law for given central orders. -/
theorem conditional_cutoff_at (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (A : Finset α) (B : Finset β)
    (f : ℤ → Finset α → Finset β → Bool) (hfit : ∀ i ∈ Icc l h, TrialFits A B i)
    (hf : TrialRankTest l h A B f) (π : Equiv.Perm α) (τ : Equiv.Perm β) (ψ : ℤ → ℝ) :
    trialConditionalCutoff l h f ψ (A.map π.toEmbedding) (B.map τ.toEmbedding) =
      𝔼 o : TrialRowOrders A B, ψ (lastPass l h fun i =>
        f i (trialRowAt A B π τ o i).1 (trialRowAt A B π τ o i).2) := by
  have hcut (o : TrialRowOrders A B) := trial_private_cutoff l h (hl.trans hh) A B f hfit hf π τ o
  have hlast (o : TrialRowOrders A B) : ∃ T ∈ Icc l h, (∀ i ∈ Icc l h,
      f i (trialRowAt A B π τ o i).1 (trialRowAt A B π τ o i).2 = true ↔ i ≤ T) ∧
      (lastPass l h fun i => f i (trialRowAt A B π τ o i).1 (trialRowAt A B π τ o i).2) = T := by
    obtain ⟨T,hT,hp⟩ := hcut o
    exact ⟨T,hT,hp,lastPass_eq hT hp⟩
  choose T ht hpass heq using hlast
  simp_rw [heq]
  have he (i : ℤ) (hi : i ∈ Ioc l h) :
      trialPrior f i (A.map π.toEmbedding) (B.map τ.toEmbedding) =
        𝔼 o, cutoffDifference (T o) i := by
    have hi' : i ∈ Icc l h := mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
    unfold trialPrior
    rw [← trial_row_order_law A B π τ i (hfit i hi')]
    refine expect_congr rfl fun o _ => ?_
    simp only [cutoffDifference,hpass o i hi']
  unfold trialConditionalCutoff
  rw [add_comm,← eq_sub_iff_add_eq]
  conv_rhs => rhs; rw [← expect_const (univ_nonempty : (univ : Finset (TrialRowOrders A B)).Nonempty) (ψ 0)]
  rw [← expect_sub_distrib]
  calc
    _ = ∑ i ∈ Ioc l h, 𝔼 o, cutoffDifference (T o) i * (ψ i-ψ (i-1)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [he i hi,expect_mul]
    _ = _ := by
      rw [← expect_sum_comm]
      exact expect_congr rfl fun o _ => (trial_window_weight_telescope l h (T o) hl hh
        (mem_Icc.mp (ht o)).1 (mem_Icc.mp (ht o)).2 ψ).symm

/-- Averages over the central sets of a conditional cutoff law, along one uniform order. -/
theorem row_functional (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (A : Finset α) (B : Finset β)
    (f : ℤ → Finset α → Finset β → Bool) (hfit : ∀ i ∈ Icc l h, TrialFits A B i)
    (hf : TrialRankTest l h A B f) (Ψ : ℤ → Finset α → Finset β → ℝ) :
    (𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B.card,
      trialConditionalCutoff l h f (fun i => Ψ i X U) X U) =
    𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, Ψ (lastPass l h fun i =>
      f i ((rowSets A B i).1.map π.toEmbedding) ((rowSets A B i).2.map τ.toEmbedding))
      (A.map π.toEmbedding) (B.map τ.toEmbedding) := by
  let G (π : Equiv.Perm α) (τ : Equiv.Perm β) := Ψ (lastPass l h fun i =>
      f i ((rowSets A B i).1.map π.toEmbedding) ((rowSets A B i).2.map τ.toEmbedding))
      (A.map π.toEmbedding) (B.map τ.toEmbedding)
  have h₁ : (𝔼 X ∈ (univ : Finset α).powersetCard A.card,
      𝔼 U ∈ (univ : Finset β).powersetCard B.card,
        trialConditionalCutoff l h f (fun i => Ψ i X U) X U) =
      𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, 𝔼 o : TrialRowOrders A B,
        G (π * joinOrder A o.1) (τ * joinOrder B o.2) := by
    refine (trial_permuted_product_slice A B fun X U =>
      trialConditionalCutoff l h f (fun i => Ψ i X U) X U).symm.trans ?_
    refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
    rw [conditional_cutoff_at l h hl hh A B f hfit hf π τ]
    refine expect_congr rfl fun o _ => ?_
    simp only [G,rowSets,trialRowAt,trialBlock_eq,joinOrder_map]
  rw [h₁]
  calc
    _ = 𝔼 o : TrialRowOrders A B, 𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        G (π * joinOrder A o.1) (τ * joinOrder B o.2) := by
      simp_rw [fun π : Equiv.Perm α => expect_comm (univ : Finset (Equiv.Perm β))
        (univ : Finset (TrialRowOrders A B)) fun τ o => G (π * joinOrder A o.1) (τ * joinOrder B o.2)]
      exact expect_comm _ _ _
    _ = 𝔼 _o : TrialRowOrders A B, 𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, G π τ := by
      refine expect_congr rfl fun o _ => ?_
      refine (Fintype.expect_equiv (Equiv.mulRight (joinOrder A o.1)) _
        (fun π => 𝔼 τ : Equiv.Perm β, G π τ) fun π => ?_)
      exact Fintype.expect_equiv (Equiv.mulRight (joinOrder B o.2)) _ _ fun τ => rfl
    _ = _ := expect_const univ_nonempty _

end WindowMean
