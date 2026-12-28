module

public import Joined.Local.DesignBalance
public import Joined.Long.IndexRecovery
public import Joined.Long.LocalRecovery
public import Joined.Mean.FreeRow
public import Joined.Mean.UniformRow

@[expose] public section

/-! One row on the free labels: its average over the free orders in the sense of `PrivateRankTests` is
the average of the conditional cutoff law, and so, averaged over the uniform designs, an average over
the chains of §30. -/

open Finset Window WindowTree WindowRanks WindowShort WindowLong WindowMean WindowLocal Window.Pairs
open scoped BigOperators Pointwise

namespace WindowJoin

theorem smul_eq_map {n : ℕ} (π : Equiv.Perm (Fin n)) (Y : Row n) : π • Y = Y.map π.toEmbedding := by
  ext x
  simp only [mem_smul_finset, mem_map, Equiv.coe_toEmbedding]
  rfl

theorem clipped_eq_lastPass {l h : ℤ} (pass : ℤ → Prop) (q : ℤ → Bool)
    (hq : ∀ i ∈ Ioc l h, pass i ↔ q i = true) : clippedCutoff l h pass = lastPass l h q := by
  classical
  unfold clippedCutoff lastPass
  congr 1
  ext i
  simp only [mem_insert, mem_filter, mem_Icc]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨⟨(mem_Ioc.mp h1).1.le, (mem_Ioc.mp h1).2⟩, (hq i h1).mp h2⟩
  · rintro (h1 | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl h1
    · rcases h1.eq_or_lt with h4 | h4
      · exact Or.inl h4.symm
      · exact Or.inr ⟨mem_Ioc.mpr ⟨h4, h2⟩, (hq i (mem_Ioc.mpr ⟨h4, h2⟩)).mpr h3⟩

/-- An order whose prefixes are the blocks around `A`. -/
theorem block_order {m : ℕ} (A : Row m) (lo hi : ℤ) (h : lo ≤ hi) (h1 : -(A.card : ℤ) ≤ lo)
    (h2 : A.card + hi ≤ m) : ∃ κ : Equiv.Perm (Fin m), ∀ π : Equiv.Perm (Fin m), ∀ i ∈ Icc lo hi,
      orderedPrefix (π * κ) ((A.card : ℤ) + i).toNat = (signedBlock A i).map π.toEmbedding := by
  obtain ⟨κ, hκ⟩ := exists_row_enumeration (Function.Embedding.refl (Fin m)) ∅
    (disjoint_empty_right _) A lo hi h h1 h2
  refine ⟨κ, fun π i hi => ?_⟩
  have := hκ i hi
  rw [card_empty, union_empty, map_refl] at this
  push_cast at this
  rw [add_zero] at this
  rw [orderedPrefix_smul, mul_smul, this, smul_eq_map]

theorem prefix_cast {N N₀ : ℕ} (e : Fin N ≃ Fin N₀) (p : Equiv.Perm (Fin N₀)) (k : ℕ)
    (he : ∀ x, (e x).val = x.val) :
    (orderedPrefix (e.symm.permCongr p) k).map e.toEmbedding = orderedPrefix p k := by
  ext y
  rw [mem_map_equiv]
  unfold orderedPrefix
  simp only [mem_filter, mem_univ, true_and]
  have h1 : (e.symm.permCongr p).symm (e.symm y) = e.symm (p.symm y) := by
    rw [Equiv.symm_apply_eq]
    simp [Equiv.permCongr_apply]
  rw [h1, ← he, Equiv.apply_symm_apply]

variable {r m N K g n M L : ℕ}

/-- **One row over the free orders.** -/
theorem row_average (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (F : Row n) (E : Family n) (A : Row m)
    (B : Row N) (hA : A.card = K) (hB : B.card = g) (h1 : M ≤ K) (h2 : K + L ≤ m) (h3 : L ≤ g)
    (h4 : g + M ≤ N) (hrank : TrialRankTest (-(M:ℤ)) L A B (nodeTrial σ τ F M E))
    (Ψ : ℤ → Row m → Row N → ℝ) :
    𝔼 o : ChainOrders (freeSpl r m N K g), Ψ ((rowTests r K g σ τ F E M L).cutoff o (0 : Fin 1))
        (orderedPrefix o.1 K)
        ((orderedPrefix o.2 g).map (finCongr (freeSpl_N r m N K g)).toEmbedding) =
      𝔼 X ∈ (univ : Row m).powersetCard A.card, 𝔼 U ∈ (univ : Row N).powersetCard B.card,
        trialConditionalCutoff (-(M:ℤ)) L (nodeTrial σ τ F M E) (fun i => Ψ i X U) X U := by
  classical
  have hfit : ∀ i ∈ Icc (-(M:ℤ)) L, TrialFits A B i := by
    intro i hi
    rw [mem_Icc] at hi
    unfold TrialFits
    constructor <;> split_ifs <;> try omega
    all_goals
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
  rw [row_functional _ _ (by omega) (by omega) A B _ hfit hrank Ψ]
  obtain ⟨κ₁, hκ₁⟩ := block_order A (-(M:ℤ)) L (by omega) (by omega) (by omega)
  obtain ⟨κ₂, hκ₂⟩ := block_order B (-(L:ℤ)) M (by omega) (by omega) (by omega)
  let e : Fin (freeSpl r m N K g).N ≃ Fin N := finCongr (freeSpl_N r m N K g)
  have he (x) : (e x).val = x.val := rfl
  rw [← univ_product_univ, expect_product]
  refine (Fintype.expect_equiv (Equiv.mulRight κ₁) _ _ fun π => ?_).symm
  refine Fintype.expect_equiv ((Equiv.mulRight κ₂).trans e.symm.permCongr) _ _ fun τ' => ?_
  have p1 (i : ℤ) (hi : i ∈ Icc (-(M:ℤ)) L) : orderedPrefix (π * κ₁) ((K:ℤ) + i).toNat =
      (rowSets A B i).1.map π.toEmbedding := by
    rw [rowSets_eq, ← hA]; exact hκ₁ π i hi
  have p2 (i : ℤ) (hi : i ∈ Icc (-(M:ℤ)) L) :
      (orderedPrefix (e.symm.permCongr (τ' * κ₂)) ((g:ℤ) - i).toNat).map e.toEmbedding =
        (rowSets A B i).2.map τ'.toEmbedding := by
    rw [prefix_cast e _ _ he, rowSets_eq, ← hB, sub_eq_add_neg]
    exact hκ₂ τ' (-i) (by rw [mem_Icc] at hi ⊢; omega)
  have z0 : (0:ℤ) ∈ Icc (-(M:ℤ)) L := mem_Icc.mpr ⟨by omega, by omega⟩
  have q1 := p1 0 z0
  have q2 := p2 0 z0
  have hs (k : ℕ) (Y : Row k) : signedBlock Y 0 = Y := by
    unfold signedBlock; simpa using blockSet_zero Y true
  rw [rowSets_eq, hs, add_zero, Int.toNat_natCast] at q1
  rw [rowSets_eq, neg_zero, hs, sub_zero, Int.toNat_natCast] at q2
  have hcut : (rowTests r K g σ τ F E M L).cutoff
      ((π * κ₁, e.symm.permCongr (τ' * κ₂)) : ChainOrders (freeSpl r m N K g)) (0 : Fin 1) =
      lastPass (-(M:ℤ)) L fun i => nodeTrial σ τ F M E i ((rowSets A B i).1.map π.toEmbedding)
        ((rowSets A B i).2.map τ'.toEmbedding) := by
    unfold PrivateRankTests.cutoff
    refine clipped_eq_lastPass _ _ fun i hi => ?_
    have hi' : i ∈ Icc (-(M:ℤ)) L := Ioc_subset_Icc_self hi
    rw [← p1 i hi', ← p2 i hi']
    have h8 := chain_row_as_rank_pair (freeSpl_le r m N K g)
      ((π * κ₁, e.symm.permCongr (τ' * κ₂)) : ChainOrders (freeSpl r m N K g)) i
    have h9 : ((freeSpl r m N K g).g : ℤ) = g := by exact_mod_cast freeSpl_g r m N K g
    rw [h9] at h8
    refine Eq.to_iff (congrArg (· = true) ?_)
    refine Eq.trans ?_ (rowTest_pair σ τ F E (mem_Ioc.mp hi).2 _ _).symm
    exact congrArg (rowTest σ τ F E M L i) h8
  change Ψ _ _ _ = Ψ ((rowTests r K g σ τ F E M L).cutoff
      ((π * κ₁, e.symm.permCongr (τ' * κ₂)) : ChainOrders (freeSpl r m N K g)) (0 : Fin 1))
      (orderedPrefix (π * κ₁) K)
      ((orderedPrefix (e.symm.permCongr (τ' * κ₂)) g).map e.toEmbedding)
  rw [hcut, q1, q2, neg_zero, hs]

/-- The score of the central row on the free labels. -/
theorem free_row_score (c₁ : Fin m → ℝ) (c₂ : Fin N → ℝ) {P : ℝ} (hP : P ≠ 0)
    (o : ChainOrders (freeSpl r m N K g)) :
    score (freeJoin c₁ c₂) ((chainOfOrders o).row 0) = P * trialPartScore c₁ c₂ P (orderedPrefix o.1 K)
      ((orderedPrefix o.2 g).map (finCongr (freeSpl_N r m N K g)).toEmbedding) := by
  have h8 := chain_row_as_rank_pair (freeSpl_le r m N K g) o 0
  have h9 : ((freeSpl r m N K g).g : ℤ) = g := by exact_mod_cast freeSpl_g r m N K g
  rw [h9, add_zero, sub_zero, Int.toNat_natCast, Int.toNat_natCast] at h8
  refine (congrArg (score (freeJoin c₁ c₂)) h8).trans ((WindowLong.score_rank_pair _ _ _ _).trans ?_)
  unfold trialPartScore
  rw [mul_div_cancel₀ _ hP, sum_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun x _ => join_inside c₁ c₂ x
  · exact sum_congr rfl fun x _ => join_outside c₁ c₂ x

end WindowJoin
