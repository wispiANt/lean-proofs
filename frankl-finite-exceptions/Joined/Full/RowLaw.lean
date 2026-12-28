module

public import Joined.Full.FreeOrder
public import Joined.Short.Residual
public import Joined.Tree.ActualDesignatedSlotLaw
public import Joined.Tree.ActualMarkedCyclicForest

@[expose] public section

/-! The averaged cutoff of one row of the tree is at least a tilted mean of the cutoff of the
family over uniform chains. -/

open Finset Window WindowMerge LastTools WindowTree WindowRanks WindowShort
open scoped BigOperators Pointwise

namespace WindowFull

theorem expect_prod' {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← univ_product_univ, expect_product]

/-- The mean of `F` under the weights of the marks at the positions `T₁`, `T₂`. -/
noncomputable def tiltMean {m N : ℕ} (w : Fin m → ℝ) (u : Fin N → ℝ) (T₁ : Row m) (T₂ : Row N)
    (F : OrderPair m N → ℝ) : ℝ :=
  (𝔼 x, 𝔼 y, markWeight w T₁ x * markWeight u T₂ y * F (x, y)) /
    ((𝔼 x, markWeight w T₁ x) * 𝔼 y, markWeight u T₂ y)

theorem markWeight_pos {m : ℕ} {w : Fin m → ℝ} (hw : ∀ x, 0 < w x) (T : Row m)
    (π : Equiv.Perm (Fin m)) : 0 < markWeight w T π := prod_pos fun x _ => hw x

theorem tiltMean_mono {m N : ℕ} {w : Fin m → ℝ} {u : Fin N → ℝ} (hw : ∀ x, 0 < w x)
    (hu : ∀ x, 0 < u x) (T₁ : Row m) (T₂ : Row N) {F G : OrderPair m N → ℝ} (h : ∀ p, F p ≤ G p) :
    tiltMean w u T₁ T₂ F ≤ tiltMean w u T₁ T₂ G := by
  unfold tiltMean
  refine div_le_div_of_nonneg_right (expect_le_expect fun x _ => expect_le_expect fun y _ =>
    mul_le_mul_of_nonneg_left (h _)
      (mul_pos (markWeight_pos hw _ _) (markWeight_pos hu _ _)).le) ?_
  exact mul_nonneg (expect_nonneg fun x _ => (markWeight_pos hw _ _).le)
    (expect_nonneg fun x _ => (markWeight_pos hu _ _).le)

theorem lastPassing_mono {lo lo' hi : ℤ} (hlo : lo ≤ lo') (hhi : lo' ≤ hi) {p q : ℤ → Prop}
    (h : ∀ z ∈ Ioc lo' hi, p z → q z) : lastPassing lo hi p ≤ lastPassing lo' hi q := by
  classical
  have hb := (lastPassing_bounds hhi q).1
  unfold lastPassing at hb ⊢
  refine max'_le _ _ _ fun z hz => ?_
  rcases mem_insert.mp hz with rfl | hz
  · exact hlo.trans hb
  · obtain ⟨hz, hp⟩ := mem_filter.mp hz
    by_cases hz' : lo' < z
    · exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hz', (mem_Ioc.mp hz).2⟩, h z (mem_Ioc.mpr ⟨hz', (mem_Ioc.mp hz).2⟩) hp⟩))
    · exact (not_lt.mp hz').trans hb

theorem orderPrefix_card {m n : ℕ} (σ : Fin m ↪ Fin n) {k : ℕ} (h : k ≤ m) :
    (orderPrefix σ k).card = k := by
  unfold orderPrefix; rw [card_map]; exact firstPositions_card h

theorem orderPrefix_subset {m n : ℕ} (σ : Fin m ↪ Fin n) (k : ℕ) :
    orderPrefix σ k ⊆ univ.map σ := map_subset_map.mpr (subset_univ _)

theorem single_map {N n slots : ℕ} (label : Fin slots ↪ Fin N) (ρ : Equiv.Perm (Fin N))
    (τ : Fin N ↪ Fin n) (t s : MergeShape) (j : ℕ) :
    designatedForestSingle (realizedRepeatEmbedding label ρ τ) t s j =
      (ρ • designatedForestSingle label t s j).map τ := by
  have h {rows : ℕ} (i : Fin rows) : cyclicRecipientLabels (realizedRepeatEmbedding label ρ τ) i =
      (ρ • cyclicRecipientLabels label i).map τ := by
    unfold cyclicRecipientLabels realizedRepeatEmbedding
    rw [smul_eq_map, map_map, map_map]
  unfold designatedForestSingle
  split_ifs
  · exact h _
  · exact h _
  · simp

theorem single_subset {N slots : ℕ} (label : Fin slots ↪ Fin N) (t s : MergeShape) (j : ℕ) :
    designatedForestSingle label t s j ⊆ univ.map label := by
  unfold designatedForestSingle cyclicRecipientLabels
  split_ifs
  · exact map_subset_map.mpr (subset_univ _)
  · exact map_subset_map.mpr (subset_univ _)
  · exact empty_subset _

/-- One row with its repeats passes the clipped test when it is in the family. -/
theorem single_test {m N n d low high k l : ℕ} {D : Family n} (σ : Fin m ↪ Fin n)
    (τ : Fin N ↪ Fin n) (R : Row n) (hd : Disjoint (univ.map σ) (univ.map τ))
    (hR₁ : Disjoint R (univ.map σ)) (hR₂ : Disjoint R (univ.map τ)) (hk : k ≤ m) (hl : l ≤ N)
    (hc : k + (R.card + l) = d) (h₁ : low ≤ k) (h₂ : k ≤ high)
    (h : orderPrefix σ k ∪ orderPrefix τ l ∪ R ∈ D) :
    designatedClippedPartition D (univ.map σ) d low high (fun _ : Fin 1 => R)
      (orderPrefix σ k ∪ orderPrefix τ l ∪ univ.biUnion fun _ : Fin 1 => R) := by
  have hb : (univ : Finset (Fin 1)).biUnion (fun _ => R) = R := by simp
  rw [hb]
  refine ⟨fun _ => orderPrefix σ k ∪ orderPrefix τ l ∪ R, by simp,
    fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => ⟨subset_union_right, ?_⟩⟩
  have hp := orderPrefix_subset σ k
  have hq := orderPrefix_subset τ l
  have hI : (orderPrefix σ k ∪ orderPrefix τ l ∪ R) ∩ univ.map σ = orderPrefix σ k := by
    rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.mpr hp,
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hq), disjoint_iff_inter_eq_empty.mp hR₁,
      union_empty, union_empty]
  refine ⟨?_, ?_, ?_, Or.inr h⟩
  · rw [card_union_of_disjoint, card_union_of_disjoint (hd.mono hp hq), orderPrefix_card _ hk,
      orderPrefix_card _ hl]
    · omega
    · exact disjoint_union_left.mpr ⟨(hR₁.mono_right hp).symm, (hR₂.mono_right hq).symm⟩
  · rwa [hI, orderPrefix_card _ hk]
  · rwa [hI, orderPrefix_card _ hk]

/-- The cutoff that only sees the rows. -/
noncomputable def rowsCutoff {n : ℕ} (D : Family n) (K g M L : ℕ) (u v : ℕ → Row n) : ℝ :=
  (lastPassing (-(M : ℤ)) L fun z => u ((K : ℤ) + z).toNat ∪ v ((g : ℤ) - z).toNat ∈ D : ℤ)

end WindowFull
