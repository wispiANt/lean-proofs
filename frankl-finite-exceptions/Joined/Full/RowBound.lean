module

public import Joined.Full.RowLaw
public import Joined.Short.CutoffSlabs

@[expose] public section

/-! The averaged cutoff of one row of the tree against uniform chains: the main statement. -/

open Finset Window WindowMerge LastTools WindowTree WindowRanks WindowShort
open scoped BigOperators Pointwise

namespace WindowFull

theorem orderedPrefix_label {m n : ℕ} (e : Equiv.Perm (Fin m)) (σ : Fin m ↪ Fin n) (k : ℕ) :
    (orderedPrefix e k).map σ = orderPrefix (e.toEmbedding.trans σ) k := by
  unfold orderPrefix
  rw [← map_map]
  congr 1
  ext x
  simp only [orderedPrefix, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h => ⟨e.symm x, h, e.apply_symm_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

theorem mulRight_expect {m : ℕ} (κ : Equiv.Perm (Fin m)) (f : Equiv.Perm (Fin m) → ℝ) :
    (𝔼 π, f (π * κ)) = 𝔼 π, f π := Fintype.expect_equiv (Equiv.mulRight κ) _ _ fun _ => rfl

theorem markWeight_mul {m : ℕ} (w : Fin m → ℝ) (T : Row m) (π κ : Equiv.Perm (Fin m)) :
    markWeight w T (π * κ) = markWeight w (κ • T) π := by
  unfold markWeight; rw [mul_smul]

/-- One coordinate of the row law, with the weight of the marks `T ⊆ A`. -/
theorem weighted_order_law {m : ℕ} (A R T : Row m) (hR : R ⊆ A) (hT : T ⊆ A) (w : Fin m → ℝ) :
    ∃ T' : Row m, T'.card = T.card ∧
      (T' ∩ firstPositions m R.card).card = (T ∩ R).card ∧
      (∀ x ∈ T', x.val < R.card ∨ R.card + (m - A.card) ≤ x.val) ∧
      (𝔼 π, markWeight w T' π) = (𝔼 π, markWeight w T π) ∧
      ∀ {n : ℕ} (σ : Fin m ↪ Fin n) (F : (ℕ → Row n) → ℝ),
        (𝔼 π, markWeight w T π * 𝔼 π' : Equiv.Perm (Fin (m - A.card)), F fun k => (π • R).map σ ∪
            orderPrefix (π'.toEmbedding.trans (realizedFreeEmbedding A π σ)) (k - R.card)) =
          𝔼 ω : Equiv.Perm (Fin m), markWeight w T' ω * F fun k =>
            orderPrefix (ω.toEmbedding.trans σ) (R.card + min (k - R.card) (m - A.card)) := by
  obtain ⟨κ, h₁, h₂, h₃⟩ := free_order_law A R hR
  refine ⟨κ⁻¹ • T, card_smul_finset _ _, ?_, ?_, ?_, ?_⟩
  · rw [← card_smul_finset κ, smul_finset_inter, smul_inv_smul, h₁]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_smul_finset.mp hx
    by_cases hyR : y ∈ R
    · left
      rw [← h₁] at hyR
      obtain ⟨z, hz, rfl⟩ := mem_smul_finset.mp hyR
      rw [inv_smul_smul]
      exact (mem_filter.mp hz).2
    · exact Or.inr (h₂ y (hT hy) hyR)
  · simp only [← markWeight_mul]
    exact mulRight_expect κ⁻¹ (markWeight w T)
  · intro n σ F
    have := h₃ σ (fun π v => markWeight w T π * F v) (fun π ρ hρ => by
      funext v
      rw [markWeight_mul, smul_eq_of_fix hT hρ])
    simp only [← mul_expect, markWeight_mul] at this
    exact this

theorem weight_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (W : α → ℝ) (Z : β → ℝ) (g : α → β → γ → δ → ℝ) :
    (𝔼 x, 𝔼 y, W x * Z y * 𝔼 π : γ × δ, g x y π.1 π.2) =
      𝔼 y, Z y * 𝔼 π₂, 𝔼 x, W x * 𝔼 π₁, g x y π₁ π₂ := by
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [expect_comm, mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [← mul_expect, expect_comm, expect_prod']
  ring

set_option maxHeartbeats 800000 in
/-- **The averaged cutoff of row `j`** of the tree is at least the tilted mean of the cutoff of the
family. `T₁` are positions behind the clip, `T₂` positions before or behind it. -/
theorem row_bound {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (hd : b.K + b.g = a.d)
    {D : Family a.n} {M L slots : ℕ} (A H : Row b.m) (hH : H ⊆ A) (label : Fin slots ↪ Fin b.N)
    (marks : ℕ) (E : CompletedOrderData (b.m - A.card) (b.N - (univ.map label).card) a.n)
    (hED : E.family = D) (hEK : E.K = b.K) (hEg : E.g = b.g) (hEL : E.L = L) (hEM : E.M ≤ M)
    (hMK : E.M ≤ b.K) (hKL : b.K + L ≤ b.m - A.card)
    (hgM : b.g + E.M ≤ b.N - (univ.map label).card) (t s : MergeShape) (j : ℕ)
    (hR : (designatedForestSingle label t s j).card + L ≤ b.g)
    {w : Fin b.m → ℝ} {u : Fin b.N → ℝ} (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x) :
    ∃ (T₁ : Row b.m) (T₂ : Row b.N), T₁.card = H.card ∧
      T₂.card = (designatedMarkedSlots label marks).card ∧
      (T₂ ∩ firstPositions b.N (designatedForestSingle label t s j).card).card =
        (designatedMarkedSlots label marks ∩ designatedForestSingle label t s j).card ∧
      (∀ x ∈ T₁, b.m - A.card ≤ x.val) ∧
      (∀ x ∈ T₂, x.val < (designatedForestSingle label t s j).card ∨
        (designatedForestSingle label t s j).card + (b.N - (univ.map label).card) ≤ x.val) ∧
      tiltMean w u T₁ T₂ (fun o => (familyCutoff b D M L o : ℝ)) ≤
        ∑ p, markedForestWeight H (designatedMarkedSlots label marks) w u p * (𝔼 π,
          (designatedClippedCutoff (E.withOrders (realizedFreeEmbedding A p.1 (insideLabel hm))
              (realizedFreeEmbedding (univ.map label) p.2 (outsideLabel hm)))
            (fun _ : Fin 1 => designatedForestSingle
              (realizedRepeatEmbedding label p.2 (outsideLabel hm)) t s j) π : ℝ)) := by
  set R := designatedForestSingle label t s j
  set T := designatedMarkedSlots label marks
  let σ := insideLabel (b := b) hm
  let τ := outsideLabel (b := b) hm
  have hRB : R ⊆ (univ.map label) := single_subset label t s j
  have hTB : T ⊆ (univ.map label) := map_subset_map.mpr (subset_univ _)
  obtain ⟨T₁, c₁, _, p₁, e₁, l₁⟩ := weighted_order_law A ∅ H (empty_subset _) hH w
  obtain ⟨T₂, c₂, i₂, p₂, e₂, l₂⟩ := weighted_order_law (univ.map label) R T hRB hTB u
  refine ⟨T₁, T₂, c₁, c₂, i₂, fun x hx => ?_, p₂, ?_⟩
  · rcases p₁ x hx with h | h
    · simp at h
    · simpa using h
  let G := rowsCutoff (n := a.n) D b.K b.g E.M L
  let U (p : Equiv.Perm (Fin b.m)) (π : Equiv.Perm (Fin (b.m - A.card))) (k : ℕ) : Row a.n :=
    (p • (∅ : Row b.m)).map σ ∪ orderPrefix (π.toEmbedding.trans (realizedFreeEmbedding A p σ))
      (k - (∅ : Row b.m).card)
  let V (p : Equiv.Perm (Fin b.N)) (π : Equiv.Perm (Fin (b.N - (univ.map label).card))) (k : ℕ) : Row a.n :=
    (p • R).map τ ∪ orderPrefix (π.toEmbedding.trans (realizedFreeEmbedding (univ.map label) p τ)) (k - R.card)
  -- the cutoff of the tree sees at least the rows of the family
  have hpoint (p : OrderPair b.m b.N) (π : OrderPair (b.m - A.card) (b.N - (univ.map label).card)) :
      G (U p.1 π.1) (V p.2 π.2) ≤
        (designatedClippedCutoff (E.withOrders (realizedFreeEmbedding A p.1 σ)
          (realizedFreeEmbedding (univ.map label) p.2 τ)) (fun _ : Fin 1 => designatedForestSingle
            (realizedRepeatEmbedding label p.2 τ) t s j) π : ℝ) := by
    have hRe : designatedForestSingle (realizedRepeatEmbedding label p.2 τ) t s j =
        (p.2 • R).map τ := single_map label p.2 τ t s j
    unfold designatedClippedCutoff
    dsimp only [G, rowsCutoff]
    rw [hRe]
    have hb : (univ : Finset (Fin 1)).biUnion (fun _ => (p.2 • R).map τ) = (p.2 • R).map τ := by
      simp
    have hcR : ((p.2 • R).map τ).card = R.card := by rw [card_map, card_smul_finset]
    simp only [hb, hcR]
    have elo : CompletedOrderData.lo (E.withOrders (realizedFreeEmbedding A p.1 σ)
        (realizedFreeEmbedding (univ.map label) p.2 τ)) 1 = -(E.M : ℤ) := by
      simp [CompletedOrderData.lo, CompletedOrderData.withOrders]
    have ehi : CompletedOrderData.hi (E.withOrders (realizedFreeEmbedding A p.1 σ)
        (realizedFreeEmbedding (univ.map label) p.2 τ)) 1 = (L : ℤ) := by
      simp [CompletedOrderData.hi, CompletedOrderData.withOrders, hEL]
    rw [elo, ehi]
    refine Int.cast_le.mpr (lastPassing_mono le_rfl (by omega) fun z hz hp => ?_)
    obtain ⟨hz₁, hz₂⟩ := mem_Ioc.mp hz
    let σ' := π.1.toEmbedding.trans (realizedFreeEmbedding A p.1 σ)
    let τ' := π.2.toEmbedding.trans (realizedFreeEmbedding (univ.map label) p.2 τ)
    have hσ' : univ.map σ' = (p.1 • Aᶜ).map σ := by
      dsimp only [σ']; rw [← map_map, map_univ_equiv, realized_free_embedding_image]
    have hτ' : univ.map τ' = (p.2 • (univ.map label)ᶜ).map τ := by
      dsimp only [τ']; rw [← map_map, map_univ_equiv, realized_free_embedding_image]
    have hst (X : Row b.m) (Y : Row b.N) : Disjoint (X.map σ) (Y.map τ) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨x, _, rfl⟩ := mem_map.mp hx
      obtain ⟨y, _, h⟩ := mem_map.mp hy
      have := congrArg Fin.val h
      change b.m + y.val = x.val at this
      have := x.isLt
      omega
    have hRd : Disjoint (p.2 • R) (p.2 • (univ.map label)ᶜ) := by
      rw [smul_compl']
      exact disjoint_compl_right.mono_right (compl_le_compl (smul_finset_subset_smul_finset hRB))
    have hpool : (E.withOrders (realizedFreeEmbedding A p.1 σ)
        (realizedFreeEmbedding (univ.map label) p.2 τ)).inside = realizedFreeEmbedding A p.1 σ := rfl
    unfold designatedClippedTest
    rw [hb]
    have hs := single_test (D := D) (d := E.K + E.g) (low := E.K - E.M) (high := E.K + E.L)
      (k := ((b.K : ℤ) + z).toNat) (l := ((b.g : ℤ) - z).toNat - R.card)
      σ' τ' ((p.2 • R).map τ) (by rw [hσ', hτ']; exact hst _ _)
      (by rw [hσ']; exact (hst _ _).symm)
      (by rw [hτ']; exact (disjoint_map τ).mpr hRd) (by omega) (by omega)
      (by rw [hcR]; omega) (by omega) (by omega)
      (by
        have : orderPrefix σ' ((b.K : ℤ) + z).toNat ∪
            orderPrefix τ' (((b.g : ℤ) - z).toNat - R.card) ∪ (p.2 • R).map τ =
            U p.1 π.1 ((b.K : ℤ) + z).toNat ∪ V p.2 π.2 ((b.g : ℤ) - z).toNat := by
          dsimp only [U, V, σ', τ']
          rw [smul_finset_empty, map_empty, card_empty, Nat.sub_zero, empty_union, union_assoc,
            union_comm (orderPrefix _ _) ((p.2 • R).map τ)]
        rw [this]; exact hp)
    have hσ₀ : univ.map (realizedFreeEmbedding A p.1 σ) = univ.map σ' := by
      dsimp only [σ']; rw [← map_map, map_univ_equiv]
    have en₁ : (((1 * E.K : ℕ) : ℤ) + z).toNat = ((b.K : ℤ) + z).toNat := by rw [one_mul, hEK]
    have en₂ : (((1 * E.g - R.card : ℕ) : ℤ) - z).toNat = ((b.g : ℤ) - z).toNat - R.card := by
      omega
    change designatedClippedPartition E.family (univ.map (realizedFreeEmbedding A p.1 σ))
      (E.K + E.g) (E.K - E.M) (E.K + E.L) (fun _ => (p.2 • R).map τ)
      ((orderPrefix σ' (((1 * E.K : ℕ) : ℤ) + z).toNat ∪
        orderPrefix τ' (((1 * E.g - R.card : ℕ) : ℤ) - z).toNat) ∪ (p.2 • R).map τ)
    rw [hσ₀, en₁, en₂, hED]
    rw [hb] at hs
    exact hs
  -- a uniform chain has at least the clipped cutoff
  have hchain (o : ChainOrders b) : (familyCutoff b D M L o : ℝ) ≤
      G (fun k => orderPrefix (o.1.toEmbedding.trans σ)
          ((∅ : Row b.m).card + min (k - (∅ : Row b.m).card) (b.m - A.card)))
        (fun k => orderPrefix (o.2.toEmbedding.trans τ)
          (R.card + min (k - R.card) (b.N - (univ.map label).card))) := by
    dsimp only [G, rowsCutoff]
    refine Int.cast_le.mpr (lastPassing_mono (lo := -(M : ℤ)) (by omega) (by omega)
      fun z hz hp => ?_)
    obtain ⟨hz₁, hz₂⟩ := mem_Ioc.mp hz
    rw [chain_row_prefix hm, orderedPrefix_label, orderedPrefix_label] at hp
    have en₁ : (∅ : Row b.m).card + min (((b.K : ℤ) + z).toNat - (∅ : Row b.m).card)
        (b.m - A.card) = ((b.K : ℤ) + z).toNat := by rw [card_empty]; omega
    have en₂ : R.card + min (((b.g : ℤ) - z).toNat - R.card) (b.N - (univ.map label).card) =
        ((b.g : ℤ) - z).toNat := by omega
    rw [en₁, en₂]
    exact hp
  have hW := (designated_normalized_experiment H T w u hw hu).2.2
  have hμ := (designated_normalized_experiment H T w u hw hu).1
  refine (tiltMean_mono hw hu T₁ T₂ hchain).trans ?_
  refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (expect_le_expect fun π _ => hpoint p π) (hμ p).le)
  refine Eq.trans ?_ (hW fun p => 𝔼 π : OrderPair (b.m - A.card) (b.N - (univ.map label).card),
    G (U p.1 π.1) (V p.2 π.2)).symm
  unfold tiltMean
  rw [e₁, e₂]
  congr 1
  symm
  calc
    _ = 𝔼 y, markWeight u T y * 𝔼 π₂, 𝔼 x, markWeight w H x * 𝔼 π₁, G (U x π₁) (V y π₂) := by
      exact weight_swap _ _ fun x y π₁ π₂ => G (U x π₁) (V y π₂)
    _ = 𝔼 y, markWeight u T y * 𝔼 π₂, 𝔼 x, markWeight w T₁ x * G (fun k =>
          orderPrefix (x.toEmbedding.trans σ)
            ((∅ : Row b.m).card + min (k - (∅ : Row b.m).card) (b.m - A.card))) (V y π₂) :=
      expect_congr rfl fun y _ => congrArg _ (expect_congr rfl fun π₂ _ =>
        l₁ σ fun v => G v (V y π₂))
    _ = 𝔼 y, markWeight u T₂ y * 𝔼 x, markWeight w T₁ x * G (fun k =>
          orderPrefix (x.toEmbedding.trans σ)
            ((∅ : Row b.m).card + min (k - (∅ : Row b.m).card) (b.m - A.card)))
          (fun k => orderPrefix (y.toEmbedding.trans τ)
            (R.card + min (k - R.card) (b.N - (univ.map label).card))) :=
      l₂ τ fun v => 𝔼 x, markWeight w T₁ x * G (fun k => orderPrefix (x.toEmbedding.trans σ)
            ((∅ : Row b.m).card + min (k - (∅ : Row b.m).card) (b.m - A.card))) v
    _ = _ := by
      rw [expect_comm]
      refine expect_congr rfl fun y _ => ?_
      rw [mul_expect]
      exact expect_congr rfl fun x _ => by ring

end WindowFull
