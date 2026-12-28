module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Joined.CutColours
public import Joined.Window.Statements

@[expose] public section

open Finset
open Window
open scoped BigOperators

namespace WindowCompare

private def joinRows (m n : ℕ) : RowPair m n ≃ Row (m+n) :=
  Finset.sumEquiv.toEquiv.symm.trans finSumFinEquiv.finsetCongr

private theorem join_card {m n : ℕ} (X : RowPair m n) :
    (joinRows m n X).card = X.1.card + X.2.card := by
  simp [joinRows, Equiv.finsetCongr, Finset.sumEquiv_symm_apply]

private theorem join_left_card {m n : ℕ} (X : RowPair m n) :
    (joinRows m n X ∩ Last.inside (m+n) m).card = X.1.card := by
  have he : joinRows m n X ∩ Last.inside (m+n) m =
      (X.1.map (Function.Embedding.inl : Fin m ↪ Fin m ⊕ Fin n)).map
        finSumFinEquiv.toEmbedding := by
    ext z
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective z
    simp only [joinRows, Equiv.trans_apply, Finset.sumEquiv_symm_apply,
      Equiv.finsetCongr_apply, mem_inter, mem_map_equiv, Equiv.symm_apply_apply,
      Last.mem_inside, mem_map, Function.Embedding.inl_apply]
    cases i with
    | inl i =>
      simp [finSumFinEquiv_apply_left, Fin.val_castAdd, i.isLt]
      intro x _ h
      have h' := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
      have := i.isLt
      omega
    | inr i =>
      simp [finSumFinEquiv_apply_right, Fin.val_natAdd]
      intro x _ h
      have h' := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h'
      have := x.isLt
      omega
  rw [he, card_map, card_map]

private theorem join_right_card {m n : ℕ} (X : RowPair m n) :
    (joinRows m n X \ Last.inside (m+n) m).card = X.2.card := by
  have h := card_sdiff_add_card_inter (joinRows m n X) (Last.inside (m+n) m)
  rw [join_left_card, join_card] at h
  omega

private theorem join_disjoint {m n : ℕ} (X Y : RowPair m n) :
    Disjoint (joinRows m n X) (joinRows m n Y) ↔ PartDisjoint X Y := by
  simp only [joinRows, Equiv.trans_apply, Finset.sumEquiv_symm_apply,
    Equiv.finsetCongr_apply, disjoint_map]
  simp only [PartDisjoint, disjoint_left]
  constructor
  · intro h
    exact ⟨fun i hi hj => h (inl_mem_disjSum.mpr hi) (inl_mem_disjSum.mpr hj),
      fun i hi hj => h (inr_mem_disjSum.mpr hi) (inr_mem_disjSum.mpr hj)⟩
  · rintro ⟨h₁,h₂⟩ (i|i)
    · change Sum.inl i ∈ X.1.disjSum X.2 → Sum.inl i ∉ Y.1.disjSum Y.2
      simpa only [inl_mem_disjSum] using (fun hi => h₁ (a := i) hi : i ∈ X.1 → i ∉ Y.1)
    · change Sum.inr i ∈ X.1.disjSum X.2 → Sum.inr i ∉ Y.1.disjSum Y.2
      simpa only [inr_mem_disjSum] using (fun hi => h₂ (a := i) hi : i ∈ X.2 → i ∉ Y.2)

private theorem join_mem {m n k l : ℕ} (X : RowPair m n) :
    joinRows m n X ∈ Last.slice (m+n) m (k+l) k ↔ X ∈ productSlice m n k l := by
  simp only [Last.mem_slice, join_card, join_left_card, productSlice, mem_product,
    slice, mem_powersetCard, subset_univ, true_and]
  omega

private theorem two_rows {m k l : ℕ} (h : k + l ≤ m) :
    ∃ X ∈ slice m k, ∃ Y ∈ slice m l, Disjoint X Y := by
  classical
  obtain ⟨X, hX⟩ := powersetCard_nonempty.mpr
    (by simpa using (Nat.le_trans (Nat.le_add_right k l) h) :
      k ≤ (univ : Row m).card)
  have hk : X.card = k := (mem_powersetCard.mp hX).2
  obtain ⟨Y, hY⟩ := powersetCard_nonempty.mpr
    (show l ≤ Xᶜ.card by rw [card_compl, Fintype.card_fin, hk]; omega)
  obtain ⟨hsub, hl⟩ := mem_powersetCard.mp hY
  exact ⟨X, hX, Y, mem_powersetCard.mpr ⟨subset_univ _, hl⟩,
    subset_compl_iff_disjoint_left.mp hsub⟩

private theorem expect_equiv_set {α β : Type*} (e : α ≃ β) (S : Finset α) (T : Finset β)
    (h : ∀ x, e x ∈ T ↔ x ∈ S) (F : β → ℝ) :
    (𝔼 x ∈ S, F (e x)) = 𝔼 y ∈ T, F y :=
  expect_bij' (fun x _ => e x) (fun y _ => e.symm y)
    (fun x hx => (h x).2 hx) (fun y hy => (h (e.symm y)).1 (by simpa using hy))
    (fun x _ => e.symm_apply_apply x) (fun y _ => e.apply_symm_apply y) (fun _ _ => rfl)

/-- The §2.8 inequality in the shared slice convention when both parts
satisfy the size cutoff. It holds for any tests valued in [0,1]. -/
theorem exclusive_large_parts (m n k₁ k₂ l₁ l₂ : ℕ) (hm : 18432 ≤ m) (hn : 18432 ≤ n)
    (hk₁ : 5*k₁ ≤ m) (hk₂ : 5*k₂ ≤ n) (hl₁ : 5*l₁ ≤ m) (hl₂ : 5*l₂ ≤ n)
    (f g : RowPair m n → ℝ) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hg : ∀ X, 0 ≤ g X ∧ g X ≤ 1) :
    (𝔼 XY ∈ disjointRowPairs m n k₁ k₂ l₁ l₂, f XY.1 * g XY.2) ≤
       2 * (𝔼 X ∈ productSlice m n k₁ k₂, f X) ^ (3/4 : ℝ) *
         (𝔼 Y ∈ productSlice m n l₁ l₂, g Y) ^ (1/2 : ℝ) := by
  classical
  obtain ⟨X₁,hX₁,Y₁,hY₁,h₁⟩ := two_rows (show k₁+l₁ ≤ m by omega)
  obtain ⟨X₂,hX₂,Y₂,hY₂,h₂⟩ := two_rows (show k₂+l₂ ≤ n by omega)
  let e := joinRows m n
  let A := e (X₁,X₂)
  let B := e (Y₁,Y₂)
  have hd : Disjoint A B := (join_disjoint _ _).mpr ⟨h₁,h₂⟩
  have hA : A ∈ Last.slice (m+n) m (k₁+k₂) k₁ :=
    (join_mem (X₁,X₂)).mpr (mem_product.mpr ⟨hX₁,hX₂⟩)
  have hB : B ∈ Last.slice (m+n) m (l₁+l₂) l₁ :=
    (join_mem (Y₁,Y₂)).mpr (mem_product.mpr ⟨hY₁,hY₂⟩)
  obtain ⟨hAc,hAi⟩ := Last.mem_slice.mp hA
  obtain ⟨hBc,hBi⟩ := Last.mem_slice.mp hB
  have hAr : (A \ Last.inside (m+n) m).card = k₂ := by
    rw [Last.card_sdiff_inside hA, Nat.add_sub_cancel_left]
  have hBr : (B \ Last.inside (m+n) m).card = l₂ := by
    rw [Last.card_sdiff_inside hB, Nat.add_sub_cancel_left]
  have h := exclusive_disjoint_cut hd hm (by omega)
    (by rwa [hAi]) (by simpa [hAr] using hk₂) (by rwa [hBi])
    (by simpa [hBr] using hl₂)
    (f ∘ e.symm) (g ∘ e.symm) (fun X => hf _) (fun X => hg _)
  dsimp only at h
  rw [hAc,hAi,hBc,hBi] at h
  let L := Last.slice (m+n) m (k₁+k₂) k₁
  let R := Last.slice (m+n) m (l₁+l₂) l₁
  have hL : ∀ X, e X ∈ L ↔ X ∈ productSlice m n k₁ k₂ := join_mem
  have hR : ∀ Y, e Y ∈ R ↔ Y ∈ productSlice m n l₁ l₂ := join_mem
  have hP : ∀ XY, (Equiv.prodCongr e e) XY ∈
      (L ×ˢ R).filter (fun XY => Disjoint XY.1 XY.2) ↔
        XY ∈ disjointRowPairs m n k₁ k₂ l₁ l₂ := by
    intro XY
    simp only [disjointRowPairs, mem_filter, mem_product, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd, hL, hR, show ∀ X Y, Disjoint (e X) (e Y) ↔ PartDisjoint X Y from join_disjoint]
  change (𝔼 XY ∈ (L ×ˢ R).filter (fun XY => Disjoint XY.1 XY.2),
      f (e.symm XY.1) * g (e.symm XY.2)) ≤
        2 * (𝔼 X ∈ L, (f ∘ e.symm) X) ^ (3/4 : ℝ) *
          (𝔼 Y ∈ R, (g ∘ e.symm) Y) ^ (1/2 : ℝ) at h
  rw [← expect_equiv_set e _ L hL (f ∘ e.symm), ← expect_equiv_set e _ R hR (g ∘ e.symm),
    ← expect_equiv_set (Equiv.prodCongr e e) _ _ hP
      (fun XY => f (e.symm XY.1) * g (e.symm XY.2))] at h
  simpa [Function.comp_def, Equiv.prodCongr_apply] using h

end WindowCompare
