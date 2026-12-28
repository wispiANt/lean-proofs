module

public import Mathlib.Tactic
public import Joined.Last.LevelsD
public import Joined.OrderedTransport
public import Joined.Window.Defs

@[expose] public section

universe u v w

open Finset
open scoped BigOperators

namespace WindowSlices

private noncomputable def availableEmb {m k : ℕ} (X : Slice m k) : Fin (m - k) ↪o Fin m :=
  (complement X).val.orderEmbOfFin (complement X).property

private theorem availableEmb_range {m k : ℕ} (X : Slice m k) :
    (univ : Finset (Fin (m - k))).map (availableEmb X).toEmbedding = X.valᶜ := by
  ext v
  rw [Finset.map_eq_image, mem_image]
  simp only [mem_univ, true_and]
  change v ∈ Set.range (availableEmb X) ↔ _
  rw [availableEmb, Finset.range_orderEmbOfFin]
  rfl

private noncomputable def liftAvailable {m k l : ℕ} (X : Slice m k)
    (Z : Slice (m - k) l) : Slice m l :=
  ⟨Z.val.map (availableEmb X).toEmbedding, (card_map _).trans Z.property⟩

private theorem sorted_liftAvailable {m k l : ℕ} (X : Slice m k) (Z : Slice (m - k) l)
    (i : Fin l) :
    (sortSample m l (liftAvailable X Z)).val i =
      availableEmb X ((sortSample (m - k) l Z).val i) := by
  symm
  change ((availableEmb X) ∘ (Z.val.orderEmbOfFin Z.property)) i =
    (liftAvailable X Z).val.orderEmbOfFin (liftAvailable X Z).property i
  apply congrFun
  apply Finset.orderEmbOfFin_unique
  · intro j
    exact mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
  · exact (availableEmb X).strictMono.comp (Z.val.orderEmbOfFin Z.property).strictMono

private theorem expect_liftAvailable {m k l : ℕ} (X : Slice m k) (g : Finset (Fin m) → ℝ) :
    (𝔼 Z : Slice (m - k) l, g (liftAvailable X Z).val) =
      𝔼 Y ∈ X.valᶜ.powersetCard l, g Y := by
  classical
  apply Finset.expect_nbij (fun Z : Slice (m - k) l => (liftAvailable X Z).val)
  · intro Z _
    rw [← availableEmb_range X, powersetCard_map]
    exact mem_map.mpr ⟨Z.val, mem_powersetCard.mpr ⟨subset_univ _, Z.property⟩, rfl⟩
  · intro _ _
    rfl
  · intro A _ B _ h
    exact Subtype.ext (Finset.map_injective _ h)
  · intro Y hY
    rw [← availableEmb_range X, powersetCard_map] at hY
    obtain ⟨Z, hZ, rfl⟩ := mem_map.mp hY
    exact ⟨⟨Z, (mem_powersetCard.mp hZ).2⟩, mem_univ _, rfl⟩

private theorem expect_sorted {m k : ℕ} (f : Finset (Fin m) → ℝ) :
    (𝔼 X : orderedSlice m k, f ((sortSample m k).symm X).val) =
      𝔼 X ∈ (univ : Finset (Fin m)).powersetCard k, f X := by
  classical
  apply Finset.expect_nbij (fun X : orderedSlice m k => ((sortSample m k).symm X).val)
  · intro X _
    exact mem_powersetCard.mpr ⟨subset_univ _, ((sortSample m k).symm X).property⟩
  · intro _ _
    rfl
  · intro A _ B _ h
    exact (sortSample m k).symm.injective (Subtype.ext h)
  · intro X hX
    let Y : Slice m k := ⟨X, (mem_powersetCard.mp hX).2⟩
    exact ⟨sortSample m k Y, mem_univ _, congrArg Subtype.val ((sortSample m k).symm_apply_apply Y)⟩

private theorem average_disjoint_marginal {m k l : ℕ} (hkl : k + l ≤ m)
    (g : Finset (Fin m) → ℝ) :
    (𝔼 X ∈ (univ : Finset (Fin m)).powersetCard k, 𝔼 Y ∈ Xᶜ.powersetCard l, g Y) =
      𝔼 Y ∈ (univ : Finset (Fin m)).powersetCard l, g Y := by
  classical
  let I : Finset (Fin m) := univ
  let C := I.powersetCard k
  let D := I.powersetCard l
  change (𝔼 X ∈ C, 𝔼 Y ∈ Xᶜ.powersetCard l, g Y) = 𝔼 Y ∈ D, g Y
  have hdis {a : ℕ} (X : Finset (Fin m)) :
      Xᶜ.powersetCard a = (I.powersetCard a).filter (fun Y => Disjoint X Y) := by
    ext Y
    simp [mem_powersetCard, disjoint_left, subset_iff, and_comm, I]
    exact fun _ => ⟨fun h x hx hy => h hy hx, fun h x hx hy => h hy hx⟩
  have hcard {a b : ℕ} {X : Finset (Fin m)} (hX : X ∈ I.powersetCard a) :
      (Xᶜ.powersetCard b).card = (m - a).choose b := by
    rw [card_powersetCard, card_compl, Fintype.card_fin, (mem_powersetCard.mp hX).2]
  have herr : (∑ X ∈ C, 𝔼 Y ∈ Xᶜ.powersetCard l, g Y) =
      (∑ X ∈ C, ∑ Y ∈ D, if Disjoint X Y then g Y else 0) / (m - k).choose l := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro X hX
    rw [expect_eq_sum_div_card, hcard hX, hdis, Finset.sum_filter]
  have hpair : (∑ X ∈ C, ∑ Y ∈ D, if Disjoint X Y then g Y else 0) =
      ((m - l).choose k : ℝ) * ∑ Y ∈ D, g Y := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Y hY
    simp_rw [disjoint_comm (a := _) (b := Y)]
    rw [← Finset.sum_filter, ← hdis, sum_const, hcard hY, nsmul_eq_mul]
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, herr, hpair]
  simp only [C, D, I, card_powersetCard, card_univ, Fintype.card_fin]
  have hpos₁ : (0 : ℝ) < (m - l).choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ m - l)
  have hpos₂ : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
  have hpos₃ : (0 : ℝ) < m.choose l := by exact_mod_cast Nat.choose_pos (by omega : l ≤ m)
  have hpos₄ : (0 : ℝ) < (m - k).choose l := by exact_mod_cast Nat.choose_pos (by omega : l ≤ m - k)
  have hchoose := Last.Lev.choose_id (M := m) (A := k) (B := l)
  field_simp
  linear_combination -(∑ Y ∈ (univ : Finset (Fin m)).powersetCard l, g Y) * hchoose

/-- Paper 2.7(b) for one part. -/
theorem disjoint_ordered_correlation {m k l : ℕ} (hkl : k + l ≤ m)
    (f g : Finset (Fin m) → ℝ)
    (hf : ∀ ⦃X Y : Slice m k⦄, SortedLE X Y → f X.val ≤ f Y.val)
    (hg : ∀ ⦃X Y : Slice m l⦄, SortedLE X Y → g X.val ≤ g Y.val) :
    (𝔼 X ∈ (univ : Finset (Fin m)).powersetCard k,
      f X * (𝔼 Y ∈ Xᶜ.powersetCard l, g Y)) ≤
      (𝔼 X ∈ (univ : Finset (Fin m)).powersetCard k, f X) *
        (𝔼 Y ∈ (univ : Finset (Fin m)).powersetCard l, g Y) := by
  let q (X : Finset (Fin m)) := 𝔼 Y ∈ Xᶜ.powersetCard l, g Y
  have hq {X Y : Slice m k} (hXY : SortedLE X Y) : q Y.val ≤ q X.val := by
    change (𝔼 Z ∈ Y.valᶜ.powersetCard l, g Z) ≤ 𝔼 Z ∈ X.valᶜ.powersetCard l, g Z
    rw [← expect_liftAvailable X g, ← expect_liftAvailable Y g]
    apply expect_le_expect
    intro Z _
    apply hg
    intro i
    change (sortSample m l (liftAvailable Y Z)).val i ≤
      (sortSample m l (liftAvailable X Z)).val i
    rw [sorted_liftAvailable, sorted_liftAvailable]
    exact (sortedLE_complement hXY) _
  have h := ordered_correlation
    (fun X : orderedSlice m k => f ((sortSample m k).symm X).val)
    (fun X : orderedSlice m k => -q ((sortSample m k).symm X).val)
    (fun X Y hXY => hf (by
      unfold SortedLE; simpa only [Equiv.apply_symm_apply] using hXY))
    (fun X Y hXY => neg_le_neg (hq (by
      unfold SortedLE; simpa only [Equiv.apply_symm_apply] using hXY)))
  simp only [uniformMean, ← Fintype.expect_eq_sum_div_card] at h
  rw [expect_sorted f, expect_sorted (fun X => -q X),
    expect_sorted (fun X => f X * -q X)] at h
  simp only [mul_neg, expect_neg_distrib, neg_le_neg_iff] at h
  dsimp only [q] at h
  rwa [average_disjoint_marginal hkl g] at h

/-- Paper 2.7(b) for a product of two independent disjoint-pair experiments. -/
theorem disjoint_ordered_correlation_prod {m₁ k₁ l₁ m₂ k₂ l₂ : ℕ}
    (h₁ : k₁ + l₁ ≤ m₁) (h₂ : k₂ + l₂ ≤ m₂)
    (f g : Finset (Fin m₁) → Finset (Fin m₂) → ℝ)
    (hf₁ : ∀ ⦃X Y : Slice m₁ k₁⦄, SortedLE X Y → ∀ Z ∈ Window.slice m₂ k₂, f X.val Z ≤ f Y.val Z)
    (hf₂ : ∀ X ∈ Window.slice m₁ k₁, ∀ ⦃Y Z : Slice m₂ k₂⦄, SortedLE Y Z → f X Y.val ≤ f X Z.val)
    (hg₁ : ∀ ⦃X Y : Slice m₁ l₁⦄, SortedLE X Y → ∀ Z ∈ Window.slice m₂ l₂, g X.val Z ≤ g Y.val Z)
    (hg₂ : ∀ X ∈ Window.slice m₁ l₁, ∀ ⦃Y Z : Slice m₂ l₂⦄, SortedLE Y Z → g X Y.val ≤ g X Z.val) :
    (𝔼 X₁ ∈ Window.slice m₁ k₁, 𝔼 Y₁ ∈ X₁ᶜ.powersetCard l₁,
      𝔼 X₂ ∈ Window.slice m₂ k₂, 𝔼 Y₂ ∈ X₂ᶜ.powersetCard l₂, f X₁ X₂ * g Y₁ Y₂) ≤
        (𝔼 X₁ ∈ Window.slice m₁ k₁, 𝔼 X₂ ∈ Window.slice m₂ k₂, f X₁ X₂) *
        (𝔼 Y₁ ∈ Window.slice m₁ l₁, 𝔼 Y₂ ∈ Window.slice m₂ l₂, g Y₁ Y₂) := by
  calc
    _ ≤ 𝔼 X₁ ∈ Window.slice m₁ k₁, 𝔼 Y₁ ∈ X₁ᶜ.powersetCard l₁,
        (𝔼 X₂ ∈ Window.slice m₂ k₂, f X₁ X₂) * (𝔼 Y₂ ∈ Window.slice m₂ l₂, g Y₁ Y₂) := by
      apply Finset.expect_le_expect
      intro X₁ hX₁
      apply Finset.expect_le_expect
      intro Y₁ hY₁
      have hY₁' : Y₁ ∈ Window.slice m₁ l₁ :=
        mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hY₁).2⟩
      have hh := disjoint_ordered_correlation h₂ (f X₁) (g Y₁) (hf₂ X₁ hX₁) (hg₂ Y₁ hY₁')
      simpa only [Window.slice, mul_expect] using hh
    _ ≤ _ := by
      have hh := disjoint_ordered_correlation h₁
        (fun X₁ => 𝔼 X₂ ∈ Window.slice m₂ k₂, f X₁ X₂)
        (fun Y₁ => 𝔼 Y₂ ∈ Window.slice m₂ l₂, g Y₁ Y₂)
        (fun _ _ hx => Finset.expect_le_expect (hf₁ hx))
        (fun _ _ hy => Finset.expect_le_expect (hg₁ hy))
      simpa only [Window.slice, mul_expect] using hh

end WindowSlices
