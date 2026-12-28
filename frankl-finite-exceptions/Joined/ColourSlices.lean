module

public import Joined.LargeColourSlices

@[expose] public section

open Finset
open Window
open scoped BigOperators

namespace WindowCompare

private def disjointSlice (n k l : ℕ) : Finset (Row n × Row n) :=
  (slice n k ×ˢ slice n l).filter fun X => Disjoint X.1 X.2

private theorem disjointSlice_left_zero (n l : ℕ) :
    disjointSlice n 0 l = ({∅} : Finset (Row n)) ×ˢ slice n l := by
  ext ⟨X,Y⟩
  simp [disjointSlice, slice]
  rintro _ rfl
  simp

private theorem disjointSlice_right_zero (n k : ℕ) :
    disjointSlice n k 0 = slice n k ×ˢ ({∅} : Finset (Row n)) := by
  ext ⟨X,Y⟩
  simp [disjointSlice, slice]
  rintro _ rfl
  simp

private theorem mean_pairs {m n k₁ k₂ l₁ l₂ : ℕ}
    (f : RowPair m n × RowPair m n → ℝ) :
    (𝔼 XY ∈ disjointRowPairs m n k₁ k₂ l₁ l₂, f XY) =
      𝔼 P ∈ disjointSlice m k₁ l₁, 𝔼 Q ∈ disjointSlice n k₂ l₂,
        f ((P.1,Q.1),(P.2,Q.2)) := by
  rw [← expect_product' (disjointSlice m k₁ l₁) (disjointSlice n k₂ l₂)
    (fun P Q => f ((P.1,Q.1),(P.2,Q.2)))]
  refine expect_bij' (fun XY _ => ((XY.1.1,XY.2.1),(XY.1.2,XY.2.2)))
    (fun PQ _ => ((PQ.1.1,PQ.2.1),(PQ.1.2,PQ.2.2))) ?_ ?_ ?_ ?_ ?_
  · intro XY h
    obtain ⟨hcards, hd⟩ := mem_filter.mp h
    obtain ⟨hX, hY⟩ := mem_product.mp hcards
    obtain ⟨hX₁,hX₂⟩ := mem_product.mp hX
    obtain ⟨hY₁,hY₂⟩ := mem_product.mp hY
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hX₁,hY₁⟩, hd.1⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hX₂,hY₂⟩, hd.2⟩⟩
  · intro XY h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨hC₁,hd₁⟩ := mem_filter.mp h₁
    obtain ⟨hC₂,hd₂⟩ := mem_filter.mp h₂
    obtain ⟨hX₁,hY₁⟩ := mem_product.mp hC₁
    obtain ⟨hX₂,hY₂⟩ := mem_product.mp hC₂
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hX₁,hX₂⟩,
      mem_product.mpr ⟨hY₁,hY₂⟩⟩, ⟨hd₁,hd₂⟩⟩
  · intro X _; rfl
  · intro X _; rfl
  · intro X _; rfl

private theorem mean_unit {Ω : Type*} (S : Finset Ω) {f : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ (𝔼 x ∈ S, f x) ∧ (𝔼 x ∈ S, f x) ≤ 1 := by
  refine ⟨expect_nonneg fun x _ => (hf x).1, ?_⟩
  by_cases h : S.Nonempty
  · exact (expect_le_expect (g := fun _ => 1) fun x _ => (hf x).2).trans_eq (expect_const h 1)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem product_bound {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    p * q ≤ 2 * p^(3/4 : ℝ) * q^(1/2 : ℝ) := by
  have h₁ : p ≤ p^(3/4 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hp.1 hp.2
      (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (3/4 : ℝ) ≤ 1)
  have h₂ : q ≤ q^(1/2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hq.1 hq.2
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)
  calc
    _ ≤ p^(3/4 : ℝ) * q^(1/2 : ℝ) :=
      mul_le_mul h₁ h₂ hq.1 (Real.rpow_nonneg hp.1 _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hp.1 _) (Real.rpow_nonneg hq.1 _))
        (by norm_num)

private theorem exclusive_one_part (n k l : ℕ) (h : 18432 ≤ n ∨ k = 0 ∨ l = 0)
    (hk : 5 * k ≤ n) (hl : 5 * l ≤ n) (f g : Row n → ℝ)
    (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hg : ∀ X, 0 ≤ g X ∧ g X ≤ 1) :
    (𝔼 XY ∈ disjointSlice n k l, f XY.1 * g XY.2) ≤
      2 * (𝔼 X ∈ slice n k, f X) ^ (3/4 : ℝ) * (𝔼 Y ∈ slice n l, g Y) ^ (1/2 : ℝ) := by
  rcases h with hn | rfl | rfl
  · have hpad := exclusive_large_parts n 18432 k 0 l 0 hn (by decide) hk (by decide) hl (by decide)
      (fun X => f X.1) (fun Y => g Y.1) (fun X => hf _) (fun Y => hg _)
    rw [mean_pairs] at hpad
    simpa only [productSlice, expect_product, disjointSlice_left_zero, slice,
      powersetCard_zero, expect_singleton] using hpad
  · rw [disjointSlice_left_zero]
    simpa only [slice, powersetCard_zero, expect_product, expect_singleton, ← mul_expect] using
      product_bound (hf ∅) (mean_unit (slice n l) hg)
  · rw [disjointSlice_right_zero]
    simpa only [slice, powersetCard_zero, expect_product, expect_singleton, ← expect_mul] using
      product_bound (mean_unit (slice n k) hf) (hg ∅)

private theorem exclusive_small_right (m n k₁ k₂ l₁ l₂ : ℕ)
    (hm : 18432 ≤ m ∨ k₁ = 0 ∨ l₁ = 0) (hn : k₂ = 0 ∨ l₂ = 0)
    (hk₁ : 5*k₁ ≤ m) (hl₁ : 5*l₁ ≤ m)
    (f g : RowPair m n → ℝ) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hg : ∀ X, 0 ≤ g X ∧ g X ≤ 1) :
    (𝔼 XY ∈ disjointRowPairs m n k₁ k₂ l₁ l₂, f XY.1 * g XY.2) ≤
      2 * (𝔼 X ∈ productSlice m n k₁ k₂, f X) ^ (3/4 : ℝ) *
        (𝔼 Y ∈ productSlice m n l₁ l₂, g Y) ^ (1/2 : ℝ) := by
  rw [mean_pairs]
  rcases hn with rfl | rfl
  · have h := exclusive_one_part m k₁ l₁ hm hk₁ hl₁
      (fun X => f (X,∅)) (fun Y => 𝔼 v ∈ slice n l₂, g (Y,v))
      (fun _ => hf _) (fun _ => mean_unit _ fun _ => hg _)
    simpa only [productSlice, expect_product, disjointSlice_left_zero, slice,
      powersetCard_zero, expect_singleton, ← mul_expect] using h
  · have h := exclusive_one_part m k₁ l₁ hm hk₁ hl₁
      (fun X => 𝔼 u ∈ slice n k₂, f (X,u)) (fun Y => g (Y,∅))
      (fun _ => mean_unit _ fun _ => hf _) (fun _ => hg _)
    simpa only [productSlice, expect_product, disjointSlice_right_zero, slice,
      powersetCard_zero, expect_singleton, ← expect_mul] using h

/-- The exclusive-colour inequality for the finite product of two slices.
An empty row coordinate permits its part to be smaller than the threshold. -/
theorem exclusive_tests (m n k₁ k₂ l₁ l₂ : ℕ)
    (hk₁ : 5*k₁ ≤ m) (hl₁ : 5*l₁ ≤ m) (hk₂ : 5*k₂ ≤ n) (hl₂ : 5*l₂ ≤ n)
    (hm : 18432 ≤ m ∨ k₁ = 0 ∨ l₁ = 0) (hn : 18432 ≤ n ∨ k₂ = 0 ∨ l₂ = 0)
    (f g : RowPair m n → ℝ) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hg : ∀ X, 0 ≤ g X ∧ g X ≤ 1) :
    (𝔼 XY ∈ disjointRowPairs m n k₁ k₂ l₁ l₂, f XY.1 * g XY.2) ≤
      2 * (𝔼 X ∈ productSlice m n k₁ k₂, f X) ^ (3/4 : ℝ) *
        (𝔼 Y ∈ productSlice m n l₁ l₂, g Y) ^ (1/2 : ℝ) := by
  rcases hn with hn₀ | hn₀
  · rcases hm with hm₀ | hm₀
    · exact exclusive_large_parts m n k₁ k₂ l₁ l₂ hm₀ hn₀ hk₁ hk₂ hl₁ hl₂ f g hf hg
    · have h := exclusive_small_right n m k₂ k₁ l₂ l₁ (Or.inl hn₀) hm₀ hk₂ hl₂
        (f ∘ Prod.swap) (g ∘ Prod.swap) (fun X => hf _) (fun X => hg _)
      rw [mean_pairs] at h ⊢
      simp only [Function.comp_def, Prod.swap_prod_mk, productSlice, expect_product] at h ⊢
      rw [expect_comm] at h
      rw [expect_comm (slice n k₂), expect_comm (slice n l₂)] at h
      exact h
  · exact exclusive_small_right m n k₁ k₂ l₁ l₂ hm hn₀ hk₁ hl₁ f g hf hg

private theorem indicator_mean {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (𝔼 x ∈ S, if p x then (1 : ℝ) else 0) = density S p := by
  rw [expect_eq_sum_div_card, sum_boole]
  rfl


theorem exclusive_colours : Stmt_2_8 := by
  classical
  refine ⟨18432, ?_⟩
  intro m n k₁ k₂ l₁ l₂ hk₁ hl₁ hk₂ hl₂ hm hn A B
  let f (X : RowPair m n) := if X ∈ A then (1 : ℝ) else 0
  let g (Y : RowPair m n) := if Y ∈ B then (1 : ℝ) else 0
  have hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1 := by
    intro X
    by_cases hX : X ∈ A <;> simp [f,hX]
  have hg : ∀ Y, 0 ≤ g Y ∧ g Y ≤ 1 := by
    intro Y
    by_cases hY : Y ∈ B <;> simp [g,hY]
  have h := exclusive_tests m n k₁ k₂ l₁ l₂ hk₁ hl₁ hk₂ hl₂ hm hn f g hf hg
  have hind : ∀ XY : RowPair m n × RowPair m n, f XY.1 * g XY.2 = if XY.1 ∈ A ∧ XY.2 ∈ B then (1 : ℝ) else 0 := by
    intro XY
    by_cases hX : XY.1 ∈ A <;> by_cases hY : XY.2 ∈ B <;> simp [f,g,hX,hY]
  simp only [hind, indicator_mean] at h
  simpa only [f, g, indicator_mean] using h

/-- The shared statement with small real coefficients written as sums
for export comparison. -/
def ColourStatement : Prop :=
  ∃ C₀ : ℕ, ∀ m n k₁ k₂ l₁ l₂ : ℕ, 5*k₁ ≤ m → 5*l₁ ≤ m → 5*k₂ ≤ n → 5*l₂ ≤ n →
    (C₀ ≤ m ∨ k₁ = 0 ∨ l₁ = 0) → (C₀ ≤ n ∨ k₂ = 0 ∨ l₂ = 0) →
    ∀ A B : Finset (RowPair m n),
      density (disjointRowPairs m n k₁ k₂ l₁ l₂) (fun XY => XY.1 ∈ A ∧ XY.2 ∈ B) ≤
        ((1 : ℝ) + 1) * (density (productSlice m n k₁ k₂) (fun X => X ∈ A)) ^ (((1 : ℝ) + 1 + 1) / ((1 : ℝ) + 1 + 1 + 1)) *
          (density (productSlice m n l₁ l₂) (fun Y => Y ∈ B)) ^ ((1 : ℝ) / ((1 : ℝ) + 1))

theorem exclusive_colours_comparison : ColourStatement := by
  have h₂ : (1 : ℝ) + 1 = 2 := by norm_num
  have h₃ : (2 : ℝ) + 1 = 3 := by norm_num
  have h₄ : (3 : ℝ) + 1 = 4 := by norm_num
  simpa only [ColourStatement, Stmt_2_8, h₂, h₃, h₄] using exclusive_colours

end WindowCompare
