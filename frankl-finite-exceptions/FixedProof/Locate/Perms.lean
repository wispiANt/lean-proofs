module

public import FixedProof.Locate.Words
public import Joined.Last.Avg
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-! # Means over uniform permutations -/

open Finset
open scoped BigOperators

namespace Locate

/-- the mean along a transitive action is the mean over the space -/
lemma ex_orbit {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X] [MulAction.IsPretransitive G X] (f : X → ℝ) (a : X) :
    𝔼 g : G, f (g • a) = 𝔼 x, f x := by
  haveI : Nonempty X := ⟨a⟩
  have h : ∀ b, 𝔼 g : G, f (g • b) = 𝔼 g : G, f (g • a) := fun b => by
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G a b
    exact Fintype.expect_equiv (Equiv.mulRight k) _ _ fun g => by simp [mul_smul]
  calc 𝔼 g : G, f (g • a) = 𝔼 b : X, 𝔼 g : G, f (g • b) := by simp only [h, Fintype.expect_const]
    _ = 𝔼 g : G, 𝔼 b : X, f (g • b) := expect_comm _ _ _
    _ = 𝔼 _g : G, 𝔼 b : X, f b := expect_congr rfl fun g _ => Fintype.expect_equiv (MulAction.toPerm g) _ _ fun _ => rfl
    _ = _ := Fintype.expect_const _

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- the images of `m` positions are `m` uniform distinct labels -/
lemma ex_emb {m : ℕ} (e : Fin m ↪ A) (F : (Fin m → A) → ℝ) :
    𝔼 σ : Equiv.Perm A, F (fun i => σ (e i)) = 𝔼 g : Fin m ↪ A, F g := by
  haveI : MulAction.IsPretransitive (Equiv.Perm A) (Fin m ↪ A) := Equiv.Perm.isMultiplyPretransitive A m
  exact ex_orbit (fun g : Fin m ↪ A => F g) e

lemma ex_one_label (a : A) (f : A → ℝ) : 𝔼 σ : Equiv.Perm A, f (σ a) = 𝔼 x, f x := ex_orbit f a

/-- a uniform permutation takes a set to a uniform set of the same size -/
lemma ex_image {n d : ℕ} {X : Finset (Fin n)} (hX : X.card = d) (f : Finset (Fin n) → ℝ) :
    𝔼 σ : Equiv.Perm (Fin n), f (X.image σ) = E d f := by
  have h : ∀ Y ∈ powersetCard d (univ : Finset (Fin n)), 𝔼 σ : Equiv.Perm (Fin n), f (Y.image σ) = 𝔼 σ : Equiv.Perm (Fin n), f (X.image σ) := by
    intro Y hY
    obtain ⟨k, hk⟩ := Last.exists_perm (fun x => decide (x ∈ X)) (fun x => decide (x ∈ Y)) (fun i => by
      have hY' := (mem_powersetCard.1 hY).2
      cases i <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      · have : ∀ Z : Finset (Fin n), (univ.filter fun x => x ∉ Z) = Zᶜ := fun Z => by ext; simp
        rw [this, this, card_compl, card_compl, hX, hY']
      · simp [hX, hY'])
    have e : X.image k = Y := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_of_injective _ k.injective, hX, (mem_powersetCard.1 hY).2])
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have := hk x; simpa [hx] using this
    refine Fintype.expect_equiv (Equiv.mulRight k) _ _ fun σ => ?_
    rw [← e, image_image]; rfl
  have hne : (powersetCard d (univ : Finset (Fin n))).Nonempty := ⟨X, by simp [mem_powersetCard, hX]⟩
  calc 𝔼 σ : Equiv.Perm (Fin n), f (X.image σ) = 𝔼 Y ∈ powersetCard d (univ : Finset (Fin n)), 𝔼 σ : Equiv.Perm (Fin n), f (Y.image σ) := by
        rw [expect_congr rfl h, expect_const hne]
    _ = 𝔼 σ : Equiv.Perm (Fin n), 𝔼 Y ∈ powersetCard d (univ : Finset (Fin n)), f (Y.image σ) := expect_comm _ _ _
    _ = 𝔼 _σ : Equiv.Perm (Fin n), E d f := by
        refine expect_congr rfl fun σ _ => ?_
        refine expect_bij' (fun Y _ => Y.image σ) (fun Y _ => Y.image σ.symm) ?_ ?_ ?_ ?_ ?_
        · intro Y hY; simp only [mem_powersetCard, subset_univ, true_and] at hY ⊢; rw [card_image_of_injective _ σ.injective, hY]
        · intro Y hY; simp only [mem_powersetCard, subset_univ, true_and] at hY ⊢; rw [card_image_of_injective _ σ.symm.injective, hY]
        · intro Y _; simp [image_image]
        · intro Y _; simp [image_image]
        · intro Y _; rfl
    _ = _ := Fintype.expect_const _

/-! ## Two and four labels -/

/-- the mean over two distinct labels -/
lemma ex_two (h2 : 2 ≤ Fintype.card A) {a b : A} (hab : a ≠ b) (f : A → A → ℝ) (h0 : ∀ x, f x x = 0) :
    𝔼 σ : Equiv.Perm A, f (σ a) (σ b) = (∑ x, ∑ y, f x y) / (Fintype.card A * (Fintype.card A - 1)) := by
  have key : ∀ x y : A, x ≠ y → 𝔼 σ : Equiv.Perm A, f (σ x) (σ y) = 𝔼 σ : Equiv.Perm A, f (σ a) (σ b) := fun x y hxy => by
    let e : Fin 2 ↪ A := ⟨![a, b], by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
    let e' : Fin 2 ↪ A := ⟨![x, y], by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
    exact (ex_emb e' fun g => f (g 0) (g 1)).trans (ex_emb e fun g => f (g 0) (g 1)).symm
  have N2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast h2
  set M := 𝔼 σ : Equiv.Perm A, f (σ a) (σ b)
  have h1 : ∑ x, ∑ y, 𝔼 σ : Equiv.Perm A, f (σ x) (σ y) = ∑ x, ∑ y, f x y := by
    simp only [← expect_sum_comm]
    rw [← Fintype.expect_const (ι := Equiv.Perm A) (∑ x, ∑ y, f x y)]
    refine expect_congr rfl fun σ _ => ?_
    rw [Equiv.sum_comp σ fun x => ∑ y, f x (σ y)]
    exact sum_congr rfl fun x _ => Equiv.sum_comp σ fun y => f x y
  have h3 : ∀ x : A, ∑ y, 𝔼 σ : Equiv.Perm A, f (σ x) (σ y) = (Fintype.card A - 1) * M := fun x => by
    rw [← add_sum_erase _ _ (mem_univ x)]
    simp only [h0, Fintype.expect_const, zero_add]
    rw [sum_congr rfl fun y hy => key x y (ne_of_mem_erase hy).symm, sum_const, card_erase_of_mem (mem_univ x), card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega)]; push_cast; rfl
  simp only [h3, sum_const, card_univ, nsmul_eq_mul] at h1
  rw [← h1, ← mul_assoc, mul_div_cancel_left₀ _ (by nlinarith)]

/-- the mean over two disjoint pairs, for nonnegative functions -/
lemma ex_four {a b c d : A} (h : Function.Injective ![a, b, c, d]) (f : A → A → ℝ) (h0 : ∀ x y, 0 ≤ f x y) :
    𝔼 σ : Equiv.Perm A, f (σ a) (σ b) * f (σ c) (σ d) ≤ (∑ x, ∑ y, f x y) ^ 2 / (Fintype.card A).descFactorial 4 := by
  have e := ex_emb (⟨![a, b, c, d], h⟩ : Fin 4 ↪ A) fun g => f (g 0) (g 1) * f (g 2) (g 3)
  refine (le_of_eq e).trans ?_
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let k : (Fin 4 ↪ A) → (A × A) × (A × A) := fun g => ((g 0, g 1), (g 2, g 3))
  have ki : Function.Injective k := fun g g' hg => by
    simp only [k, Prod.mk.injEq] at hg
    ext i; fin_cases i <;> simp [hg]
  have e2 : (∑ x, ∑ y, f x y) ^ 2 = ∑ z : (A × A) × (A × A), f z.1.1 z.1.2 * f z.2.1 z.2.2 := by
    rw [sq, ← Fintype.sum_prod_type', sum_mul_sum, ← Fintype.sum_prod_type']
  rw [e2]
  calc _ = ∑ z ∈ univ.image k, f z.1.1 z.1.2 * f z.2.1 z.2.2 := (sum_image fun x _ y _ h => ki h).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun z => mul_nonneg (h0 _ _) (h0 _ _)

end Locate
