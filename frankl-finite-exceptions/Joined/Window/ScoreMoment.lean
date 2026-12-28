module

public import Joined.Window.WidthSlab

@[expose] public section

open Finset

namespace Window

/-- The second moment of a centered sum from a uniform fixed-size sample.
The contribution of distinct labels is nonpositive after centering. -/
theorem centered_slice_second_moment {α : Type*} [DecidableEq α]
    (P : Finset α) (c : α → ℝ) {k : ℕ} (hk : 2 ≤ k) (hP : k ≤ P.card)
    (hc : ∑ x ∈ P, c x = 0) :
    (∑ X ∈ P.powersetCard k, (∑ x ∈ X, c x)^2) ≤
      ((P.powersetCard k).card : ℝ) * ((k : ℝ) / P.card) * (∑ x ∈ P, (c x)^2) := by
  classical
  let S := P.powersetCard k
  let T : ℝ := ∑ x ∈ P, (c x)^2
  let d₁ : ℝ := (P.card - 1).choose (k - 1)
  let d₂ : ℝ := (P.card - 2).choose (k - 2)
  have hMarked (x y : α) (hx : x ∈ P) (hy : y ∈ P) :
      (((S.filter (fun X => x ∈ X ∧ y ∈ X)).card : ℕ) : ℝ) =
        if x = y then d₁ else d₂ := by
    have he : S.filter (fun X => x ∈ X ∧ y ∈ X) = S.filter (fun X => {x, y} ⊆ X) := by
      ext X
      simp [insert_subset_iff]
    rw [he, card_filter_powersetCard_subset {x, y} P k (by simp [insert_subset_iff, hx, hy])
      (le_trans (by by_cases h : x = y <;> simp [h, card_insert_of_notMem]) hk)]
    by_cases h : x = y
    · subst y
      simp [d₁]
    · simp [h, d₂, card_insert_of_notMem]
  have hExpand :
      (∑ X ∈ S, (∑ x ∈ X, c x)^2) =
        ∑ x ∈ P, ∑ y ∈ P, (if x = y then d₁ else d₂) * (c x * c y) := by
    calc
      _ = ∑ X ∈ S, ∑ x ∈ P, ∑ y ∈ P, if x ∈ X ∧ y ∈ X then c x * c y else 0 := by
        apply sum_congr rfl
        intro X hX
        have hs := (mem_powersetCard.mp hX).1
        have hPX : P.filter (fun x => x ∈ X) = X := by
          ext x
          simp only [mem_filter]
          exact ⟨And.right, fun hx => ⟨hs hx, hx⟩⟩
        calc
          _ = ∑ x ∈ P.filter (fun x => x ∈ X), ∑ y ∈ P.filter (fun y => y ∈ X), c x * c y := by
            rw [hPX, sq, sum_mul_sum]
          _ = _ := by
            rw [sum_filter]
            apply sum_congr rfl
            intro x _
            rw [sum_filter]
            by_cases hx : x ∈ X <;> simp [hx]
      _ = ∑ x ∈ P, ∑ y ∈ P, ∑ X ∈ S, if x ∈ X ∧ y ∈ X then c x * c y else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        exact sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        apply sum_congr rfl
        intro y hy
        rw [← sum_filter, sum_const, nsmul_eq_mul, hMarked x y hx hy]
  have hDiag (x : α) (hx : x ∈ P) :
      (∑ y ∈ P, (if x = y then d₁ else d₂) * (c x * c y)) =
        (d₁ - d₂) * (c x)^2 := by
    calc
      _ = ∑ y ∈ P, ((if x = y then (d₁ - d₂) * (c x)^2 else 0) + d₂ * (c x * c y)) := by
        apply sum_congr rfl
        intro y _
        by_cases h : x = y <;> simp [h] <;> ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum, ← mul_sum, hc, mul_zero, mul_zero, add_zero]
        rw [filter_eq, ite_eq_left hx, sum_singleton]
  have h2 : 0 ≤ d₂ := Nat.cast_nonneg _
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hCoeff : d₁ = (S.card : ℝ) * (k / (P.card : ℝ)) := by
    have hN : (0 : ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
    have h := Nat.choose_mul (n := P.card) (show 1 ≤ k by omega)
    simp only [Nat.choose_one_right] at h
    have hRe : ((S.card : ℝ) * k) = (P.card : ℝ) * d₁ := by
      dsimp [S, d₁]
      rw [card_powersetCard]
      exact_mod_cast h
    rw [← mul_div_assoc, hRe, mul_comm, mul_div_cancel_right₀ _ hN.ne']
  change (∑ X ∈ S, (∑ x ∈ X, c x)^2) ≤ (S.card : ℝ) * (k / (P.card : ℝ)) * T
  rw [hExpand, ← hCoeff]
  rw [sum_congr rfl hDiag, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ h2) hT

/-- Split the rank into its two fixed-size samples and use the uniform
second-moment bound on each centered part. -/
theorem centered_rank_second_moment {a : Parameters} (b : Split a)
    (c : Fin a.n → ℝ) {k l : ℕ} (hd : k + l = a.d)
    (hm : b.m ≤ a.n) (hk : 2 ≤ k) (hl : 2 ≤ l) (hk' : k ≤ b.m) (hl' : l ≤ b.N)
    {ρ : ℝ} (hρk : (k : ℝ) / b.m ≤ ρ) (hρl : (l : ℝ) / b.N ≤ ρ)
    (hc₁ : ∑ x ∈ initialSegment a.n b.m, c x = 0)
    (hc₂ : ∑ x ∈ (initialSegment a.n b.m)ᶜ, c x = 0) :
    (∑ X ∈ b.rank ((k : ℤ) - b.K), (score c X)^2) ≤
      (b.rank ((k : ℤ) - b.K)).card * (2 * ρ) * (∑ x, (c x)^2) := by
  classical
  let I := initialSegment a.n b.m
  let J := Iᶜ
  let S := I.powersetCard k
  let T := J.powersetCard l
  have hI : I.card = b.m := card_initialSegment hm
  have hJ : J.card = b.N := by
    change Iᶜ.card = b.N
    rw [card_compl, Fintype.card_fin, hI]
    rfl
  have hL := centered_slice_second_moment I c hk (by rwa [hI]) hc₁
  have hR := centered_slice_second_moment J c hl (by rwa [hJ]) hc₂
  have hCard : (b.rank ((k : ℤ) - b.K)).card = (S ×ˢ T).card := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
      (sum_rank b k l hd (fun _ => (1 : ℕ)))
  rw [sum_rank b k l hd, hCard]
  change (∑ p ∈ S ×ˢ T, (score c (p.1 ∪ p.2))^2) ≤ _
  have hSplit (A B : Row a.n) (hA : A ∈ S) (hB : B ∈ T) :
      score c (A ∪ B) = score c A + score c B := by
    exact sum_union (disjoint_compl_right.mono (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hB).1)
  calc
    _ ≤ ∑ p ∈ S ×ˢ T, 2 * ((score c p.1)^2 + (score c p.2)^2) := by
      apply sum_le_sum
      intro p hp
      rw [hSplit p.1 p.2 (mem_product.mp hp).1 (mem_product.mp hp).2]
      nlinarith only [sq_nonneg (score c p.1 - score c p.2)]
    _ = 2 * ((T.card : ℝ) * ∑ X ∈ S, (score c X)^2) +
        2 * ((S.card : ℝ) * ∑ X ∈ T, (score c X)^2) := by
      have h₁ : (∑ p ∈ S ×ˢ T, (score c p.1)^2) =
          (T.card : ℝ) * ∑ X ∈ S, (score c X)^2 := by
        rw [sum_product, mul_sum]
        simp only [sum_const, nsmul_eq_mul]
      have h₂ : (∑ p ∈ S ×ˢ T, (score c p.2)^2) =
          (S.card : ℝ) * ∑ X ∈ T, (score c X)^2 := by
        rw [sum_product_right, mul_sum]
        simp only [sum_const, nsmul_eq_mul]
      rw [← mul_sum, sum_add_distrib, h₁, h₂]
      ring
    _ ≤ _ := by
      change (∑ X ∈ S, (score c X)^2) ≤
        (S.card : ℝ) * (k / (I.card : ℝ)) * ∑ x ∈ I, (c x)^2 at hL
      change (∑ X ∈ T, (score c X)^2) ≤
        (T.card : ℝ) * (l / (J.card : ℝ)) * ∑ x ∈ J, (c x)^2 at hR
      rw [hI] at hL
      rw [hJ] at hR
      have hP (x : ℝ) (hx : 0 ≤ x) (f g : ℝ) (hfg : f ≤ g) (U : Finset (Fin a.n)) :
          x * f * (∑ z ∈ U, (c z)^2) ≤ x * g * (∑ z ∈ U, (c z)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfg hx) (sum_nonneg fun _ _ => sq_nonneg _)
      have hL' := hL.trans (hP _ (Nat.cast_nonneg _) _ _ hρk I)
      have hR' := hR.trans (hP _ (Nat.cast_nonneg _) _ _ hρl J)
      have hA := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL' (Nat.cast_nonneg T.card))
        (show (0 : ℝ) ≤ 2 by norm_num)
      have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR' (Nat.cast_nonneg S.card))
        (show (0 : ℝ) ≤ 2 by norm_num)
      have hUniv : ∑ x ∈ I, (c x)^2 + ∑ x ∈ J, (c x)^2 = ∑ x, (c x)^2 := by
        rw [← sum_union disjoint_compl_right, union_compl]
      rw [card_product, Nat.cast_mul, ← hUniv]
      nlinarith only [hA, hB]

end Window
