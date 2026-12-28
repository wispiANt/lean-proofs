module

public import FixedProof.Last.RowSplit

@[expose] public section

/-! Partial sums of scores over some of the places of a cell. A cell of a position set `X` is a set `Q` of places on one side, all in `X` or
all outside `X`: transpositions of `Q` keep `X` and the sides. Given `σ X`, the scores at the places of `Q` are exchangeable. -/
open Finset
open scoped Pointwise

namespace Last.Sc
variable {n m : ℕ}

/-- transpositions of two places of `Q` keep the sides and `X` -/
structure Cell (m : ℕ) (X Q : Finset (Fin n)) : Prop where
  side : ∀ x ∈ Q, ∀ y ∈ Q, (x.val < m ↔ y.val < m)
  same : ∀ x ∈ Q, ∀ y ∈ Q, (x ∈ X ↔ y ∈ X)

variable {X Q J : Finset (Fin n)}

theorem Cell.swap_mem (q : Cell m X Q) {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q) : Equiv.swap x y ∈ sides n m := fun z => by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; exact q.side _ hy _ hx
  · rw [h2]; exact q.side _ hx _ hy
  · rfl

theorem Cell.swap_smul (q : Cell m X Q) {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q) : Equiv.swap x y • X = X := by
  ext z
  rw [mem_smul_iff, Equiv.swap_inv, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; exact q.same _ hy _ hx
  · rw [h2]; exact q.same _ hx _ hy
  · rfl

/-- one place of the cell is as good as another one -/
theorem Cell.one (q : Cell m X Q) {x y : Fin n} (hx : x ∈ Q) (hy : y ∈ Q) (f : Finset (Fin n) → ℝ) (c : Fin n → ℝ) :
    avg n m (fun σ => f (σ • X) * c (σ x)) = avg n m fun σ => f (σ • X) * c (σ y) := by
  rw [← avg_mul_right (q.swap_mem hx hy)]
  simp only [mul_smul, q.swap_smul hx hy, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- one pair of places is as good as another one -/
theorem Cell.two (q : Cell m X Q) {x y x' y' : Fin n} (hx : x ∈ Q) (hy : y ∈ Q) (hx' : x' ∈ Q) (hy' : y' ∈ Q) (h : x ≠ y) (h' : x' ≠ y')
    (f : Finset (Fin n) → ℝ) (c : Fin n → ℝ) :
    avg n m (fun σ => f (σ • X) * (c (σ x) * c (σ y))) = avg n m fun σ => f (σ • X) * (c (σ x') * c (σ y')) := by
  set y₁ := Equiv.swap x x' y with hy1
  have m1 : y₁ ∈ Q := by rw [hy1, Equiv.swap_apply_def]; split_ifs <;> assumption
  have e1 : y₁ ≠ x' := by
    intro e; exact h ((Equiv.swap x x').injective (e.trans (Equiv.swap_apply_left x x').symm)).symm
  have s1 : avg n m (fun σ => f (σ • X) * (c (σ x) * c (σ y))) = avg n m fun σ => f (σ • X) * (c (σ x') * c (σ y₁)) := by
    rw [← avg_mul_right (q.swap_mem hx hx')]
    simp only [mul_smul, q.swap_smul hx hx', Equiv.Perm.mul_apply, Equiv.swap_apply_left, hy1]
  rw [s1, ← avg_mul_right (q.swap_mem m1 hy')]
  simp only [mul_smul, q.swap_smul m1 hy', Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne e1.symm h']

/-- the mean of a partial sum -/
theorem Cell.first (q : Cell m X Q) (hJ : J ⊆ Q) (f : Finset (Fin n) → ℝ) (c : Fin n → ℝ) :
    (Q.card : ℝ) * avg n m (fun σ => f (σ • X) * ∑ x ∈ J, c (σ x)) = J.card * avg n m fun σ => f (σ • X) * ∑ x ∈ Q, c (σ x) := by
  have e : ∀ I : Finset (Fin n), avg n m (fun σ => f (σ • X) * ∑ x ∈ I, c (σ x)) = ∑ x ∈ I, avg n m fun σ => f (σ • X) * c (σ x) := fun I => by
    rw [← avg_sum]; exact avg_congr fun σ _ => mul_sum _ _ _
  rw [e, e]
  rcases Q.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · rw [subset_empty.mp hJ]
  rw [sum_congr rfl fun x hx => q.one (hJ hx) hz f c, sum_congr rfl fun x hx => q.one hx hz f c, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem sq_split (J : Finset (Fin n)) (a : Fin n → ℝ) : (∑ x ∈ J, a x) ^ 2 = ∑ x ∈ J, a x ^ 2 + ∑ p ∈ J.offDiag, a p.1 * a p.2 := by
  rw [sq, sum_mul_sum, ← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag J), sum_diag]
  simp only [sq]

/-- the second moment of a partial sum -/
theorem Cell.second (q : Cell m X Q) (hJ : J ⊆ Q) {f : Finset (Fin n) → ℝ} (hf : ∀ X, 0 ≤ f X) (c : Fin n → ℝ) :
    avg n m (fun σ => f (σ • X) * (∑ x ∈ J, c (σ x)) ^ 2) ≤ (J.card : ℝ) / Q.card * (normSq c * avg n m fun σ => f (σ • X)) +
      ((J.card : ℝ) / Q.card) ^ 2 * avg n m fun σ => f (σ • X) * (∑ x ∈ Q, c (σ x)) ^ 2 := by
  have cJ : J.card ≤ Q.card := card_le_card hJ
  have R0 : 0 ≤ avg n m fun σ => f (σ • X) * (∑ x ∈ Q, c (σ x)) ^ 2 := avg_nonneg fun σ _ => mul_nonneg (hf _) (sq_nonneg _)
  have N0 : 0 ≤ normSq c := sum_nonneg fun _ _ => sq_nonneg _
  have F0 : 0 ≤ avg n m fun σ => f (σ • X) := avg_nonneg fun σ _ => hf _
  rcases J.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have k0 : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.mpr ⟨z, hJ hz⟩
  have cJ' : (J.card : ℝ) ≤ Q.card := by exact_mod_cast cJ
  -- squares and mixed terms over a subset
  have dec : ∀ I : Finset (Fin n), avg n m (fun σ => f (σ • X) * (∑ x ∈ I, c (σ x)) ^ 2) =
      ∑ x ∈ I, avg n m (fun σ => f (σ • X) * c (σ x) ^ 2) + ∑ p ∈ I.offDiag, avg n m fun σ => f (σ • X) * (c (σ p.1) * c (σ p.2)) := fun I => by
    rw [← avg_sum, ← avg_sum, ← avg_add]
    refine avg_congr fun σ _ => ?_
    rw [sq_split, mul_add, mul_sum, mul_sum]
  set a := avg n m fun σ => f (σ • X) * c (σ z) ^ 2 with ha
  have a0 : 0 ≤ a := avg_nonneg fun σ _ => mul_nonneg (hf _) (sq_nonneg _)
  have sa : ∀ I ⊆ Q, ∑ x ∈ I, avg n m (fun σ => f (σ • X) * c (σ x) ^ 2) = I.card * a := fun I hI => by
    rw [sum_congr rfl fun x hx => q.one (hI hx) (hJ hz) f fun y => c y ^ 2, sum_const, nsmul_eq_mul]
  have qa : Q.card * a ≤ normSq c * avg n m fun σ => f (σ • X) := by
    rw [← sa Q le_rfl, ← avg_sum, ← avg_mul]
    refine avg_mono fun σ _ => ?_
    rw [← mul_sum, mul_comm (normSq c)]
    refine mul_le_mul_of_nonneg_left ?_ (hf _)
    unfold normSq
    rw [← Equiv.sum_comp σ fun x => c x ^ 2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have pa : (J.card : ℝ) * a ≤ (J.card : ℝ) / Q.card * (normSq c * avg n m fun σ => f (σ • X)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ k0]
    calc _ = J.card * (Q.card * a) := by ring
      _ ≤ _ := by gcongr
  rw [dec J, sa J hJ]
  by_cases h1 : J.card = 1
  · have : J.offDiag = ∅ := by rw [← card_eq_zero, offDiag_card, h1]
    rw [this, sum_empty, add_zero]
    exact pa.trans (le_add_of_nonneg_right (by positivity))
  · have J2 : 2 ≤ J.card := by have := card_pos.mpr ⟨z, hz⟩; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < J.card by omega)
    set b := avg n m fun σ => f (σ • X) * (c (σ x) * c (σ y))
    have sb : ∀ I ⊆ Q, ∑ p ∈ I.offDiag, avg n m (fun σ => f (σ • X) * (c (σ p.1) * c (σ p.2))) = (I.card * I.card - I.card : ℝ) * b := fun I hI => by
      rw [sum_congr rfl fun p hp => by
        obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hp
        exact q.two (hI h1) (hI h2) (hJ hx) (hJ hy) h3 hxy f c, sum_const, nsmul_eq_mul, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
      push_cast; rfl
    have hR := dec Q
    rw [sa Q le_rfl, sb Q le_rfl] at hR
    rw [sb J hJ, hR]
    have j2 : (2 : ℝ) ≤ J.card := by exact_mod_cast J2
    set j : ℝ := (J.card : ℝ)
    set k : ℝ := (Q.card : ℝ)
    rcases le_total 0 b with hb | hb
    · have : (j * j - j) * b ≤ (j / k) ^ 2 * (k * a + (k * k - k) * b) := by
        have e : (j / k) ^ 2 * (k * a + (k * k - k) * b) = (j / k) ^ 2 * (k * a) + (j * j - j * (j / k)) * b := by field_simp
        rw [e]
        have h2 : j / k ≤ 1 := (div_le_one k0).mpr cJ'
        have h3 : 0 ≤ (j / k) ^ 2 * (k * a) := by positivity
        have h4 : j * (j / k) ≤ j * 1 := by gcongr
        nlinarith
      linarith
    · have h3 : (j * j - j) * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hb
      have : 0 ≤ (j / k) ^ 2 * (k * a + (k * k - k) * b) := by rw [← hR]; positivity
      linarith

end Last.Sc
