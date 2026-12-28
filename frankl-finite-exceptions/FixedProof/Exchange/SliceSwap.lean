module

public import Joined.Last.Avg
public import Joined.Last.Levels
public import Joined.Last.LevelsB
public import Joined.Last.LevelsD
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import FixedProof.Exchange.Transpositions
public import Joined.Last.LevelsE

@[expose] public section

/-! The transposition difference of a disjoint average, expressed using
the one-intersection comparison on slices. -/

open Finset
open scoped BigOperators Classical
open Last.Lev

namespace Exchange
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem swap_image_cross (X : Finset α) {x y : α} (hx : x ∈ X) (hy : y ∉ X) :
    X.image (Equiv.swap x y) = insert y (X.erase x) := by
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  ext z
  rw [mem_image, mem_insert, mem_erase]
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases hu' : u = x
    · subst u; exact .inl (Equiv.swap_apply_left _ _)
    · have huy : u ≠ y := fun e => hy (e ▸ hu)
      rw [Equiv.swap_apply_of_ne_of_ne hu' huy]
      exact .inr ⟨hu', hu⟩
  · rintro (rfl | ⟨hz, hz'⟩)
    · exact ⟨x, hx, Equiv.swap_apply_left _ _⟩
    · exact ⟨z, hz', Equiv.swap_apply_of_ne_of_ne hz (fun e => hy (e ▸ hz' : y ∈ X))⟩

theorem swap_image_same (X : Finset α) {x y : α} (h : x ∈ X ↔ y ∈ X) :
    X.image (Equiv.swap x y) = X := by
  have hx (z : α) : Equiv.swap x y z ∈ X ↔ z ∈ X := by
    simp only [Equiv.swap_apply_def]
    split_ifs with hzx hzy
    · subst z; exact h.symm
    · subst z; exact h
    · rfl
  ext z
  rw [mem_image]
  exact ⟨fun ⟨w, hw, e⟩ => e ▸ (hx w).2 hw,
    fun hz => ⟨Equiv.swap x y z, (hx z).2 hz, by simp⟩⟩

/-- The ordered-pair transposition average differs from the current value
only when one position is inside the row and the other is outside. -/
theorem swap_diff_slice (X : Finset α) (g : Finset α → ℝ) :
    (𝔼 x : α, 𝔼 y : α, (g (X.image (Equiv.swap x y)) - g X)) =
      (2 * X.card * (Xᶜ).card / (Fintype.card α : ℝ) ^ 2) *
        (exc (univ : Finset α) g X - g X) := by
  classical
  let f := fun x y => g (X.image (Equiv.swap x y)) - g X
  have hsame₁ (x) (hx : x ∈ X) (y) (hy : y ∈ X) : f x y = 0 := by
    simp only [f, swap_image_same X (iff_of_true hx hy), sub_self]
  have hsame₂ (x) (hx : x ∈ Xᶜ) (y) (hy : y ∈ Xᶜ) : f x y = 0 := by
    simp only [f, swap_image_same X (iff_of_false (mem_compl.1 hx) (mem_compl.1 hy)), sub_self]
  have sym (x y) : f x y = f y x := by simp only [f, Equiv.swap_comm x y]
  have split (h : α → ℝ) : (∑ z, h z) = (∑ z ∈ X, h z) + ∑ z ∈ Xᶜ, h z := by
    rw [← sum_union (disjoint_compl_right : Disjoint X Xᶜ), union_compl]
  have sum : (∑ x, ∑ y, f x y) = 2 * ∑ x ∈ X, ∑ y ∈ Xᶜ, f x y := by
    rw [split (fun x => ∑ y, f x y)]
    simp_rw [split (fun y => f _ y), sum_add_distrib]
    have z1 : (∑ x ∈ X, ∑ y ∈ X, f x y) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => hsame₁ x hx y hy
    have z2 : (∑ x ∈ Xᶜ, ∑ y ∈ Xᶜ, f x y) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => hsame₂ x hx y hy
    rw [z1, z2, zero_add, add_zero, sum_comm (s := Xᶜ) (t := X)]
    congr 1
    simp_rw [sym]
    ring
  by_cases hx : X.Nonempty
  · by_cases hy : (Xᶜ).Nonempty
    · have hA : (0 : ℝ) < X.card := by exact_mod_cast hx.card_pos
      have hB : (0 : ℝ) < (Xᶜ).card := by exact_mod_cast hy.card_pos
      have hM : (0 : ℝ) < Fintype.card α := by
        exact_mod_cast (hx.card_pos.trans_le (card_le_univ X))
      have sumCross : (∑ x ∈ X, ∑ y ∈ Xᶜ, f x y) =
          (X.card : ℝ) * (Xᶜ).card * (exc (univ : Finset α) g X - g X) := by
        have eq : (𝔼 x ∈ X, 𝔼 y ∈ Xᶜ, f x y) =
            𝔼 x ∈ X, 𝔼 y ∈ Xᶜ, (g (insert y (X.erase x)) - g X) := by
          apply expect_congr rfl
          intro x hx
          apply expect_congr rfl
          intro y hy
          dsimp [f]
          rw [swap_image_cross X hx (mem_compl.1 hy)]
        simp only [expect_sub_distrib, expect_const hy, expect_const hx, ← compl_eq_univ_sdiff] at eq
        rw [exc_apply, ← compl_eq_univ_sdiff, ← eq]
        simp_rw [expect_eq_sum_div_card, ← sum_div]
        field_simp
      change (𝔼 x : α, 𝔼 y : α, f x y) = _
      simp_rw [Fintype.expect_eq_sum_div_card, ← sum_div]
      rw [sum, sumCross]
      field_simp
    · have hX : Xᶜ = ∅ := not_nonempty_iff_eq_empty.1 hy
      change (𝔼 x : α, 𝔼 y : α, f x y) = _
      simp only [hX, card_empty, Nat.cast_zero, mul_zero, zero_div, zero_mul]
      simp_rw [Fintype.expect_eq_sum_div_card, ← sum_div]
      simp [sum, hX]
  · have he : X = ∅ := not_nonempty_iff_eq_empty.1 hx
    simp [he]

private theorem image_disj_family (X : Finset α) (B : ℕ) (s : Equiv.Perm α) :
    (powersetCard B (Xᶜ)).image (fun Y => Y.image s) = powersetCard B ((X.image s)ᶜ) := by
  ext Z
  constructor
  · intro h
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 h
    obtain ⟨hy, hc⟩ := mem_powersetCard.1 hY
    refine mem_powersetCard.2 ⟨?_, by rw [card_image_of_injective _ s.injective, hc]⟩
    intro z hz
    obtain ⟨y, hy', rfl⟩ := mem_image.1 hz
    exact mem_compl.2 (fun h => by
      obtain ⟨x, hx, e⟩ := mem_image.1 h
      exact (mem_compl.1 (hy hy')) (s.injective e ▸ hx))
  · intro h
    obtain ⟨hz, hc⟩ := mem_powersetCard.1 h
    refine mem_image.2 ⟨Z.image s.symm, mem_powersetCard.2 ⟨?_, by
      rw [card_image_of_injective _ s.symm.injective, hc]⟩, ?_⟩
    · intro y hy
      obtain ⟨z, hz', rfl⟩ := mem_image.1 hy
      exact mem_compl.2 fun he => (mem_compl.1 (hz hz'))
        (mem_image.2 ⟨s.symm z, he, s.apply_symm_apply z⟩)
    · rw [image_image, Equiv.self_comp_symm, image_id]

theorem dis_image (X : Finset α) (B : ℕ) (s : Equiv.Perm α) (g : Finset α → ℝ) :
    dis (univ : Finset α) B g (X.image s) =
      dis (univ : Finset α) B (fun Y => g (Y.image s)) X := by
  rw [dis_apply, dis_apply, ← compl_eq_univ_sdiff, ← compl_eq_univ_sdiff, ← image_disj_family,
    expect_image (image_injective s.injective).injOn]

/-- The full transposition Laplacian of the disjoint averaging operator.
Its real coefficient avoids any convention about ordering transpositions. -/
theorem terminal_slice_dir {A B : ℕ} {X : Finset α} (hX : X.card = A)
    (hB : 0 < B) (hAB : A + B < Fintype.card α) (g : Finset α → ℝ) :
    (𝔼 x : α, 𝔼 y : α,
      (dis (univ : Finset α) B g X - dis (univ : Finset α) B g (X.image (Equiv.swap x y)))) =
      (2 * A * B / (Fintype.card α : ℝ) ^ 2) *
        (dis (univ : Finset α) B g X - one (univ : Finset α) B g X) := by
  let M := Fintype.card α
  have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le _ |>.trans_lt hAB)
  have hs : A + B < (univ : Finset α).card := by simpa [M] using hAB
  have hm : X ∈ powersetCard A (univ : Finset α) := mem_powersetCard.2 ⟨subset_univ _, hX⟩
  have neg (x y : α) : dis (univ : Finset α) B g X -
      dis (univ : Finset α) B g (X.image (Equiv.swap x y)) =
      -(dis (univ : Finset α) B g (X.image (Equiv.swap x y)) - dis (univ : Finset α) B g X) := by ring
  simp_rw [neg, expect_neg_distrib, dis_image, dis_apply, ← expect_sub_distrib]
  have turn : (𝔼 x : α, 𝔼 y : α, 𝔼 Y ∈ powersetCard B ((univ : Finset α) \ X),
        (g (Y.image (Equiv.swap x y)) - g Y)) =
      𝔼 Y ∈ powersetCard B ((univ : Finset α) \ X),
        𝔼 x : α, 𝔼 y : α, (g (Y.image (Equiv.swap x y)) - g Y) := by
    simp_rw [show ∀ x : α, (𝔼 y : α, 𝔼 Y ∈ powersetCard B ((univ : Finset α) \ X),
        (g (Y.image (Equiv.swap x y)) - g Y)) = 𝔼 Y ∈ powersetCard B ((univ : Finset α) \ X),
          𝔼 y : α, (g (Y.image (Equiv.swap x y)) - g Y) from fun _ => expect_comm _ _ _]
    exact expect_comm _ _ _
  rw [turn]
  have key (Y : Finset α) (hY : Y ∈ powersetCard B ((univ : Finset α) \ X)) :
      (𝔼 x : α, 𝔼 y : α, (g (Y.image (Equiv.swap x y)) - g Y)) =
        (2 * B * ((M - B : ℕ) : ℝ) / (M : ℝ) ^ 2) * (exc (univ : Finset α) g Y - g Y) := by
    rw [swap_diff_slice, card_compl, (mem_powersetCard.1 hY).2]
  rw [expect_congr rfl key, ← mul_expect, expect_sub_distrib]
  change -((2 * B * ((M - B : ℕ) : ℝ) / (M : ℝ) ^ 2) *
      (dis (univ : Finset α) B (exc (univ : Finset α) g) X - dis (univ : Finset α) B g X)) =
      (2 * A * B / (M : ℝ) ^ 2) *
        (dis (univ : Finset α) B g X - one (univ : Finset α) B g X)
  rw [dis_exc hB hs hm]
  simp only [card_univ]
  dsimp only [M] at *
  have hMB : (0 : ℝ) < (Fintype.card α - B : ℕ) := by exact_mod_cast (by omega : 0 < Fintype.card α - B)
  have z : ((Fintype.card α - B : ℕ) : ℝ) * ((Fintype.card α - B : ℕ) : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ hMB.ne'
  calc
    _ = (((Fintype.card α - B : ℕ) : ℝ) * ((Fintype.card α - B : ℕ) : ℝ)⁻¹) *
        (2 * A * B / (Fintype.card α : ℝ)^2 *
          (dis (univ : Finset α) B g X - one (univ : Finset α) B g X)) := by ring
    _ = _ := by rw [z, one_mul]

end Exchange
