module

public import FT.Telescope
public import FT.Pair

@[expose] public section

/-! Minimum positive intersection of two slots (informal-proof.md §2). -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT
variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {S : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {C : Submodule K V} {i j : ι}

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)

lemma Critical.min_pair (H : Critical F S) (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i)
    (h : ratio (F i) ≤ 1) :
    ∃ A ∈ F i, ∃ B ∈ F j,
      finrank K (A.val ⊓ B.val : Submodule K V) ≤ max 1 (k j - (n - k i)) := by
  let dim := fun u : Gr K V (k i) × Gr K V (k j) =>
    finrank K (u.1.val ⊓ u.2.val : Submodule K V)
  obtain ⟨⟨A,B⟩,hab,hm⟩ := ((F i) ×ˢ (F j)).exists_min_image dim
    ((H.ne hi).product (H.ne hj))
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  refine ⟨A,ha,B,hb,?_⟩
  let t := dim (A,B)
  change t ≤ _
  by_contra! ht
  have hl : t ≤ k j := (Submodule.finrank_mono
    (inf_le_right : A.val ⊓ B.val ≤ B.val)).trans B.property.le
  obtain ⟨hi1,hi2⟩ := H.rank i hi
  obtain ⟨hj1,hj2⟩ := H.rank j hj
  have hbound := pair_ratio_bound (F i) (F j) hi1 hj1 hi2 hj2 (t := t)
    (by omega) hl (by omega) h (fun X hx Y hy => hm (X,Y) (mem_product.mpr ⟨hx,hy⟩))
  have hq := card_ge_two K
  have hqt : qnum q t < q^(2*(t-1)) := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by linarith : 1 ≤ q)
      (show t ≤ 2*(t-1) by omega))
    rw [qnum, div_lt_iff₀ (by linarith)]
    nlinarith [show 0 ≤ q^t by positivity]
  exact (not_lt_of_ge hbound) ((H.pair_bounds hi hj hne ha hb).2.trans_lt
    (mul_lt_mul_of_pos_left hqt (mul_pos (H.pos hi) (H.pos hj))))
end FT
