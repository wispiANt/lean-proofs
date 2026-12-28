module

public import Joined.LastTools.Moments
public import Joined.Location.EmbeddingLaw

@[expose] public section

namespace Location

open Finset LastTools

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The small row in a uniform nested pair has its original uniform law. -/
theorem nested_slice_small_mean (M : Finset α) (k l : ℕ) (hkl : k ≤ l) (hl : l ≤ M.card)
    (f : Finset α → ℝ) :
    smean M l (fun Y => smean Y k f) = smean M k f := by
  have h := Window.Location.retained_labels_joint_law M k l hkl (fun _ X => f X)
  have hp : (0:ℝ) < (M.card-k).choose (l-k) := by
    exact_mod_cast Nat.choose_pos (by omega : l-k ≤ M.card-k)
  have hQ (Y : Finset α) (hY : Y ∈ M.powersetCard l) :
      smean Y k f = (∑ X ∈ Y.powersetCard k, f X)/(l.choose k:ℝ) := by
    rw [smean_eq,(mem_powersetCard.mp hY).2]
  have hR (X : Finset α) (hX : X ∈ M.powersetCard k) :
      (∑ _ ∈ (M.powersetCard l).filter (fun Y => X ⊆ Y), f X) =
        ((M.card-k).choose (l-k):ℝ)*f X := by
    rw [sum_const,nsmul_eq_mul,card_filter_powersetCard_subset _ _ _ (mem_powersetCard.mp hX).1
      (by rw [(mem_powersetCard.mp hX).2]; exact hkl),(mem_powersetCard.mp hX).2]
  rw [smean_eq, smean_eq,sum_congr rfl hQ,← sum_div, div_div,mul_comm (l.choose k:ℝ),h]
  rw [sum_congr rfl hR,← mul_sum,mul_comm (M.card.choose k:ℝ),← div_div,mul_div_cancel_left₀ _ hp.ne']

/-- The large and small marginals of a uniform nested pair can be used
in opposite parts of a row. This lifts any pointwise exchange order
to the corresponding conditional rank means. -/
theorem nested_rank_means_le (A : Finset α) (B : Finset β) (k l : ℕ)
    (hk : k+1 ≤ A.card) (hl : l+1 ≤ B.card)
    (f : Finset α → Finset β → ℝ)
    (h : ∀ U ∈ A.powersetCard (k+1), ∀ V ∈ B.powersetCard (l+1),
      ∀ U' ∈ U.powersetCard k, ∀ V' ∈ V.powersetCard l, f U V' ≤ f U' V) :
    smean A (k+1) (fun U => smean B l (f U)) ≤
      smean A k (fun U' => smean B (l+1) (f U')) := by
  calc
    _ = smean A (k+1) (fun U => smean B (l+1) (fun V =>
        smean U k (fun _ => smean V l (f U)))) := by
      apply smean_congr
      intro U hU hUk
      rw [← nested_slice_small_mean B l (l+1) (by omega) hl (f U)]
      apply smean_congr
      intro V _ _
      symm
      exact smean_const (k := k) (show k ≤ U.card by omega) _
    _ ≤ smean A (k+1) (fun U => smean B (l+1) (fun V =>
        smean U k (fun U' => smean V l (fun _ => f U' V)))) := by
      apply smean_mono
      intro U hU hkU
      apply smean_mono
      intro V hV hlV
      apply smean_mono
      intro U' hU' hkU'
      apply smean_mono
      intro V' hV' hlV'
      exact h U (mem_powersetCard.mpr ⟨hU,hkU⟩) V (mem_powersetCard.mpr ⟨hV,hlV⟩)
        U' (mem_powersetCard.mpr ⟨hU',hkU'⟩) V' (mem_powersetCard.mpr ⟨hV',hlV'⟩)
    _ = smean A k (fun U' => smean B (l+1) (f U')) := by
      rw [← nested_slice_small_mean A k (k+1) (by omega) hk (fun U' => smean B (l+1) (f U'))]
      apply smean_congr
      intro U _ _
      have hh (V : Finset β) (_ : V ⊆ B) (hVl : V.card = l+1) :
          smean U k (fun U' => smean V l (fun _ => f U' V)) =
            smean U k (fun U' => f U' V) := by
        apply smean_congr
        intro U' _ _
        exact smean_const (k := l) (show l ≤ V.card by omega) _
      rw [smean_congr hh]
      simp_rw [smean_eq,← sum_div,div_div]
      rw [sum_comm,mul_comm]

end Location
