module

public import Joined.MovedLabels
public import Joined.PositiveRankTail

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

private theorem central_subset_block {a : Parameters} (b : Split a) :
    b.rank 0 ⊆ splitBlock b := by
  intro X hX
  obtain ⟨hx, ho⟩ := mem_filter.mp hX
  exact mem_filter.mpr ⟨hx, ho.le⟩

set_option maxHeartbeats 950000 in
/-- Moving the cut loses at most (2b/r) of the original block.
This follows by summing the exact central incidences at each cut. -/
theorem shifted_block_loss {a : Parameters} (K b : ℕ)
    (hdn : a.d ≤ a.n) (hr : 0 < a.r) (hopen : width a K + b < a.n)
    (hpop : (a.r : ℝ) * (shiftedSplit a K b).g ≤ 2 * (shiftedSplit a K b).N) :
    ((block a K : Family a.n).card : ℝ) * (1 - 2 * b / a.r) ≤
      ((splitBlock (shiftedSplit a K b)).card : ℝ) := by
  let v := shiftedSplit a K b
  let p := Split.pure a K
  let loss (i : Fin b) := (((⟨width a K + i, K⟩ : Split a).rank 0).filter
    (fun X => ∃ x ∈ X, x.val = width a K + i)).card
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast hr
  have htotal := moved_block_card_add (a := a) (width a K) K b hopen.le
  change (splitBlock v).card + (∑ i, loss i) = (splitBlock p).card at htotal
  rw [splitBlock_pure a K] at htotal
  have hTot : ((splitBlock v).card : ℝ) + ∑ i, (loss i : ℝ) = (block a K).card := by
    exact_mod_cast htotal
  have hstep (i : Fin b) : (loss i : ℝ) ≤ (2 / a.r) * (block a K).card := by
    let w : Split a := ⟨width a K + i, K⟩
    have hm : w.m < a.n := by
      have hi := i.isLt
      change width a K + (i : ℕ) < a.n
      omega
    have hn : (0 : ℝ) < w.N := by exact_mod_cast Nat.sub_pos_of_lt hm
    let x : Fin a.n := ⟨w.m, hm⟩
    have heq : ∀ X : Row a.n, (∃ y ∈ X, y.val = width a K + i) ↔ x ∈ X := by
      intro X
      constructor
      · rintro ⟨y, hy, hv⟩
        exact (Fin.ext (show y.val = x.val from hv)) ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hlost : loss i = ((w.rank 0).filter fun X => x ∈ X).card := by
      dsimp only [loss, w]
      simp_rw [heq]
    have hmass := moved_label_mass w x rfl
    rw [splitBlock_succ_sdiff w x rfl, ← hlost] at hmass
    let S := (slice a.n a.d).card
    have hS : (0 : ℝ) < S := by
      have hxS : 0 < (slice a.n a.d).card := by
        rw [slice, card_powersetCard, card_univ, Fintype.card_fin]
        exact Nat.choose_pos hdn
      exact_mod_cast hxS
    have hrate : (w.g : ℝ) / w.N ≤ 2 / a.r := by
      have hNv : (v.N : ℝ) ≤ w.N := by
        exact_mod_cast (show v.N ≤ w.N by
          change a.n - (width a K + b) ≤ a.n - (width a K + (i : ℕ))
          have := i.isLt
          omega)
      apply (div_le_div_iff₀ hn hr₀).mpr
      change (a.r : ℝ) * w.g ≤ 2 * (v.N : ℝ) at hpop
      linarith only [hNv, hpop]
    have hcard : ((w.rank 0).card : ℝ) ≤ (block a K).card := by
      apply Nat.cast_le.mpr
      apply card_le_card
      rw [← splitBlock_pure]
      exact (central_subset_block w).trans (splitBlock_mono (Nat.le_add_right _ _) rfl)
    have hW : 0 ≤ w.W 0 := by unfold Split.W; positivity
    have hMass' : (loss i : ℝ) / S ≤ (2 / (a.r : ℝ)) * ((block a K).card : ℝ) / S := by
      refine hmass.le.trans ?_
      calc
        _ ≤ (2 / (a.r : ℝ)) * w.W 0 := mul_le_mul_of_nonneg_right hrate hW
        _ ≤ _ := by
          change 2 / (a.r : ℝ) * (((w.rank 0).card : ℝ) / S) ≤ _
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) hS.le
    exact (div_le_div_iff_of_pos_right hS).mp hMass'
  have hSum := sum_le_sum (s := (univ : Finset (Fin b))) (fun i _ => hstep i)
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hSum
  change ((block a K).card : ℝ) * (1 - 2 * b / a.r) ≤ (splitBlock v).card
  nlinarith only [hTot, hSum, show (b : ℝ) * (2 / a.r) * (block a K).card =
    (block a K).card * (2 * b / a.r) by ring]

/-- Relative closeness to the pure block implies vanishing rejection
probability averaged over the shifted block. -/
theorem shifted_block_missing_small (c₁ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K b : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let v := shiftedSplit (s.params i) (K i) (b i)
      (((splitBlock v) \ (s.family i)).card : ℝ) ≤ ε * (splitBlock v).card := by
  intro ε hε
  have hclose := h.2.2.2.2.2 (ε / 2) (by positivity)
  have hmove := hb (1 / 4) (by norm_num)
  filter_upwards [shifted_rank_populations c₁ hc₁ s K b h hb, hclose, hmove] with i H HC HM
  dsimp only
  let a := s.params i
  let v := shiftedSplit a (K i) (b i)
  obtain ⟨hposd, hroom, hK, hr, _, hpop⟩ := H
  have hm : width a (K i) + b i < a.n := by
    change 0 < a.d at hposd
    change a.d + (width a (K i) + b i) ≤ a.n at hroom
    omega
  have hR : 0 < a.r := (by decide : 0 < 100).trans_le hr
  have hdn : a.d ≤ a.n := by change a.d + v.m ≤ a.n at hroom; omega
  have hloss := shifted_block_loss (K i) (b i) hdn hR hm hpop
  have hshift : (b i : ℝ) ≤ 1 / 4 * (a.r : ℝ) := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using HM
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * (b i : ℝ) / a.r := by
    have hR' : (0 : ℝ) < a.r := by exact_mod_cast hR
    have h := (div_le_iff₀ hR').mpr (show 2 * (b i : ℝ) ≤ (1 / 2) * (a.r : ℝ) by
      linarith only [hshift])
    linarith only [h]
  have hblock : ((block a (K i)).card : ℝ) / 2 ≤ (splitBlock v).card := by
    have h' := (mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ (block a (K i)).card by positivity)).trans hloss
    linarith only [h']
  have hsubset : (splitBlock v) \ s.family i ⊆
      (s.family i \ block a (K i)) ∪ (block a (K i) \ s.family i) := by
    have hsub : splitBlock v ⊆ block a (K i) := by
      rw [← splitBlock_pure]
      exact splitBlock_mono (Nat.le_add_right _ _) rfl
    intro X hX
    obtain ⟨HX, HD⟩ := mem_sdiff.mp hX
    exact mem_union_right _ (mem_sdiff.mpr ⟨hsub HX, HD⟩)
  have hrel : (relDistance (s.family i) (block a (K i)) : ℝ) ≤ ε / 2 * (block a (K i)).card := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using HC
  calc
    _ ≤ (relDistance (s.family i) (block a (K i)) : ℝ) := by exact_mod_cast card_le_card hsubset
    _ ≤ _ := hrel.trans (by nlinarith only [mul_le_mul_of_nonneg_left hblock hε.le])

end WindowRanks
