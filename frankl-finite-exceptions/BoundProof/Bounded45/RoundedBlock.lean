module

public import BoundProof.Bounded45.Rounding
public import BoundProof.First45.Label
public import BoundProof.Bounded45.WindowWeights

@[expose] public section

/-! Finite estimates connecting weight rounding to the initial model in §6. -/

namespace Bounded45

open Finset First45
open scoped BigOperators

/-- In the mirrored labelling, the points whose weights round to one form
a terminal interval. -/
theorem roundedBlock_eq_Ico {n : ℕ} {w : ℕ → ℝ} (hw : Monotone w) :
    let B := (range n).filter fun x => 1 / 2 ≤ w x
    B = Ico (n - B.card) n := by
  classical
  let B := (range n).filter fun x => 1 / 2 ≤ w x
  change B = Ico (n - B.card) n
  by_cases hB : B.Nonempty
  · let lo := B.min' hB
    have hlo := mem_filter.mp (min'_mem B hB)
    have he : B = Ico lo n := by
      ext x
      simp only [mem_Ico]
      constructor
      · intro hx
        exact ⟨min'_le _ _ hx, mem_range.mp (mem_filter.mp hx).1⟩
      · intro hx
        exact mem_filter.mpr ⟨mem_range.mpr hx.2, hlo.2.trans (hw hx.1)⟩
    have hc : B.card = n - lo := by rw [he, Nat.card_Ico]
    rw [hc, Nat.sub_sub_self (mem_range.mp hlo.1).le]
    exact he
  · have he : B = ∅ := not_nonempty_iff_eq_empty.mp hB
    rw [he, card_empty, Nat.sub_zero, Ico_self]

/-- Weighted rounding loss summed over the uniform layer. Each label is in
the same fraction of the sets, so the total loss depends only on the sum
of its individual losses over the ground set. -/
theorem roundingError_layer_le {n d : ℕ} (hd : d ≤ n) (w : ℕ → ℝ) :
    (∑ X ∈ (range n).powersetCard d, roundingError w X) ≤
      (n.choose d : ℝ) * ((d : ℝ) / n) * roundingError w (range n) := by
  classical
  simp only [roundingError]
  rw [mul_sum]
  have hsum : ∑ X ∈ (range n).powersetCard d, ∑ x ∈ X, |w x - roundedWeight (w x)| =
      ∑ x ∈ range n, ∑ X ∈ (range n).powersetCard d,
        (if x ∈ X then |w x - roundedWeight (w x)| else 0) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro X hX
    rw [← sum_filter]
    congr 1
    exact (filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powersetCard.mp hX).1)).symm
  rw [hsum]
  apply sum_le_sum
  intro x hx
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hLayer : d ≤ (range n).card := by simpa only [card_range] using hd
  have hm := avg_mem1 (S := range n) (a := d) (i := x) hx hLayer
  have hcard := card_filter_ind ((range n).powersetCard d) (fun X => x ∈ X)
  unfold LastStretch.avg at hm
  rw [← hcard, card_range] at hm
  have hp : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  calc
    _ ≤ ((d : ℝ) / n) * n.choose d := (div_le_iff₀ hp).1 hm
    _ = _ := mul_comm _ _

/-- Every member with a large rounding loss belongs to a set of density
at most the mean loss divided by the threshold. -/
theorem roundingDiscard_le {n d : ℕ} (hd : d ≤ n) (w : ℕ → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ((((range n).powersetCard d).filter fun X => η ≤ roundingError w X).card : ℝ) ≤
      ((d : ℝ) / n * roundingError w (range n) / η) * (n.choose d : ℝ) := by
  refine (markov ((range n).powersetCard d) (roundingError w)
    (fun X _ => sum_nonneg fun _ _ => abs_nonneg _) hη (roundingError_layer_le hd w)).trans_eq ?_
  ring

/-- Discarding sets with large rounding loss or a label between the two cuts
bounds the one-sided difference from the comparison model. -/
theorem nearModel_of_rounding {r t n d K : ℕ} {D G : Finset (Finset ℕ)}
    {w : ℕ → ℝ} {e η : ℝ} (hr : 0 < r) (hη : 0 < η) (hd : d ≤ n)
    (hm : t + r * K ≤ n) (hw : Monotone w)
    (hD : D ⊆ (range n).powersetCard d)
    (hweights : ∀ X ∈ G, (∑ x ∈ X, w x) ≤ ((∑ x ∈ range n, w x) - t) / r + e)
    (hgap : (((range n).filter fun x => 1 / 2 ≤ w x).card - (t : ℝ)) / r +
      roundingError w (range n) / r + e + η < K + 1) :
    let m := t + r * K
    let m' := ((range n).filter fun x => 1 / 2 ≤ w x).card
    ((D \ model n d (n - m) K).card : ℝ) ≤ ((D \ G).card : ℝ) +
      (((d : ℝ) / n * roundingError w (range n) / η) +
        (d : ℝ) * |(m' : ℝ) - m| / n) * (n.choose d : ℝ) := by
  classical
  let m := t + r * K
  let A := (range n).filter fun x => 1 / 2 ≤ w x
  let m' := A.card
  let V := (range n).powersetCard d
  let a := n - m'
  let b := n - m
  let Z := Ico (min a b) (max a b)
  let E := V.filter fun X => η ≤ roundingError w X
  let E' := V.filter fun X => (1 : ℝ) ≤ (X ∩ Z).card
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have ha : a ≤ n := Nat.sub_le _ _
  have hb : b ≤ n := Nat.sub_le _ _
  have hZ : Z ⊆ range n := by
    intro x hx
    exact mem_range.mpr ((mem_Ico.mp hx).2.trans_le (max_le ha hb))
  have hm' : m' ≤ n := (card_filter_le _ _).trans_eq (card_range _)
  have hA : A = Ico a n := roundedBlock_eq_Ico hw
  have hcover : D \ model n d b K ⊆ (D \ G) ∪ E ∪ E' := by
    intro X hX
    obtain ⟨hXD, hbad⟩ := mem_sdiff.mp hX
    by_cases hXG : X ∈ G
    · by_cases hE : η ≤ roundingError w X
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hD hXD, hE⟩))
      · by_cases hE' : (1 : ℝ) ≤ (X ∩ Z).card
        · exact mem_union_right _ (mem_filter.mpr ⟨hD hXD, hE'⟩)
        · exfalso
          have hdis : X ∩ Z = ∅ := by
            apply card_eq_zero.mp
            have hh : ¬ 1 ≤ (X ∩ Z).card := by exact_mod_cast hE'
            omega
          obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (hD hXD)
          have hcut : X \ range b = X.filter (fun x => 1 / 2 ≤ w x) := by
            have hfilter : X.filter (fun x => 1 / 2 ≤ w x) = X ∩ A := by
              ext x
              simp only [A, mem_filter, mem_inter, mem_range]
              exact ⟨fun h => ⟨h.1, mem_range.mp (hsub h.1), h.2⟩,
                fun h => ⟨h.1, h.2.2⟩⟩
            rw [hfilter, hA]
            ext x
            have haB (hx : x ∈ X) : a ≤ x ↔ b ≤ x := by
              have hnot : x ∉ Z := by
                intro hxZ
                have hc := mem_inter.mpr ⟨hx, hxZ⟩
                simp [hdis] at hc
              simp only [Z, mem_Ico] at hnot
              constructor <;> intro h <;> by_contra! h'
              · exact hnot ⟨(min_le_left _ _).trans h, h'.trans_le (le_max_right _ _)⟩
              · exact hnot ⟨(min_le_right _ _).trans h, h'.trans_le (le_max_left _ _)⟩
            simp only [mem_sdiff, mem_range, not_lt, mem_inter, mem_Ico]
            exact ⟨fun h => ⟨h.1, (haB h.1).2 h.2, mem_range.mp (hsub h.1)⟩,
              fun h => ⟨h.1, (haB h.1).1 h.2.1⟩⟩
          apply hbad
          refine mem_model.mpr ⟨hsub, hcard, ?_⟩
          rw [hcut]
          apply roundedRank_le (range n) X w hrR K (hweights X hXG)
          linarith [lt_of_not_ge hE]
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hXD, hXG⟩))
  have hZcard : (Z.card : ℝ) = |(m' : ℝ) - m| := by
    rcases le_total m m' with h | h
    · have hab : a ≤ b := Nat.sub_le_sub_left h n
      rw [show Z = Ico a b by simp [Z, min_eq_left hab, max_eq_right hab], Nat.card_Ico,
        Nat.cast_sub hab, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      dsimp only [a, b]
      rw [Nat.cast_sub hm, Nat.cast_sub hm']
      ring
    · have hab : b ≤ a := Nat.sub_le_sub_left h n
      rw [show Z = Ico b a by simp [Z, min_eq_right hab, max_eq_left hab], Nat.card_Ico,
        Nat.cast_sub hab, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      dsimp only [a, b]
      rw [Nat.cast_sub hm, Nat.cast_sub hm']
      ring
  have hE := roundingDiscard_le hd w hη
  have hE' := windowDiscard_le hZ (by simpa only [card_range] using hd)
    (y := 1) zero_lt_one
  rw [card_range, hZcard, div_one] at hE'
  have hcard : ((D \ model n d b K).card : ℝ) ≤
      ((D \ G).card : ℝ) + E.card + E'.card := by
    exact_mod_cast (card_le_card hcover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  change (E.card : ℝ) ≤ _ at hE
  change (E'.card : ℝ) ≤ _ at hE'
  change ((D \ model n d b K).card : ℝ) ≤ _
  linarith only [hcard, hE, hE']

end Bounded45
