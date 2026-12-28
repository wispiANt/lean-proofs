module

public import Joined.MovedLabels
public import Joined.RankLinks

@[expose] public section

open Finset Window
open scoped Pointwise

namespace WindowRanks

theorem hits_card_le_sum {n : ℕ} (S : Family n) (B : Row n) :
    (S.filter fun X => ¬ Disjoint X B).card ≤
      ∑ y ∈ B, (S.filter fun X => y ∈ X).card := by
  classical
  have h : (S.filter fun X => ¬ Disjoint X B) = B.biUnion fun y => S.filter (y ∈ ·) := by
    ext X
    simp only [mem_filter, mem_biUnion, disjoint_left, not_forall, not_not]
    tauto
  rw [h]
  exact card_biUnion_le

theorem density_subset_error {Ω : Type*} (S T : Finset Ω) (hT : T ⊆ S)
    (hT₀ : T.Nonempty) (p : Ω → Prop) [DecidablePred p] :
    |density S p - density T p| ≤ ((S.card : ℝ) - T.card) / S.card := by
  classical
  let U := S \ T
  have hS : 0 < (S.card : ℝ) := by exact_mod_cast (hT₀.mono hT).card_pos
  have hT' : 0 < (T.card : ℝ) := by exact_mod_cast hT₀.card_pos
  have hn : (U.card : ℝ) + T.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hT
  have ha : (T.filter p).card ≤ T.card := card_filter_le _ _
  have hb : (U.filter p).card ≤ U.card := card_filter_le _ _
  have he : ((U.filter p).card : ℝ) + (T.filter p).card = (S.filter p).card := by
    have H : T.filter p ⊆ S.filter p := filter_subset_filter _ hT
    have H' : S.filter p \ T.filter p = U.filter p := by
      ext x
      simp only [U, mem_filter, mem_sdiff]
      tauto
    have H'' := card_sdiff_add_card_eq_card H
    rw [H'] at H''
    exact_mod_cast H''
  have ha' : (0 : ℝ) ≤ (T.filter p).card := by positivity
  have hb' : (0 : ℝ) ≤ (U.filter p).card := by positivity
  have hqa : (T.filter p).card / (T.card : ℝ) ≤ 1 :=
    (div_le_one hT').mpr (by exact_mod_cast ha)
  have hqa' : (0 : ℝ) ≤ (T.filter p).card / (T.card : ℝ) := by positivity
  have hqb : ((U.filter p).card : ℝ) ≤ U.card := by exact_mod_cast hb
  have hd : density S p - density T p =
      (((U.filter p).card : ℝ) - (U.card : ℝ) * density T p) / S.card := by
    unfold density
    field_simp [hS.ne', hT'.ne']
    linarith only [congrArg (fun z : ℝ => z * (T.card : ℝ)) he,
      congrArg (fun z : ℝ => z * ((T.filter p).card : ℝ)) hn]
  rw [hd, abs_div, abs_of_nonneg hS.le]
  apply div_le_div_of_nonneg_right _ hS.le
  have hU₀ : (0 : ℝ) ≤ U.card := by positivity
  have hh₁ := mul_nonneg hU₀ hqa'
  have hh₂ := mul_le_mul_of_nonneg_left hqa hU₀
  unfold density at *
  rw [abs_le]
  constructor <;> linarith only [hh₁,hh₂,hb',hqb,hn]

/-- If two uniform experiments agree on avoiding a specified set of labels,
their event probabilities differ by at most the sum of the hit probabilities. -/
theorem density_error_of_common_avoidance {n : ℕ} (S T : Family n) (B : Row n)
    (hCommon : S.filter (fun X => Disjoint X B) = T.filter (fun X => Disjoint X B))
    (hne : (S.filter fun X => Disjoint X B).Nonempty)
    (p : Row n → Prop) [DecidablePred p] :
    |density S p - density T p| ≤
      ((∑ y ∈ B, ((S.filter fun X => y ∈ X).card : ℝ)) / S.card) +
      ((∑ y ∈ B, ((T.filter fun X => y ∈ X).card : ℝ)) / T.card) := by
  let U := S.filter fun X => Disjoint X B
  let V := T.filter fun X => Disjoint X B
  have hU : U = V := hCommon
  have h₁ := density_subset_error S U (filter_subset _ _) hne p
  have h₂ := density_subset_error T V (filter_subset _ _) (hU ▸ hne) p
  have hcard (P : Family n) :
      (P.card : ℝ) - (P.filter fun X => Disjoint X B).card ≤
        ∑ y ∈ B, ((P.filter fun X => y ∈ X).card : ℝ) := by
    have hsum := card_filter_add_card_filter_not
      (s := P) (p := fun X => Disjoint X B)
    have hr : (((P.filter fun X => Disjoint X B).card : ℕ) : ℝ) +
        ((P.filter fun X => ¬ Disjoint X B).card : ℝ) = P.card := by exact_mod_cast hsum
    have hb : ((P.filter fun X => ¬ Disjoint X B).card : ℝ) ≤
        ∑ y ∈ B, ((P.filter fun X => y ∈ X).card : ℝ) := by exact_mod_cast hits_card_le_sum P B
    linarith only [hr,hb]
  rw [← hU] at h₂
  have he : density S p - density T p = (density S p - density U p) -
      (density T p - density U p) := by ring
  calc
    _ ≤ |density S p - density U p| + |density T p - density U p| := by
      rw [he]
      exact abs_sub _ _
    _ ≤ _ := add_le_add (h₁.trans (div_le_div_of_nonneg_right (hcard S) (Nat.cast_nonneg _)))
      (h₂.trans (by rw [hU]; exact div_le_div_of_nonneg_right (hcard T) (Nat.cast_nonneg _)))

/-- Outside labels moved into the inside part do not change the rank of
any row that avoids the moved interval. -/
theorem ranks_agree_avoiding_moved {a : Parameters} (m K b : ℕ) (j : ℤ) :
    let B := initialSegment a.n (m + b) \ initialSegment a.n m
    ((⟨m,K⟩ : Split a).rank j).filter (fun X => Disjoint X B) =
      ((⟨m+b,K⟩ : Split a).rank j).filter (fun X => Disjoint X B) := by
  intro B
  ext X
  simp only [mem_filter]
  by_cases hX : Disjoint X B
  · have h : X ∩ initialSegment a.n (m+b) = X ∩ initialSegment a.n m := by
      ext x
      simp only [mem_inter, mem_initialSegment]
      refine and_congr_right fun hx => ⟨?_, fun h => h.trans_le (Nat.le_add_right _ _)⟩
      intro hy
      by_contra hn
      exact disjoint_left.mp hX hx (mem_sdiff.mpr ⟨mem_initialSegment.mpr hy,
        fun h => hn (mem_initialSegment.mp h)⟩)
    simp only [hX, and_true, Split.rank, mem_filter]
    change X ∈ slice a.n a.d ∧ ((X ∩ initialSegment a.n m).card : ℤ) - K = j ↔
      X ∈ slice a.n a.d ∧ ((X ∩ initialSegment a.n (m+b)).card : ℤ) - K = j
    rw [h]
  · simp [hX]

end WindowRanks
