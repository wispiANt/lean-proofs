module

public import Joined.Location.RightGain
public import Joined.Location.RightLikelihoodLaw
public import Joined.Location.ShiftedRankMeans

@[expose] public section

namespace Window.Location

open Finset

private theorem natural_weight_times_mean {L d b j : ℕ} (f : Test L) :
    naturalRankWeight L d b j * expectation (naturalRank L d b j) f =
      (∑ X ∈ naturalRank L d b j, f X)/(L.choose d:ℝ) := by
  by_cases h : (naturalRank L d b j).card = 0
  · simp [naturalRankWeight,expectation,card_eq_zero.mp h]
  · have hC : ((naturalRank L d b j).card:ℝ) ≠ 0 := by exact_mod_cast h
    unfold naturalRankWeight expectation
    field_simp

private theorem prefix_rank_bounds_of_mem {L d b j : ℕ} (hb : b ≤ L) (X : Row L)
    (hX : X ∈ naturalRank L d b j) : j ≤ b ∧ d-j ≤ L-b := by
  obtain ⟨hD,hJ⟩ := mem_filter.mp hX
  have hXd := mem_slice.mp hD
  have hXj : (X ∩ initialSegment L b).card = j := hJ
  have h₁ := card_le_card (inter_subset_right (s₁ := X) (s₂ := initialSegment L b))
  rw [hXj,card_initialSegment hb] at h₁
  have h₂ := card_sdiff_add_card_inter X (initialSegment L b)
  rw [hXj,hXd] at h₂
  have hSub : X \ initialSegment L b ⊆ (initialSegment L b)ᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have h₃ := card_le_card hSub
  rw [card_compl,Fintype.card_fin,card_initialSegment hb] at h₃
  exact ⟨h₁,by omega⟩

/-- Convert the feasible-rank comparison and the surplus-rank
comparison into a finite covariance gain for an expansion. -/
theorem right_covariance_of_rank_comparisons {L d i b : ℕ} (hd : d ≤ L) (hb : b ≤ L)
    (f : Test L) (hf : ShiftedTest (d := d) f) (g : Test (L+i))
    (hFeasible : ∀ j, j ≤ d → d-j ≤ L-b →
      _root_.Location.rightEndLikelihood L (L-b) d i (d-j)*
        (∑ X ∈ naturalRank L d b j, f X)/(L.choose d:ℝ) ≤
      (∑ Y ∈ naturalRank (L+i) d b j, g Y)/((L+i).choose d:ℝ))
    (hSurplusRank : ∀ j, j ≤ d → d-j ≤ L+i-b → L-b < d-j →
      expectation (naturalRank L d b (d-(L-b))) f ≤
        expectation (naturalRank (L+i) d b j) g) :
    let S := range (d+1)
    let p := naturalRankWeight L d b
    let W (a : ℕ) := expectation (naturalRank L d b a) f
    let R (a : ℕ) := _root_.Location.rightEndLikelihood L (L-b) d i (d-a)
    (∑ j ∈ S, p j*(W j*R j))-(∑ j ∈ S, p j*W j)*(∑ j ∈ S, p j*R j) ≤
      expectation (slice (L+i) d) g-expectation (slice L d) f := by
  intro S p W R
  let p' := naturalRankWeight (L+i) d b
  let W' (a : ℕ) := expectation (naturalRank (L+i) d b a) g
  let b₀ := d-(L-b)
  let T := S.filter fun j => d-j ≤ L-b
  let F (j : ℕ) := p j*(W j*R j)
  have hsub : T ⊆ S := filter_subset _ _
  have hP (j : ℕ) : 0 ≤ p j := by unfold p naturalRankWeight; positivity
  have hP' (j : ℕ) : 0 ≤ p' j := by unfold p' naturalRankWeight; positivity
  have hW₀ (j : ℕ) : 0 ≤ W j := by
    unfold W expectation
    exact div_nonneg (sum_nonneg fun X hX => (hf.1 X (mem_filter.mp hX).1).1) (by positivity)
  have hWmax (j : ℕ) (hj : j ∈ S) : W j ≤ W b₀ := by
    by_cases hR : (naturalRank L d b j).Nonempty
    · obtain ⟨X,hX⟩ := hR
      obtain ⟨hjb,hjN⟩ := prefix_rank_bounds_of_mem hb X hX
      have hjd := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hh := shifted_rank_mean_antitone (m := b) (N := L-b) (d := d)
      generalize hN : L-b = N at *
      have he : L = b+N := by omega
      subst L
      have hb₀ : b₀ = d-N := by dsimp [b₀]; rw [hN]
      exact hh f hf b₀ j (by omega) hjd hjb (by omega)
    · have hz := not_nonempty_iff_eq_empty.mp hR
      have hZ : W j = 0 := by simp [W,expectation,hz]
      rw [hZ]
      exact hW₀ b₀
  have hfeasible (j : ℕ) (hj : j ∈ T) : F j ≤ p' j*W' j := by
    obtain ⟨hj',hjT⟩ := mem_filter.mp hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj')
    have hh := hFeasible j hjd hjT
    unfold F W W'
    rw [← mul_assoc, natural_weight_times_mean, natural_weight_times_mean]
    convert hh using 1
    ring
  have hw_eq (j : ℕ) (hj : j ∈ T) : p j*R j = p' j := by
    rw [mul_comm]
    exact right_end_feasible_mass hd hb (mem_filter.mp hj).2
  have hsurplus (j : ℕ) (hj : j ∈ S \ T) : p' j*W b₀ ≤ p' j*W' j := by
    by_cases hR : (naturalRank (L+i) d b j).Nonempty
    · obtain ⟨Y,hY⟩ := hR
      have hJ := prefix_rank_bounds_of_mem (hb.trans (Nat.le_add_right _ _)) Y hY
      have hj' := (mem_sdiff.mp hj).1
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj')
      have hsup : L-b < d-j := lt_of_not_ge (fun hh => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hj',hh⟩))
      exact mul_le_mul_of_nonneg_left (hSurplusRank j hjd hJ.2 hsup) (hP' j)
    · have hz := not_nonempty_iff_eq_empty.mp hR
      simp [p',naturalRankWeight,hz]
  have hZero (j : ℕ) (hj : j ∈ S \ T) : p j = 0 := by
    have hh : L-b < d-j := lt_of_not_ge (fun hh => (mem_sdiff.mp hj).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hh⟩))
    simp [p,naturalRankWeight,natural_rank_impossible hb hh]
  have hZ₁ : ∑ j ∈ S \ T, p j*R j = 0 := sum_eq_zero fun j hj => by rw [hZero j hj,zero_mul]
  have hZ₂ : ∑ j ∈ S \ T, F j = 0 := sum_eq_zero fun j hj => by simp [F,hZero j hj]
  have hE : ∑ j ∈ S, p j*R j = ∑ j ∈ T, p' j := by
    rw [← sum_sdiff hsub,hZ₁,zero_add]
    exact sum_congr rfl hw_eq
  have hPsum : ∑ j ∈ S, p' j = 1 := natural_rank_weight_one (hd.trans (Nat.le_add_right _ _))
  have hSurplus : 1-(∑ j ∈ S,p j*R j) = ∑ j ∈ S \ T,p' j := by
    have hh := sum_sdiff hsub (f := p')
    rw [hPsum,← hE] at hh
    linarith
  have hG : (∑ j ∈ S, F j)+(1-∑ j ∈ S, p j*R j)*W b₀ ≤ expectation (slice (L+i) d) g := by
    rw [← natural_rank_uniform_mean (L := L+i) (b := b) g]
    change _ ≤ ∑ j ∈ S, p' j*W' j
    rw [hSurplus,← sum_sdiff hsub (f := F),hZ₂,zero_add,sum_mul,
      ← sum_sdiff hsub (f := fun j => p' j*W' j)]
    exact (add_le_add (sum_le_sum hfeasible) (sum_le_sum hsurplus)).trans_eq (add_comm _ _)
  rw [← natural_rank_uniform_mean (L := L) (b := b) f]
  exact _root_.Location.right_end_covariance_of_surplus S p W R _ b₀
    (fun j _ => hP j) (natural_rank_weight_one hd) hWmax
    (by rw [hSurplus]; exact sum_nonneg fun j _ => hP' j) hG

/-- The full finite right-end covariance is paid by uniform expansion
followed by last-zero deletion. The comparison includes the surplus
ranks and does not divide by a vanishing feasible atom. -/
theorem actual_right_end_covariance_gain {L d i b h : ℕ} (hd : d ≤ L) (hb : b ≤ L)
    (hi : i ≤ h) (f : Test L) (hf : ShiftedTest (d := d) f) :
    let S := range (d+1)
    let p := naturalRankWeight L d b
    let W (a : ℕ) := expectation (naturalRank L d b a) f
    let R (a : ℕ) := _root_.Location.rightEndLikelihood L (L-b) d i (d-a)
    (∑ j ∈ S, p j*(W j*R j))-(∑ j ∈ S, p j*W j)*(∑ j ∈ S, p j*R j) ≤
      expectation (slice L d) (fun X => if hX : X.card = d then
        f (cappedPlacementRow hd h X hX) else 0)-expectation (slice L d) f := by
  intro S p W R
  let g := rightmostDeletion hd (Nat.le_add_right L i) f
  have hGain := right_covariance_of_rank_comparisons hd hb f hf g
    (fun j hj hj' => right_end_feasible_contribution (i := i) hd hb hj hj' f hf)
    (fun j hj hj' hj'' => right_surplus_rank_actual hd hb hj hj' hj'' f hf)
  have hDom : expectation (slice (L+i) d) g ≤
      expectation (slice L d) (fun X => if hX : X.card = d
        then f (cappedPlacementRow hd h X hX) else 0) := by
    rw [← right_end_test_mean hd f]
    unfold expectation
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro X hX
    rw [dite_eq_left (mem_slice.mp hX)]
    exact right_end_test_dominated hd hi X (mem_slice.mp hX) f hf
  exact hGain.trans (sub_le_sub_right hDom _)

end Window.Location
