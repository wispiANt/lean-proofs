module

public import FranklWangUniform.SmallRanks
public import FranklWangUniform.Shifts
public import FranklWangUniform.Summation

@[expose] public section

namespace FranklWangUniform

open Finset
open scoped FinsetFamily

/-- The numerical step, proved in `rangeToEndpoint`. Select the largest dimension
at fixed complementary rank, with comparison sign and tie information. -/
def RangeToEndpoint : Prop :=
  ∀ {n k : ℕ}, InRange n k → 4 ≤ k →
    ∃ p : EndpointParameters, p.d = n - k ∧ n ≤ p.n ∧
      (n = p.n → (p.P = 0 ↔ fourOfFiveSize n k = starSize n k))

/-- The one-step shift reversal statement at the endpoint, for both models. -/
def EndpointShiftReversal : Prop :=
  ∀ (p : EndpointParameters) (H : Family p.n) (x y : Fin p.n), x < y →
    Uniform p.d H → ThreeUnion H → ∀ i ≤ 1,
      ComplementModel p.d (Shifts.compress x y H) i → ComplementModel p.d H i

theorem endpoint_bound (budget : SectionBudget) (count : MissingSetCount)
    (surplus : SummedSurplus) (p : EndpointParameters) {H : Family p.n}
    (hU : Uniform p.d H) (hI : ThreeUnion H) : H.card ≤ (p.n - 2).choose p.d :=
  Shifts.bound_of_shifted
    (fun F hu hi hs => shifted_endpoint_bound (⟨F, hu, hi, hs⟩ : TailData p) budget count surplus)
    hU hI

theorem endpoint_classify (classify : ShiftedEndpointEquality) (reverse : EndpointShiftReversal)
    (p : EndpointParameters) {H : Family p.n} (hU : Uniform p.d H) (hI : ThreeUnion H)
    (hc : H.card = (p.n - 2).choose p.d) :
    ComplementModel p.d H 0 ∨ (p.P = 0 ∧ ComplementModel p.d H 1) := by
  revert hc
  apply Shifts.shift_induction _ ?_ ?_ hU hI
  · intro G hu hi hs hc
    exact classify (⟨G, hu, hi, hs⟩ : TailData p) hc
  · intro G x y hxy hu hi h hc
    rcases h (by simpa using hc) with hstar | ⟨htie, hmodel⟩
    · exact Or.inl (reverse p G x y hxy hu hi 0 (by decide) hstar)
    · exact Or.inr ⟨htie, reverse p G x y hxy hu hi 1 (by decide) hmodel⟩

private theorem card_compl_inter_add (A W : Finset (Fin n)) :
    (Aᶜ ∩ W).card + (A ∩ W).card = W.card := by
  have he : Aᶜ ∩ W = W \ A := by
    ext x
    simp [and_comm]
  rw [he, inter_comm A W, ← sdiff_inter_self_left W A]
  exact card_sdiff_add_card_eq_card inter_subset_left

theorem eq_star_of_compl_zero {n k : ℕ} (hkn : k ≤ n) {F : Family n}
    (h : ComplementModel (n - k) Fᶜˢ 0) :
    ∃ W : Finset (Fin n), W.card = 2 ∧ F = star k W := by
  obtain ⟨W, hW, hw⟩ := h
  refine ⟨W, hW, ?_⟩
  ext A
  have hmem : A ∈ F ↔ Aᶜ ∈ Fᶜˢ := by simp
  rw [hmem, hw, star, mem_filter, mem_filter, mem_layer, mem_layer, card_compl, Fintype.card_fin]
  have hc := card_le_univ A
  simp only [Fintype.card_fin] at hc
  have hcard := card_compl_inter_add A W
  rw [Nat.le_zero, card_eq_zero, disjoint_iff_inter_eq_empty.symm, disjoint_compl_left_iff]
  exact and_congr_left' (by omega)

private theorem eq_four_of_compl_one {n k : ℕ} (hkn : k ≤ n) {F : Family n}
    (h : ComplementModel (n - k) Fᶜˢ 1) :
    ∃ W : Finset (Fin n), W.card = 5 ∧ F = fourOfFive k W := by
  obtain ⟨W, hW, hw⟩ := h
  refine ⟨W, hW, ?_⟩
  ext A
  have hmem : A ∈ F ↔ Aᶜ ∈ Fᶜˢ := by simp
  rw [hmem, hw, fourOfFive, mem_filter, mem_filter, mem_layer, mem_layer, card_compl, Fintype.card_fin]
  have hc := card_le_univ A
  simp only [Fintype.card_fin] at hc
  have hcard := card_compl_inter_add A W
  exact and_congr (by omega) (by omega)

theorem fullLayer_complModel {n d : ℕ} (hn : 2 ≤ n) {H : Family n}
    (h : ∃ D : Finset (Fin n), D.card = n - 2 ∧ H = D.powersetCard d) :
    ComplementModel d H 0 := by
  obtain ⟨D, hD, rfl⟩ := h
  refine ⟨Dᶜ, ?_, ?_⟩
  · rw [card_compl, Fintype.card_fin, hD]
    omega
  · ext A
    simp [mem_powersetCard, disjoint_iff_inter_eq_empty.symm, disjoint_compl_right_iff,
      and_comm]

private theorem choose_compl_eq_star {n k : ℕ} (hr : InRange n k) :
    (n - 2).choose (n - k) = starSize n k := by
  have hk : k - 2 ≤ n - 2 := by have := hr.2.1; omega
  have he : n - 2 - (k - 2) = n - k := by have := hr.1; omega
  simpa only [starSize, he] using Nat.choose_symm hk

/-- The bound is independent of all three global equality arguments. -/
theorem bound_of_endpoint_steps (range : RangeToEndpoint) (budget : SectionBudget)
    (count : MissingSetCount) (surplus : SummedSurplus) : MainBound := by
  intro n k hr F hu hi
  by_cases hk : 4 ≤ k
  · obtain ⟨p, hd, hn, _⟩ := range hr hk
    have hU := compl_uniform hu
    have h2 := hr.1.trans hr.2.1
    have hkn := hr.2.1
    have hI := (compl_threeUnion_iff h2).mpr hi
    have hb := bound_of_larger_dimension h2 (by have := p.two_le_d; omega : 1 ≤ n - k)
      (by omega : n - k ≤ n - 2) hn (by simpa only [hd] using @endpoint_bound budget count surplus p)
      hU hI
    simpa only [card_compls, choose_compl_eq_star hr] using hb
  · exact smallRanks_bound hr (by omega) hu hi

/-- The large-rank dependencies assemble `MainBound` and `MainEquality`. -/
theorem main_of_endpoint_steps
    (range : RangeToEndpoint) (budget : SectionBudget) (count : MissingSetCount)
    (surplus : SummedSurplus) (shadowEq : FullLayerShadowEquality)
    (classify : ShiftedEndpointEquality) (reverse : EndpointShiftReversal) :
    MainBound ∧ MainEquality := by
  apply main_of_large_ranks
  · exact fun hr _ hu hi => bound_of_endpoint_steps range budget count surplus hr hu hi
  · intro n k F hr hk hu hi hc
    obtain ⟨p, hd, hn, htie⟩ := range hr hk
    have h2 := hr.1.trans hr.2.1
    have hkn := hr.2.1
    have hU := compl_uniform hu
    have hI := (compl_threeUnion_iff h2).mpr hi
    have hcomp : (Fᶜˢ).card = (n - 2).choose (n - k) := by
      simpa only [card_compls, choose_compl_eq_star hr] using hc
    have hmodel : ComplementModel (n - k) Fᶜˢ 0 ∨
        (fourOfFiveSize n k = starSize n k ∧ ComplementModel (n - k) Fᶜˢ 1) := by
      by_cases he : n = p.n
      · have hP := (htie he)
        subst n
        rw [← hd] at hU hcomp
        have hclass := endpoint_classify classify reverse p hU hI hcomp
        rcases hclass with h | ⟨hz, h⟩
        · exact Or.inl (by simpa only [← hd])
        · exact Or.inr ⟨hP.mp hz, by simpa only [← hd]⟩
      · left
        have hnext : n + 1 ≤ p.n := by omega
        have hdn : n - k ≤ n - 2 := by omega
        have hd2 : 2 ≤ n - k := hd ▸ p.two_le_d
        have hb := bound_of_larger_dimension (by omega : 2 ≤ n + 1) (by omega : 1 ≤ n - k)
          (by omega : n - k ≤ n + 1 - 2) hnext
          (by simpa only [hd] using @endpoint_bound budget count surplus p)
          (lift_uniform hU) (lift_threeUnion h2 hI)
        exact fullLayer_complModel h2 (fullLayer_of_first_lift shadowEq hd2 hdn h2 hU hcomp hb)
    rcases hmodel with h | ⟨ht, h⟩
    · exact Or.inl (eq_star_of_compl_zero hkn h)
    · exact Or.inr ⟨hk, ht, eq_four_of_compl_one hkn h⟩

end FranklWangUniform
