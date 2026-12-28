module

public import Joined.ConditionalRegularity
public import Joined.PrescribedArrangement

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Select a realization of an arrangement by its expected loss and the
entropy of its union. Both complement tests may be imposed together. -/
theorem choose_regular_arrangement {Ω : Type*} [DecidableEq Ω] {m n k l b c d : ℕ}
    (S : Finset Ω) (w loss : Ω → ℝ) (U : Ω → RowPair m n)
    (hw : IsFiniteLaw S w) (hLoss : ∀ x ∈ S, 0 ≤ loss x)
    (hU : ∀ x ∈ S, U x ∈ productSlice m n k l)
    (hk : k+b ≤ m) (hc : l+c ≤ n) (hd : l+d ≤ n)
    (D₀ D₁ : Finset (RowPair m n)) (B δ₀ δ₁ R : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R)
    (hLossMean : ∑ x ∈ S, w x*loss x ≤ R/4)
    (hCost : cost (productSlice m n k l) (fun Y => ∑ x ∈ S.filter (fun x => U x = Y), w x) ≤ B)
    (h₀ : density (productSlice m n b c) (· ∉ D₀) +
      2*Real.sqrt (max ((b : ℝ)/(m-k : ℕ)) ((c : ℝ)/(n-l : ℕ))*
        ((B+1)/(1/4)-Real.log (1/4))) < δ₀)
    (h₁ : density (productSlice m n b d) (· ∉ D₁) +
      2*Real.sqrt (max ((b : ℝ)/(m-k : ℕ)) ((d : ℝ)/(n-l : ℕ))*
        ((B+1)/(1/4)-Real.log (1/4))) < δ₁) :
    ∃ x ∈ S, loss x ≤ R ∧
      density ((productSlice m n b c).filter (PartDisjoint (U x))) (· ∉ D₀) < δ₀ ∧
      density ((productSlice m n b d).filter (PartDisjoint (U x))) (· ∉ D₁) < δ₁ := by
  classical
  let P := productSlice m n k l
  let p (Y : RowPair m n) := ∑ x ∈ S.filter (fun x => U x = Y), w x
  have hp : IsFiniteLaw P p := by
    refine ⟨fun Y _ => sum_nonneg (fun x hx => hw.1 x (mem_filter.mp hx).1),?_⟩
    unfold p
    rw [sum_fiberwise_of_maps_to hU,hw.2]
  let Bad₀ (Y : RowPair m n) := δ₀ ≤ density ((productSlice m n b c).filter (PartDisjoint Y)) (· ∉ D₀)
  let Bad₁ (Y : RowPair m n) := δ₁ ≤ density ((productSlice m n b d).filter (PartDisjoint Y)) (· ∉ D₁)
  have hb₀ : (∑ Y ∈ P.filter Bad₀, p Y) < 1/4 :=
    complement_bad_mass_lt hk hc p hp D₀ B (1/4) δ₀ hB hCost (by norm_num) h₀
  have hb₁ : (∑ Y ∈ P.filter Bad₁, p Y) < 1/4 :=
    complement_bad_mass_lt hk hd p hp D₁ B (1/4) δ₁ hB hCost (by norm_num) h₁
  have hMass (R : RowPair m n → Prop) [DecidablePred R] :
      (∑ Y ∈ P.filter R, p Y) = ∑ x ∈ S.filter (fun x => R (U x)), w x := by
    unfold p
    have hmaps (x : Ω) (hx : x ∈ S.filter (fun x => R (U x))) : U x ∈ P.filter R :=
      mem_filter.mpr ⟨hU x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl
    intro Y hY
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx,rfl⟩
      exact ⟨⟨hx,(mem_filter.mp hY).2⟩,rfl⟩
    · rintro ⟨⟨hx,_⟩,he⟩
      exact ⟨hx,he⟩
  rw [hMass] at hb₀ hb₁
  have hBadLoss : (∑ x ∈ S.filter (fun x => R < loss x), w x) ≤ 1/4 := by
    have H : ∑ x ∈ S.filter (fun x => R < loss x), R*w x ≤ ∑ x ∈ S, w x*loss x := by
      calc
        _ ≤ ∑ x ∈ S.filter (fun x => R < loss x), w x*loss x := by
          refine sum_le_sum (fun x hx => ?_)
          rw [mul_comm R]
          exact mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le (hw.1 x (mem_filter.mp hx).1)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun x hx _ => mul_nonneg (hw.1 x hx) (hLoss x hx))
    rw [← mul_sum] at H
    exact le_of_mul_le_mul_left (H.trans (hLossMean.trans_eq (by ring))) hR
  by_contra! H
  have hsum : (∑ x ∈ S, w x) ≤
      (∑ x ∈ S.filter (fun x => R < loss x), w x) +
      (∑ x ∈ S.filter (fun x => Bad₀ (U x)), w x) +
      (∑ x ∈ S.filter (fun x => Bad₁ (U x)), w x) := by
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have hh := H x hx
    have hw₀ := hw.1 x hx
    by_cases hl : R < loss x
    · simp only [hl,ite_true]; split_ifs <;> linarith only [hw₀]
    · have ht := hh (le_of_not_gt hl)
      by_cases he : Bad₀ (U x)
      · simp only [hl,he,ite_false,ite_true,zero_add]
        split_ifs <;> linarith only [hw₀]
      · have hh₁ : Bad₁ (U x) := ht (lt_of_not_ge he)
        simp [hl,he,hh₁]
  linarith only [hsum,hw.2,hBadLoss,hb₀,hb₁]

end WindowRanks
