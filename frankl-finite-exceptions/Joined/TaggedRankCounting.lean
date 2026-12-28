module

public import Joined.PartLinkAverages
public import Joined.RankLabelFractions

@[expose] public section

open Finset Window

namespace WindowRanks

/-- A separated event in a rank has exactly the product of the two
filtered slice counts. -/
theorem rank_count_separated {a : Parameters} (b : Split a) (k l : ℕ)
    (hkl : k+l = a.d) (P Q R : Row a.n → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R]
    (h : ∀ X ∈ (initialSegment a.n b.m).powersetCard k,
      ∀ Y ∈ (initialSegment a.n b.m)ᶜ.powersetCard l, R (X ∪ Y) ↔ P X ∧ Q Y) :
    ((b.rank ((k : ℤ)-b.K)).filter R).card =
      (((initialSegment a.n b.m).powersetCard k).filter P).card *
        (((initialSegment a.n b.m)ᶜ.powersetCard l).filter Q).card := by
  classical
  have H := sum_rank b k l hkl (fun X => if R X then (1 : ℝ) else 0)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_product] at H
  let I := initialSegment a.n b.m
  have hs (X : Row a.n) (hX : X ∈ I.powersetCard k) :
      (∑ Y ∈ Iᶜ.powersetCard l, if R (X ∪ Y) then (1 : ℝ) else 0) =
        if P X then (((Iᶜ.powersetCard l).filter Q).card : ℝ) else 0 := by
    by_cases hP : P X
    · have h' (Y : Row a.n) (hY : Y ∈ Iᶜ.powersetCard l) : R (X ∪ Y) ↔ Q Y := by
        simpa [hP] using h X hX Y hY
      rw [if_pos hP]
      rw [sum_congr rfl (fun Y hY => if_congr (h' Y hY) rfl rfl),
        ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    · rw [if_neg hP]
      apply sum_eq_zero
      intro Y hY
      exact if_neg (fun hr => hP ((h X hX Y hY).mp hr).1)
  change (((b.rank ((k : ℤ)-b.K)).filter R).card : ℝ) =
    ∑ X ∈ I.powersetCard k, ∑ Y ∈ Iᶜ.powersetCard l, if R (X ∪ Y) then (1 : ℝ) else 0 at H
  rw [sum_congr rfl hs,← sum_filter,sum_const,nsmul_eq_mul] at H
  exact_mod_cast H

/-- The exact tag count on a finite slice. -/
theorem slice_tagged_count {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (x : α) (hx : x ∈ U) :
    U.card * ((U.powersetCard k).filter (fun X => x ∈ X)).card =
      k * (U.powersetCard k).card := by
  cases k with
  | zero => simp
  | succ k =>
    have h := tagged_powersetCard_sum U k hx (fun _ => (1 : ℝ))
    have hc : ((U.powersetCard (k+1)).filter (fun X => x ∈ X)).card = (U.erase x).card.choose k := by
      simpa [sum_const,nsmul_eq_mul,card_powersetCard] using h
    rw [hc,card_powersetCard]
    have H := Nat.add_one_mul_choose_eq (U.erase x).card k
    rw [card_erase_add_one hx, Nat.mul_comm _ (k+1)] at H
    exact H

/-- Two distinct tags are counted by removing and reinserting one tag.
This identity does not assume that the rank is nonempty. -/
theorem slice_double_tagged_count {α : Type*} [DecidableEq α] (U : Finset α)
    (l : ℕ) (x y : α) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    (U.card-1)*((U.powersetCard (l+1)).filter (fun X => x ∈ X ∧ y ∈ X)).card =
      l*((U.powersetCard (l+1)).filter (fun X => x ∈ X)).card := by
  have h₁ := tagged_powersetCard_sum U l hx (fun X => if y ∈ X then (1 : ℝ) else 0)
  rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one] at h₁
  have h' : ∀ X : Finset α, y ∈ insert x X ↔ y ∈ X := by simp [hxy.symm]
  simp_rw [h',← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h₁
  have h₁' : ((U.powersetCard (l+1)).filter (fun X => x ∈ X ∧ y ∈ X)).card =
      (((U.erase x).powersetCard l).filter (fun X => y ∈ X)).card := by
    exact_mod_cast h₁
  have h₂ := tagged_powersetCard_sum U l hx (fun _ => (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₂
  have h₂' : ((U.powersetCard (l+1)).filter (fun X => x ∈ X)).card =
      ((U.erase x).powersetCard l).card := by exact_mod_cast h₂
  rw [h₁',h₂',← card_erase_of_mem hx]
  exact slice_tagged_count (U.erase x) l y (mem_erase.mpr ⟨hxy.symm,hy⟩)

end WindowRanks
