module

public import Joined.Last.LevelsD
public import Joined.TrialSubslice

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

/-- A uniform row and a uniform mark within it can be sampled by
drawing the row with the mark erased, then drawing the mark outside it. -/
theorem trial_inside_mark_law {α : Type*} [DecidableEq α]
    (M : Finset α) (a : ℕ) (f : Finset α → α → ℝ) :
    (𝔼 X ∈ powersetCard (a + 1) M, 𝔼 x ∈ X, f (X.erase x) x) =
      𝔼 R ∈ powersetCard a M, 𝔼 x ∈ M \ R, f R x := by
  have hX (X : Finset α) (hx : X ∈ powersetCard (a + 1) M) : X.card = a + 1 :=
    (mem_powersetCard.mp hx).2
  have hR (R : Finset α) (hr : R ∈ powersetCard a M) : (M \ R).card = M.card - a := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hr
    rw [card_sdiff_of_subset hsub, hcard]
  rw [Last.Lev.expect_sigma_const _ _ hX (fun w => f (w.1.erase w.2) w.2),
    Last.Lev.expect_sigma_const _ _ hR (fun w => f w.1 w.2)]
  refine expect_bij' (fun w _ => ⟨w.1.erase w.2, w.2⟩)
    (fun w _ => ⟨insert w.2 w.1, w.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,x⟩ h
    obtain ⟨hX, hx⟩ := mem_sigma.mp h
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hX
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans hsub, by rw [card_erase_of_mem hx, hcard]; omega⟩,
      mem_sdiff.mpr ⟨hsub hx, notMem_erase _ _⟩⟩
  · rintro ⟨R,x⟩ h
    obtain ⟨hR, hx⟩ := mem_sigma.mp h
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hR
    obtain ⟨hxM, hxR⟩ := mem_sdiff.mp hx
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hxM hsub, by rw [card_insert_of_notMem hxR, hcard]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨X,x⟩ h
    rw [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨R,x⟩ h
    rw [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · intro _ _
    rfl

private theorem erase_complement {α : Type*} [DecidableEq α]
    (M R : Finset α) (x : α) : (M \ R).erase x = M \ insert x R := by
  ext y
  simp only [mem_erase, mem_sdiff, mem_insert, not_or]
  tauto

/-- Shared-label replacement with a marked inside point of the first
row. Its second row is either the marked point and a uniform disjoint
remainder, or a uniform row entirely disjoint from the first. -/
theorem trial_shared_inside_weighted {α : Type*} [DecidableEq α]
    (M : Finset α) (a k : ℕ) (hk : 0 < k) (hroom : a + 2 * k ≤ M.card)
    (f : Finset α → α → ℝ) (g : Finset α → ℝ) (R E : ℝ)
    (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hf : smean M (a+1) (fun X => 𝔼 x ∈ X, f X x ^ 2) ≤ R ^ 2)
    (hg : smean M k (fun Y => g Y ^ 2) ≤ E ^ 2) :
    |smean M (a+1) (fun X => 𝔼 x ∈ X, f X x *
      (smean (M \ X) (k - 1) (fun Y => g (insert x Y)) -
        smean (M \ X) k g))| ≤ R * (2 * E / Real.sqrt k) := by
  have hmark (test : Finset α → α → ℝ) :
      smean M (a+1) (fun X => 𝔼 x ∈ X, test X x) =
        smean M a (fun A => 𝔼 x ∈ M \ A, test (insert x A) x) := by
    have h := trial_inside_mark_law M a (fun A x => test (insert x A) x)
    refine (expect_congr rfl fun X _ => expect_congr rfl fun x hx => ?_).trans h
    rw [insert_erase hx]
  rw [hmark] at hf ⊢
  simpa only [erase_complement] using
    trial_mark_link_weighted_error M a k hk hroom (fun A x => f (insert x A) x) g R E hR hE hf hg

end Window.Pairs
