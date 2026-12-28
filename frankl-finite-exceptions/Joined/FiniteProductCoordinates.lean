module

public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.Pi
public import Joined.Last.LevelsD

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

private theorem product_coordinate_fiber {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Ω] (S : ι → Finset Ω) (i : ι) (x : Ω) (hx : x ∈ S i) :
    (Fintype.piFinset S).filter (fun f => f i = x) =
    Fintype.piFinset (fun j => if j = i then {x} else S j) := by
  ext f
  simp only [mem_filter,Fintype.mem_piFinset]
  constructor
  · rintro ⟨h,hx'⟩ j
    by_cases hj : j = i
    · subst j; simp [hx']
    · simpa only [if_neg hj] using h j
  · intro h
    have hi : f i = x := by simpa using h i
    refine ⟨fun j => ?_,hi⟩
    by_cases hj : j = i
    · subst j; simpa only [hi] using hx
    · simpa only [if_neg hj] using h j

/-- Each coordinate of an independent product of uniform finite
choices has the original uniform marginal. -/
theorem finite_product_expect_coordinate {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Ω] (S : ι → Finset Ω) (hS : ∀ i, (S i).Nonempty) (i : ι) (F : Ω → ℝ) :
    (𝔼 f ∈ Fintype.piFinset S, F (f i)) = 𝔼 x ∈ S i, F x := by
  let q := ∏ j : ι, if j = i then 1 else (S j).card
  have hq : 0 < q := prod_pos fun j _ => by
    split_ifs
    · exact Nat.zero_lt_one
    · exact card_pos.mpr (hS j)
  refine Last.Lev.expect_fiber (U := Fintype.piFinset S) (V := S i)
    (fun f : ι → Ω => f i) (fun f hf => Fintype.mem_piFinset.mp hf i) hq ?_ F
  intro x hx
  rw [product_coordinate_fiber S i x hx,Fintype.card_piFinset]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp_all

/-- Two distinct coordinates of a finite product have their product
law, including when the two choice sets differ. -/
theorem finite_product_expect_two_coordinates {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Ω] (S : ι → Finset Ω) (hS : ∀ i, (S i).Nonempty) (i j : ι)
    (hij : i ≠ j) (F : Ω → Ω → ℝ) :
    (𝔼 f ∈ Fintype.piFinset S, F (f i) (f j)) =
      𝔼 x ∈ S i, 𝔼 y ∈ S j, F x y := by
  let q := ∏ s : ι, if s = i ∨ s = j then 1 else (S s).card
  have hq : 0 < q := prod_pos fun s _ => by
    split_ifs
    · exact Nat.zero_lt_one
    · exact card_pos.mpr (hS s)
  have hMaps (f : ι → Ω) (hf : f ∈ Fintype.piFinset S) : (f i,f j) ∈ S i ×ˢ S j :=
    mem_product.mpr ⟨Fintype.mem_piFinset.mp hf i,Fintype.mem_piFinset.mp hf j⟩
  have hCard (p : Ω × Ω) (hp : p ∈ S i ×ˢ S j) :
      ((Fintype.piFinset S).filter (fun f => (f i,f j) = p)).card = q := by
    rcases p with ⟨x,y⟩
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have he : (Fintype.piFinset S).filter (fun f => (f i,f j) = (x,y)) =
        ((Fintype.piFinset S).filter (fun f => f i = x)).filter (fun f => f j = y) := by
      ext f
      simp only [mem_filter,Prod.mk.injEq,and_assoc]
    have hY : y ∈ (if j = i then {x} else S j) := by simp [Ne.symm hij,hy]
    rw [he,product_coordinate_fiber S i x hx,
      product_coordinate_fiber (fun s => if s = i then {x} else S s) j y hY,
      Fintype.card_piFinset]
    exact prod_congr rfl fun s _ => by
      by_cases hi : s = i <;> by_cases hj : s = j <;> simp [hi,hj,hij]
  have H := Last.Lev.expect_fiber (fun f : ι → Ω => (f i,f j)) hMaps hq hCard (fun p => F p.1 p.2)
  rw [expect_product] at H
  exact H

end WindowRanks
