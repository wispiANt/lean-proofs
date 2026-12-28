module

public import Mathlib.Tactic
public import Joined.LastTools.Slice
public import Joined.Tree.FinsetRelabel

@[expose] public section

open Finset LastTools

namespace WindowTree

variable {α : Type*} [LinearOrder α]

private theorem swap_map_swap (X : Finset α) (x y : α) :
    (X.map (Equiv.swap x y).toEmbedding).map (Equiv.swap x y).toEmbedding = X := by
  rw [map_map]
  have he : (Equiv.swap x y).toEmbedding.trans (Equiv.swap x y).toEmbedding =
      Function.Embedding.refl α := by
    ext a
    exact Equiv.swap_apply_self _ _ _
  rw [he, map_refl]

/-- The exact straddling-pair influence identity used in §26.3(ii).
For an indicator test, the left side is the probability of a change. -/
theorem shifted_swap_change (A : Finset α) (k : ℕ) (f : Finset α → ℝ)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y)
    (hs : ∀ X ∈ A.powersetCard k, x ∈ X → y ∉ X → f X ≤ f (insert y (X.erase x))) :
    smean A k (fun X => |f X - f (X.map (Equiv.swap x y).toEmbedding)|) =
      2 * smean A k (fun X => f X * ((if y ∈ X then 1 else 0) - (if x ∈ X then 1 else 0))) := by
  let π := (Equiv.swap x y).toEmbedding
  let e (X : Finset α) : ℝ := (if y ∈ X then 1 else 0) - (if x ∈ X then 1 else 0)
  have hA : A.map π = A := swapFinset_fixed (iff_of_true hx hy)
  have hcomp (X : Finset α) : (X.map π).map π = X := swap_map_swap X x y
  have hX' (X : Finset α) (hX : X ∈ A.powersetCard k) :
      X.map π ∈ A.powersetCard k := by
    have h := mem_powersetCard.mp hX
    rw [mem_powersetCard, card_map, ← hA]
    exact ⟨map_subset_map.mpr h.1, h.2⟩
  have hflip (X : Finset α) : e (X.map π) = -e X := by
    have hx' : x ∈ X.map π ↔ y ∈ X := by
      change x ∈ X.map (Equiv.swap x y).toEmbedding ↔ _
      rw [mem_map_equiv]
      simp
    have hy' : y ∈ X.map π ↔ x ∈ X := by
      change y ∈ X.map (Equiv.swap x y).toEmbedding ↔ _
      rw [mem_map_equiv]
      simp
    simp [e, hx', hy']
  have hinv (g : Finset α → ℝ) :
      smean A k (fun X => g (X.map π)) = smean A k g := by
    rw [smean, smean]
    exact expect_bij' (fun X _ => X.map π) (fun X _ => X.map π) hX' hX'
      (fun X _ => hcomp X) (fun X _ => hcomp X) (fun _ _ => rfl)
  have hpoint (X : Finset α) (hX : X ∈ A.powersetCard k) :
      |f X - f (X.map π)| = f X * e X - f (X.map π) * e X := by
    by_cases hxX : x ∈ X
    · by_cases hyX : y ∈ X
      · rw [show X.map π = X from swapFinset_fixed (iff_of_true hxX hyX)]
        simp [e, hxX, hyX]
      · have hle : f X ≤ f (X.map π) := by
          rw [show X.map π = insert y (X.erase x) from swapFinset_straddle hxX hyX]
          exact hs X hX hxX hyX
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        simp [e,hxX,hyX]
        ring
    · by_cases hyX : y ∈ X
      · have heq : X.map π = insert x (X.erase y) := by
          change X.map (Equiv.swap x y).toEmbedding = _
          rw [Equiv.swap_comm x y]
          exact swapFinset_straddle hyX hxX
        have hle : f (X.map π) ≤ f X := by
          have hx' : x ∈ X.map π := by rw [heq]; exact mem_insert_self _ _
          have hy' : y ∉ X.map π := by rw [heq]; simp [ne_of_gt hxy]
          have hh := hs (X.map π) (hX' X hX) hx' hy'
          rw [← swapFinset_straddle hx' hy', hcomp X] at hh
          exact hh
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        simp [e,hxX,hyX]
      · rw [show X.map π = X from swapFinset_fixed (iff_of_false hxX hyX)]
        simp [e,hxX,hyX]
  have h₂ : smean A k (fun X => f (X.map π) * e X) =
      -smean A k (fun X => f X * e X) := by
    have h := hinv (fun X => f X * e X)
    simp only [hflip, mul_neg] at h
    have hn := smean_mul_left (M := A) k (-1) (fun X => f (X.map π) * e X)
    simp only [neg_one_mul] at hn
    rw [hn] at h
    exact neg_eq_iff_eq_neg.mp h
  change smean A k (fun X => |f X - f (X.map π)|) =
    2 * smean A k (fun X => f X * e X)
  rw [smean_congr (fun X hX hk => hpoint X (mem_powersetCard.mpr ⟨hX,hk⟩)), smean_sub, h₂]
  ring

end WindowTree
