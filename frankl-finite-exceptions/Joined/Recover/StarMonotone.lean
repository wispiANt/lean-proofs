module

public import Mathlib.Tactic.Linarith
public import Joined.Window.Basic

@[expose] public section

open Finset

namespace Window.Recover

/-- LR 2.4 at the level of link counts. For a uniform family the two
normalizing slice counts are equal. -/
theorem shifted_link_card_mono {n : ℕ} (D : Family n) (hD : Shifted D)
    {x y : Fin n} (hxy : x < y) :
    (D.filter fun X => x ∈ X).card ≤ (D.filter fun X => y ∈ X).card := by
  let f (X : Row n) := if y ∈ X then X else rightShift X x y
  apply card_le_card_of_injOn f
  · intro X hX
    have ⟨hXD, hx⟩ := mem_filter.mp hX
    apply mem_filter.mpr
    by_cases hy : y ∈ X
    · simpa [f, hy] using And.intro hXD hy
    · exact ⟨by simpa [f, hy] using hD X x y hXD hx hy hxy,
        by simp [f, hy, rightShift]⟩
  · intro X hX Y hY he
    have hx := (mem_filter.mp hX).2
    have hx' := (mem_filter.mp hY).2
    have hshift (U : Row n) : x ∉ rightShift U x y := by
      simp [rightShift, hxy.ne]
    by_cases hy : y ∈ X <;> by_cases hy' : y ∈ Y
    · simpa [f, hy, hy'] using he
    · have he' : X = rightShift Y x y := by simpa [f, hy, hy'] using he
      exact ((hshift Y) (he' ▸ hx)).elim
    · have he' : rightShift X x y = Y := by simpa [f, hy, hy'] using he
      exact ((hshift X) (he'.symm ▸ hx')).elim
    · have he' : rightShift X x y = rightShift Y x y := by simpa [f, hy, hy'] using he
      have hErase (U : Row n) (hu : y ∉ U) : (rightShift U x y).erase y = U.erase x :=
        erase_insert (fun h => hu (mem_of_mem_erase h))
      have hSame := congrArg (fun U : Row n => U.erase y) he'
      rw [hErase X hy, hErase Y hy'] at hSame
      rw [← insert_erase hx, ← insert_erase hx', hSame]

/-- Removing outcomes can lower the passing fraction by at most the
removed fraction of the original space. -/
theorem density_after_deletion {α : Type*} [DecidableEq α]
    (S T : Finset α) (hTS : T ⊆ S) (hT : T.Nonempty)
    (P : α → Prop) [DecidablePred P] :
    density S P - ((S \ T).card : ℝ) / S.card ≤ density T P := by
  have hS : (0 : ℝ) < S.card := by
    exact_mod_cast card_pos.mpr (hT.mono hTS)
  have hT' : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
  have hs : S.filter P ⊆ T.filter P ∪ (S \ T) := by
    intro x hx
    obtain ⟨hxs, hxp⟩ := mem_filter.mp hx
    by_cases hxt : x ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨hxt, hxp⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hxs, hxt⟩)
  have hcount : ((S.filter P).card : ℝ) ≤ (T.filter P).card + (S \ T).card := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hcard : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hTS
  unfold density
  rw [← sub_div]
  calc
    _ ≤ ((T.filter P).card : ℝ) / S.card :=
      div_le_div_of_nonneg_right (by linarith) hS.le
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hT' hcard

/-- Normalize the two cardinality estimates to obtain (8.1). -/
theorem extra_density_lower {W total bRate missing beta cap : ℝ}
    (hW : 0 < W) (hstar : (1 + bRate) * W ≤ total)
    (hcount : total ≤ (1 - missing) * W + beta * Real.exp cap * W) :
    Real.exp (-cap) * (bRate + missing) ≤ beta := by
  have h : 1 + bRate ≤ 1 - missing + beta * Real.exp cap :=
    (mul_le_mul_iff_of_pos_right hW).mp (by
      rw [add_mul (1 - missing) (beta * Real.exp cap) W]
      exact hstar.trans hcount)
  have hm := mul_le_mul_of_nonneg_left
    (show bRate + missing ≤ beta * Real.exp cap by linarith)
    (Real.exp_pos (-cap)).le
  rw [show Real.exp (-cap) * (beta * Real.exp cap) = beta by
    rw [mul_comm beta, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]] at hm
  exact hm

/-- The second inequality in (8.2) follows when the contribution from
bad labels is at most half the lower bound from (8.1). -/
theorem star_threshold_link_lower {a bRate missing beta gamma : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ missing)
    (hb : a * (bRate + missing) ≤ beta)
    (hsplit : beta ≤ gamma + (a / 2) * bRate) :
    (a / 2) * (bRate + missing) ≤ gamma := by
  nlinarith [mul_nonneg ha hm]

end Window.Recover
