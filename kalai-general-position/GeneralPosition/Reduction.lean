module

public import GeneralPosition.Statements

@[expose] public section

open scoped ENNReal
open Set
namespace Cascade
variable {d r k : ℕ} {X Y : Finset (Point d)}

theorem T_mono (h : Y ⊆ X) : T Y r ⊆ T X r := by
  rintro x ⟨A, hA, hd, hx⟩
  exact ⟨A, fun i => (hA i).trans (Finset.coe_subset.mpr h), hd, hx⟩

theorem GeneralPosition.subset (h : GeneralPosition X) (hs : Y ⊆ X) :
    GeneralPosition Y := fun Z hz => h Z (hz.trans hs)

theorem GeneralPosition.one (hg : GeneralPosition X) (hn : k + 1 ≤ X.card) :
    (T X 1).Nonempty ∧ (↑(min k d) : ℝ≥0∞) ≤ dimH (T X 1) := by
  obtain ⟨Y, hY, hc⟩ := Finset.exists_subset_card_eq
    (show min k d + 1 ≤ X.card by omega)
  have hs : convexHull ℝ (Y : Set (Point d)) ⊆ T X 1 := by
    intro x hx
    exact ⟨fun _ => Y, fun _ => Finset.coe_subset.mpr hY,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => hx⟩
  have hy : (Y : Set (Point d)).Nonempty := Finset.coe_nonempty.mpr
    (Finset.card_pos.mp (by omega))
  have hne := hy.mono (subset_convexHull ℝ _)
  refine ⟨hne.mono hs, le_trans ?_ (dimH_mono hs)⟩
  have hd := (hg Y hY (by omega)).finrank_vectorSpan
    (show Fintype.card ↥Y = min k d + 1 by simpa using hc)
  have hr : Set.range (fun y : ↥Y => (y : Point d)) = ↑Y := by ext; simp
  rw [hr] at hd
  rw [Real.Convex.dimH_eq_finrank_vectorSpan (convex_convexHull ℝ _) hne,
    ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, hd]

theorem reay_of_exact (core : ∀ (Y : Finset (Point d)), GeneralPosition Y →
    ∀ r k : ℕ, 2 ≤ r → k ≤ d → Y.card = (r - 1) * (d + 1) + k + 1 →
      (T Y r).Nonempty ∧ (k : ℝ≥0∞) ≤ dimH (T Y r))
    (hg : GeneralPosition X) : ReayBound X := by
  intro r k hr hn
  by_cases hr1 : r = 1
  · subst r
    exact hg.one (by simpa using hn)
  obtain ⟨Y, hs, he⟩ := Finset.exists_subset_card_eq
    (show (r - 1) * (d + 1) + min k d + 1 ≤ X.card by omega)
  obtain ⟨hne, hd⟩ := core Y (hg.subset hs) r (min k d) (by omega) (min_le_right ..) he
  exact ⟨hne.mono (T_mono hs), hd.trans (dimH_mono (T_mono hs))⟩
end Cascade
