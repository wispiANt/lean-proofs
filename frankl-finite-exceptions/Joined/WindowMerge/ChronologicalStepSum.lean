module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowMerge

/-- Telescoping over the strict chronological prefix of a finite
set of marks. The observable may depend on all earlier marks. -/
theorem chronological_strict_step_sum_on {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup R] (marks : Finset ι) (time : ι → ℝ) (htime : Set.InjOn time (marks : Set ι))
    (F : Finset ι → R) (b x : ℝ) (hbx : b ≤ x) :
    F (marks.filter (fun i => time i < x)) =
      F (marks.filter (fun i => time i < b)) +
      ∑ i ∈ marks.filter (fun i => b ≤ time i ∧ time i < x),
        (F (insert i (marks.filter (fun j => time j < time i))) -
          F (marks.filter (fun j => time j < time i))) := by
  classical
  let P (s : ℝ) := marks.filter (fun i => time i < s)
  let J (i : ι) := F (insert i (P (time i))) - F (P (time i))
  have hp (T : Finset ι) (x : ℝ) (hb : b ≤ x) (hT : T = P x \ P b) :
      F (P x) = F (P b) + ∑ i ∈ T, J i := by
    revert x
    refine Finset.strongInductionOn T ?_
    intro T ih x hb hT
    by_cases he : T.Nonempty
    · obtain ⟨i,hi,hmax⟩ := T.exists_max_image time he
      have hmem (j : ι) : j ∈ T ↔ j ∈ marks ∧ b ≤ time j ∧ time j < x := by
        rw [hT]
        simp only [P,mem_sdiff,mem_filter,not_and,not_lt]
        exact ⟨fun h => ⟨h.1.1,h.2 h.1.1,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,fun _ => h.2.1⟩⟩
      have hi' := (hmem i).mp hi
      have hbefore : T.erase i = P (time i) \ P b := by
        ext j
        simp only [mem_erase,hmem,P,mem_sdiff,mem_filter,not_and,not_lt]
        constructor
        · rintro ⟨hne,hj,hbj,hjx⟩
          exact ⟨⟨hj,lt_of_le_of_ne (hmax j ((hmem j).2 ⟨hj,hbj,hjx⟩))
            (fun h => hne (htime hj hi'.1 h))⟩,fun _ => hbj⟩
        · rintro ⟨⟨hj,hji⟩,hbj⟩
          refine ⟨?_,hj,hbj hj,hji.trans hi'.2.2⟩
          intro h
          subst j
          exact lt_irrefl _ hji
      have hall : P x = insert i (P (time i)) := by
        ext j
        simp only [P,mem_insert,mem_filter]
        constructor
        · rintro ⟨hj,hjx⟩
          rcases lt_or_ge (time j) b with hjb | hjb
          · exact Or.inr ⟨hj,hjb.trans_le hi'.2.1⟩
          · have hb' := hmax j ((hmem j).2 ⟨hj,hjb,hjx⟩)
            rcases lt_or_eq_of_le hb' with h | h
            · exact Or.inr ⟨hj,h⟩
            · exact Or.inl (htime hj hi'.1 h)
        · rintro (rfl | ⟨hj,hjt⟩)
          · exact ⟨hi'.1,hi'.2.2⟩
          · exact ⟨hj,hjt.trans hi'.2.2⟩
      have hind := ih (T.erase i) (erase_ssubset hi) (time i) hi'.2.1 hbefore
      rw [hall,← sum_erase_add _ _ hi, ← add_assoc,← hind]
      simp [J]
    · have hz : T = ∅ := not_nonempty_iff_eq_empty.mp he
      have hsub : P b ⊆ P x := by
        intro j
        simp only [P,mem_filter]
        exact fun h => ⟨h.1,h.2.trans_le hb⟩
      have hs : P x ⊆ P b := by
        intro j hj
        by_contra h
        have hk : j ∈ T := hT.symm ▸ mem_sdiff.mpr ⟨hj,h⟩
        simp [hz] at hk
      rw [hz,sum_empty,add_zero,subset_antisymm hs hsub]
  have hEq : marks.filter (fun i => b ≤ time i ∧ time i < x) = P x \ P b := by
    ext j
    simp only [P,mem_filter,mem_sdiff,not_and,not_lt]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,fun _ => h.2.1⟩,fun h => ⟨h.1.1,h.2 h.1.1,h.1.2⟩⟩
  exact hp _ x hbx hEq

end WindowMerge
