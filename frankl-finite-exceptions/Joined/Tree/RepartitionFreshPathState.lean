module

public import Joined.Tree.RepartitionPathAddress

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The actual positions used by a row lie in the union of its
initial ancestor blocks. -/
noncomputable def repartitionAncestorBlock {m d : ℕ} (A : (Fin d → Bool) → Row m)
    (t : ℕ) (x : Fin d → Bool) : Row m := by
  classical
  exact (univ.filter (repartitionAncestorAt t x)).biUnion A

set_option maxHeartbeats 620000 in
theorem binary_repartition_ancestor_blocks {m N k l d : ℕ}
    (A : BinaryRepartitionState m N k l d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (t : ℕ) (x : Fin d → Bool) :
    (binaryRepartitionRun A s t).inside x ⊆ repartitionAncestorBlock A.inside t x ∧
      (binaryRepartitionRun A s t).outside x ⊆ repartitionAncestorBlock A.outside t x := by
  classical
  have hself (t : ℕ) (x : Fin d → Bool) : repartitionAncestorAt t x x := fun _ _ => rfl
  have hsub {m : ℕ} (A : (Fin d → Bool) → Row m) (t : ℕ) (x y : Fin d → Bool) (ht : t < d)
      (h : y = x ∨ y = repartitionPartner ⟨t,ht⟩ x) :
      repartitionAncestorBlock A t y ⊆ repartitionAncestorBlock A (t+1) x := by
    intro z hz
    obtain ⟨w,hw,hzw⟩ := mem_biUnion.mp hz
    have hwa := (mem_filter.mp hw).2
    refine mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩,hzw⟩
    rcases h with he | he
    · exact (repartition_ancestor_at_parent t ht x w).1.mpr (Or.inl (he ▸ hwa))
    · exact (repartition_ancestor_at_parent t ht x w).1.mpr (Or.inr (he ▸ hwa))
  have hmono {m : ℕ} (A : (Fin d → Bool) → Row m) (t : ℕ) (x : Fin d → Bool) :
      repartitionAncestorBlock A t x ⊆ repartitionAncestorBlock A (t+1) x := by
    intro z hz
    obtain ⟨w,hw,hzw⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,fun i hi =>
      (mem_filter.mp hw).2 i (by omega)⟩,hzw⟩
  induction t generalizing x with
  | zero =>
    exact ⟨fun z hz => mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hself 0 x⟩,hz⟩,
      fun z hz => mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hself 0 x⟩,hz⟩⟩
  | succ t ih =>
    by_cases ht : t < d
    · let j : Fin d := ⟨t,ht⟩
      let y := repartitionPartner j x
      let B := binaryRepartitionRun A s t
      have hprev := ih x
      have hfresh := ih y
      have hu := binary_repartition_stage_preserves_union B j (s j) x
      dsimp only at hu
      have hI : (binaryRepartitionStep B j (s j)).inside x ⊆ B.inside x ∪ B.inside y :=
        subset_union_left.trans hu.1.le
      have hO : (binaryRepartitionStep B j (s j)).outside x ⊆ B.outside x ∪ B.outside y :=
        subset_union_left.trans hu.2.le
      rw [binary_repartition_run_step A s t ht]
      exact ⟨hI.trans (union_subset
        (hprev.1.trans (hsub A.inside t x x ht (Or.inl rfl)))
        (hfresh.1.trans (hsub A.inside t x y ht (Or.inr rfl)))),
        hO.trans (union_subset
        (hprev.2.trans (hsub A.outside t x x ht (Or.inl rfl)))
        (hfresh.2.trans (hsub A.outside t x y ht (Or.inr rfl))))⟩
    · rw [binary_repartition_run_done A s t ht]
      exact And.intro ((ih x).1.trans (hmono A.inside t x)) ((ih x).2.trans (hmono A.outside t x))

/-- A fresh row on a fixed descendant path is independent of
every seed used by that focal path. -/
theorem binary_repartition_fresh_state_freeze {m N k l d : ℕ}
    (A : BinaryRepartitionState m N k l d)
    (s s' : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (j : Fin d) (original final : Fin d → Bool)
    (h : ∀ t : Fin d, ∀ x, x ≠ repartitionPairAddress t (repartitionPathAddress t.val original final) →
      s t x = s' t x) :
    let y := repartitionPartner j (repartitionPathAddress j.val original final)
    (binaryRepartitionRun A s j.val).inside y = (binaryRepartitionRun A s' j.val).inside y ∧
      (binaryRepartitionRun A s j.val).outside y = (binaryRepartitionRun A s' j.val).outside y := by
  intro y
  apply binary_repartition_ancestor_seed_dependence
  intro t ht w hw
  exact h t w (fun he => repartition_path_old_pair_not_fresh t j ht original final (he ▸ hw))

end WindowTree
