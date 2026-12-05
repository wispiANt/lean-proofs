module

public import Mathlib
public import RotDist.Defs
public import RotDist.Basic

@[expose] public section

/-!
# From rotation paths to the rotation graph

Connects the proof's step relation to `rotationGraph`: graph walks are exactly rotation paths,
so the two bounds of `RotDist/Basic.lean` give the diameter.
-/

namespace RotDist.Graph

open RotDist

theorem rotStep_of_right {s t : BinTree} (h : RightRotation s t) : RotStep s t := by
  induction h with
  | root a b c => exact .rotRight a b c
  | left r _ ih => exact .inLeft ih
  | right l _ ih => exact .inRight ih

theorem rotStep_of_right_symm {s t : BinTree} (h : RightRotation s t) : RotStep t s := by
  induction h with
  | root a b c => exact .rotLeft a b c
  | left r _ ih => exact .inLeft ih
  | right l _ ih => exact .inRight ih

theorem right_of_rotStep {s t : BinTree} (h : RotStep s t) :
    RightRotation s t ∨ RightRotation t s := by
  induction h with
  | rotRight a b c => exact .inl (.root a b c)
  | rotLeft a b c => exact .inr (.root a b c)
  | inLeft _ ih =>
    rcases ih with h | h
    · exact .inl (.left _ h)
    · exact .inr (.left _ h)
  | inRight _ ih =>
    rcases ih with h | h
    · exact .inl (.right _ h)
    · exact .inr (.right _ h)

theorem rotStep_ne {s t : BinTree} (h : RotStep s t) : s ≠ t := by
  induction h with
  | rotRight a b c =>
    intro e
    injection e with e₁ _
    have := congrArg BinTree.size e₁
    simp only [BinTree.size] at this
    omega
  | rotLeft a b c =>
    intro e
    injection e with e₁ _
    have := congrArg BinTree.size e₁
    simp only [BinTree.size] at this
    omega
  | inLeft _ ih =>
    intro e
    injection e with e₁ _
    exact ih e₁
  | inRight _ ih =>
    intro e
    injection e with _ e₂
    exact ih e₂

theorem adj_iff {n : ℕ} {u v : {t : BinTree // t.size = n}} :
    (rotationGraph n).Adj u v ↔ RotStep u.1 v.1 := by
  simp only [rotationGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact rotStep_of_right h
    · exact rotStep_of_right_symm h
  · intro h
    exact ⟨fun e => rotStep_ne h (congrArg Subtype.val e), right_of_rotStep h⟩

theorem steps_of_walk {n : ℕ} {u v : {t : BinTree // t.size = n}}
    (w : (rotationGraph n).Walk u v) : RotSteps w.length u.1 v.1 := by
  induction w with
  | nil => exact .refl _
  | cons h _ ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact .step (adj_iff.1 h) ih

theorem walk_of_steps {n k : ℕ} {s t : BinTree} (h : RotSteps k s t) :
    ∀ (hs : s.size = n) (ht : t.size = n),
      ∃ w : (rotationGraph n).Walk ⟨s, hs⟩ ⟨t, ht⟩, w.length = k := by
  induction h with
  | refl t => exact fun _ _ => ⟨.nil, rfl⟩
  | step hst _ ih =>
    intro hs ht
    obtain ⟨w, hw⟩ := ih ((RotationUpper.step_size hst).symm.trans hs) ht
    exact ⟨.cons (adj_iff.2 hst) w, by rw [SimpleGraph.Walk.length_cons, hw]⟩

theorem diameter_eq (n : ℕ) (hn : 11 ≤ n) :
    (rotationGraph n).ediam = ((2 * n - 6 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    obtain ⟨k, hk, hpath⟩ := RotationUpper.short_path u.1 v.1 n u.2 v.2 hn
    obtain ⟨w, hw⟩ := walk_of_steps hpath u.2 v.2
    calc (rotationGraph n).edist u v ≤ w.length := SimpleGraph.edist_le w
      _ = k := by rw [hw]
      _ ≤ _ := by exact_mod_cast hk
  · obtain ⟨t, u, ht, hu, hLower⟩ := A005152Rotation.far_pair n hn
    refine le_trans (not_lt.1 fun hlt => ?_)
      (SimpleGraph.edist_le_ediam (u := ⟨t, ht⟩) (v := ⟨u, hu⟩))
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
    rw [← hw] at hlt
    exact hLower _ (by exact_mod_cast hlt) (steps_of_walk w)

end RotDist.Graph
