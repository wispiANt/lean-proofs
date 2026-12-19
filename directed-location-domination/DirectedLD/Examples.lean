module

public import DirectedLD.Main

@[expose] public section

namespace DirectedLD
open Finset

/-- For `n ≥ 3`, the directed cycle 0 → 1 → 2 → 0, with any remaining vertices isolated. -/
def cycleRows {n : ℕ} (v : Fin n) : Set (Fin n) :=
  {u | u.val < 3 ∧ v.val = (u.val + 1) % 3}

def triangle := @cycleRows 3
def isolated := @cycleRows 4

private theorem checkRows (n : ℕ)
    (a : ∀ v : Fin n, ¬ (v.val < 3 ∧ v.val = (v.val + 1) % 3))
    (b : ∀ v w : Fin n, (∀ u : Fin n,
      (u.val < 3 ∧ v.val = (u.val + 1) % 3) ↔
      (u.val < 3 ∧ w.val = (u.val + 1) % 3)) → v = w)
    (c : ∀ v w : Fin n, (∀ u : Fin n,
      (u = v ∨ u.val < 3 ∧ v.val = (u.val + 1) % 3) ↔
      (u = w ∨ u.val < 3 ∧ w.val = (u.val + 1) % 3)) → v = w) :
    (∀ v : Fin n, v ∉ cycleRows v) ∧ Function.Injective (@cycleRows n) ∧
    Function.Injective (fun v : Fin n => insert v (cycleRows v)) :=
  ⟨a,fun {v w} e => b v w (Set.ext_iff.mp e),fun {v w} e => c v w (Set.ext_iff.mp e)⟩

theorem triangle_hyp :
    (∀ v, v ∉ triangle v) ∧ Function.Injective triangle ∧
    Function.Injective (fun v => insert v (triangle v)) ∧
    ∀ v, (triangle v).Nonempty := by
  obtain ⟨a,b,c⟩ := checkRows 3 (by decide) (by decide) (by decide)
  exact ⟨a,b,c,show ∀ v : Fin 3, ∃ u : Fin 3, u.val < 3 ∧ v.val = (u.val + 1) % 3
    from by decide⟩

theorem isolated_props :
    (∀ v, v ∉ isolated v) ∧ Function.Injective isolated ∧
    Function.Injective (fun v => insert v (isolated v)) ∧ isolated 3 = ∅ := by
  obtain ⟨a,b,c⟩ := checkRows 4 (by decide) (by decide) (by decide)
  refine ⟨a,b,c,Set.eq_empty_of_forall_notMem ?_⟩
  change ∀ u : Fin 4, ¬ (u.val < 3 ∧ (3 : Fin 4).val = (u.val + 1) % 3)
  decide

theorem triangle_lower (T : Finset (Fin 3))
    (dom : ∀ v ∉ T, ∃ u ∈ T, u ∈ triangle v) : 2 ≤ T.card := by
  revert T
  change ∀ T : Finset (Fin 3), (∀ v ∉ T, ∃ u ∈ T,
    u.val < 3 ∧ v.val = (u.val + 1) % 3) → 2 ≤ T.card
  decide

/-- Domination alone forces three selections, so even locating-dominating
sets cannot satisfy the uncorrected bound on the four-vertex example. -/
theorem isolated_lower (T : Finset (Fin 4))
    (dom : ∀ v ∉ T, ∃ u ∈ T, u ∈ isolated v) :
    2 * Fintype.card (Fin 4) < 3 * T.card := by
  revert T
  change ∀ T : Finset (Fin 4), (∀ v ∉ T, ∃ u ∈ T,
    u.val < 3 ∧ v.val = (u.val + 1) % 3) → 2 * Fintype.card (Fin 4) < 3 * T.card
  decide
end DirectedLD
