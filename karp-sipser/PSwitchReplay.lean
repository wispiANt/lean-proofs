module
public import KSUSwitchCore
@[expose] public section
namespace Par
open Finset KS KSRandom KSDouble Pin
noncomputable section
variable {V : Type} {E F H : V → V → Prop} {L : Finset V} {k : ℕ}

/-- Replay a deletion order after changing edges on a protected set.
It can include original isolates as well as every surviving vertex. -/
private theorem replay (p : KS.Peels E H k)
    (rows : ∀ i j, H i j → i ∈ L) (cols : ∀ i j, H i j → j ∈ L)
    (safeR : ∀ i ∈ L, ∀ j, E i j → ∃ v, H i v)
    (safeC : ∀ j ∈ L, ∀ i, E i j → ∃ u, H u j)
    (away : SameAway E F L) : KS.Peels F (Inside F L) k := by
  induction p generalizing F with
  | refl E =>
    have eq : Inside F L = F := by
      funext i j
      apply propext
      refine ⟨fun h => h.1,fun h => ⟨h,?_,?_⟩⟩
      · by_contra no
        exact no (rows _ _ ((away _ _ (.inl no)).mpr h))
      · by_contra no
        exact no (cols _ _ ((away _ _ (.inr no)).mpr h))
    rw [eq]
    exact .refl _
  | @step E H u v k leaf q ih =>
    have nu : u ∉ L := by
      intro hu
      obtain ⟨j,e⟩ := safeR _ hu _ leaf.1
      exact (terminal_sub q _ _ e).2.1 rfl
    have nv : v ∉ L := by
      intro hv
      obtain ⟨i,e⟩ := safeC _ hv _ leaf.1
      exact (terminal_sub q _ _ e).2.2 rfl
    have a' : SameAway (cut E u v) (cut F u v) L :=
      fun i j h => and_congr (away i j h) Iff.rfl
    have p' := ih rows cols (fun i hi j e => safeR i hi j e.1)
      (fun j hj i e => safeC j hj i e.1) a'
    have eq : Inside (cut F u v) L = Inside F L := by
      funext i j
      apply propext
      exact ⟨fun ⟨h,a,b⟩ => ⟨h.1,a,b⟩,fun ⟨h,a,b⟩ =>
        ⟨⟨h,fun eq => nu (eq ▸ a),fun eq => nv (eq ▸ b)⟩,a,b⟩⟩
    rw [eq] at p'
    exact .step (u := u) (v := v) ⟨(away _ _ (.inl nu)).mp leaf.1,leaf.2.imp
      (fun l j h => l _ ((away _ _ (.inl nu)).mpr h))
      (fun r i h => r _ ((away _ _ (.inr nv)).mpr h))⟩ p'

variable [Fintype V]
theorem replay_core (sym : ∀ i j, E i j → E j i)
    (sub : live (core E) ⊆ L)
    (safe : ∀ i ∈ L, ∀ j, E i j → i ∈ live (core E))
    (away : SameAway E F L) (term : KS.Terminal (Inside F L)) :
    core F = Inside F L := by
  have row (i j : V) (e : core E i j) := sub (mem_live.mpr ⟨j,e⟩)
  have col (i j : V) (e : core E i j) := row _ _ (core_sym sym _ _ e)
  apply Eq.symm
  apply (canonical (replay (run E).1 row col (fun i hi j e => mem_live.mp (safe i hi j e))
    ?_ away) term).1
  intro j hj i e
  obtain ⟨k,h⟩ := mem_live.mp (safe j hj i (sym _ _ e))
  exact ⟨k,core_sym sym _ _ h⟩

end
end Par
