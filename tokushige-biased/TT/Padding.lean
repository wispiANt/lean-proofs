module

public import TT.Induction

@[expose] public section

/-! Adapted from the companion two-point proof, the two-point module Padding.
 Padding by a free last coordinate, including descent of the common core. -/
namespace TT
open Finset
variable {n : ℕ}

def drop (X : PointSet (n+1)) : PointSet n := univ.filter fun i => i.castSucc ∈ X
def pad (F : Family n) : Family (n+1) := univ.filter fun X => drop X ∈ F

@[simp] theorem drop_lift (X : PointSet n) : drop (liftSet X) = X := by
  ext i; simp [drop]

@[simp] theorem drop_insert (X : PointSet (n+1)) :
    drop (insert (Fin.last n) X) = drop X := by
  ext i; simp [drop,Fin.castSucc_ne_last]

@[simp] theorem pad_absent (F : Family n) : absent (pad F) = F := by
  ext; simp [pad]

@[simp] theorem pad_present (F : Family n) : present (pad F) = F := by
  ext; simp [pad,withLast]

theorem pad_mass (p : ℝ) (F : Family n) : mass p (pad F) = mass p F := by
  rw [mass_split,pad_absent,pad_present]
  ring

theorem pad_union {F : Fin 3 → Family n} {u : ℕ} (h : UnionBound u F) :
    UnionBound (u+1) (fun i => pad (F i)) := by
  intro X hx
  let Y := fun i => drop (X i)
  have hy : ∀ i, Y i ∈ F i := fun i => (mem_filter.mp (hx i)).2
  have hs : univ.biUnion X ⊆ withLast (univ.biUnion Y) := by
    intro x h
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
    induction x using Fin.lastCases with
    | last => exact mem_insert_self _ _
    | cast y =>
      exact mem_insert_of_mem (cast_in.mpr (mem_biUnion.mpr
        ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hx⟩⟩))
  apply le_trans (card_le_card hs)
  rw [withLast,card_insert_of_notMem (last_out _),liftSet,card_map]
  exact Nat.add_le_add_right (h Y hy) _

theorem unpad {F : Fin 3 → Family n} (h : Common (fun i => pad (F i))) : Common F := by
  obtain ⟨a,ha,C,hC,h⟩ := h
  change ∀ i, pad (F i) = ball C a at h
  have hl : Fin.last n ∉ C := by
    intro hi
    obtain ⟨A,hs,hA⟩ := exists_subset_card_eq (s := C.erase (Fin.last n))
      (show a ≤ (C.erase (Fin.last n)).card by rw [card_erase_of_mem hi]; omega)
    have hs' := hs.trans (erase_subset _ _)
    have h1 : A ∈ pad (F 0) := by
      rw [h 0,mem_ball,inter_eq_left.mpr hs',hA]
    have h2 : insert (Fin.last n) A ∈ pad (F 0) := by simpa [pad] using h1
    rw [h 0,mem_ball,inter_eq_left.mpr (insert_subset hi hs'),
      card_insert_of_notMem (fun h => notMem_erase _ _ (hs h)),hA] at h2
    omega
  obtain ⟨D,hD|hD⟩ := split_set C
  · subst C
    rw [liftSet,card_map] at hC
    refine ⟨a,ha,D,hC,fun i => ?_⟩
    rw [← pad_absent (F i),h i,absent_ball]
  exact False.elim (hl (hD.symm ▸ mem_insert_self _ _))

theorem predecessor (hn : 3 ≤ n) (hu : n < 6) (ih : Sharp (n+1)) : Sharp n := by
  intro F hc hne hv
  have h := pad_union hc
  rw [show n-3+1 = n+1-3 by omega] at h
  apply unpad
  apply ih _ h
  · intro i
    obtain ⟨X,hX⟩ := hne i
    exact ⟨liftSet X,by simp [pad,hX]⟩
  have he : e (n+1) = e n := by interval_cases n <;> rfl
  simpa only [value,he,pad_mass] using hv

end TT
