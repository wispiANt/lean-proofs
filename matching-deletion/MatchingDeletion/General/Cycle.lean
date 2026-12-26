module

public import Mathlib.Data.Finset.Max
public import MatchingDeletion.General.Holes

@[expose] public section
namespace MatchingDeletion.General
open Finset
variable {r n C : ℕ}

def step (p : Fin r) : Fin r :=
  ⟨if p.val + 1 < r then p.val + 1 else 0, by split <;> omega⟩

def triple (p : Fin r) : Finset (Fin r) := {p, step p, step (step p)}
lemma step_val (p : Fin r) : (step p).val = if p.val + 1 < r then p.val + 1 else 0 := rfl

lemma three (hr : 3 ≤ r) (p : Fin r) : #(triple p) = 3 := by
  have a : p ≠ step p := by simp only [ne_eq, Fin.ext_iff, step_val]; split <;> omega
  have b : p ≠ step (step p) := by
    simp only [ne_eq, Fin.ext_iff, step_val]
    split_ifs <;> omega
  have c : step p ≠ step (step p) := by
    generalize step p = q
    simp only [ne_eq, Fin.ext_iff, step_val]
    split <;> omega
  simp [triple, a, b, c]

lemma boundary (U : Finset (Fin r)) (hne : U.Nonempty) (hu : U ≠ univ) :
    ∃ p ∈ U, step p ∉ U := by
  by_contra! h
  let p := U.max' hne
  have hp : p ∈ U := max'_mem _ _
  have le : (step p).val ≤ p.val := U.le_max' _ (h p hp)
  have hz : (step p).val = 0 := by simp only [step, Fin.val_mk] at le ⊢; split at le <;> split <;> omega
  apply hu
  apply eq_univ_of_forall
  rintro ⟨j,hj⟩
  induction j with
  | zero => exact (show step p = ⟨0,hj⟩ from Fin.ext hz) ▸ h p hp
  | succ j ih =>
    have he : step ⟨j,by omega⟩ = (⟨j+1,hj⟩ : Fin r) := by
      simp [step, hj]
    rw [← he]
    exact h _ (ih (by omega))

/-- One extra start at zero, plus C-1 starts at every part. -/
noncomputable def cycle (hC : 1 ≤ C) (hr : 3 ≤ r) (hn : r * (C - 1) + 1 ≤ n) : Layout r n C := by
  classical
  let X := Option (Fin r × Fin (C-1))
  let e : X ↪ Fin n := (Function.Embedding.nonempty_of_card_le (by simpa [X] using hn)).some
  let start : X → Fin r := fun x ↦ (x.map Prod.fst).getD ⟨0,by omega⟩
  let P (i : Fin n) : Finset (Fin r) :=
    if hi : ∃ x, e x = i then triple (start hi.choose) else ∅
  have pe (x : X) : P (e x) = triple (start x) := by
    unfold P
    split
    · rename_i h
      rw [e.injective h.choose_spec]
    · exact False.elim (by apply ‹¬ ∃ y, e y = e x›; exact ⟨x,rfl⟩)
  have inv (i) (hi : (P i).Nonempty) : ∃ x, e x = i := by
    by_contra h
    simp [P,h] at hi
  refine ⟨P, fun i ↦ ?_, ?_, fun U ne proper ↦ ?_⟩
  · unfold P
    split
    · exact Or.inr (three hr _)
    · simp
  · have eq : {i ∈ (univ : Finset (Fin n)) | (P i).Nonempty} = univ.map e := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map]
      exact ⟨inv i, by rintro ⟨x,rfl⟩; rw [pe]; exact ⟨_,mem_insert_self _ _⟩⟩
    rw [eq,card_map,card_univ]
    simp [X]
  · obtain ⟨p,hp,out⟩ := boundary U ne proper
    let S := U.erase p
    let W : Finset X := insert none ((S ×ˢ (univ : Finset (Fin (C-1)))).image some)
    have incl : {i ∈ (univ : Finset (Fin n)) | (P i).Nonempty ∧ P i ⊆ U} ⊆ W.map e := by
      intro i hi
      obtain ⟨hi,sub⟩ := (mem_filter.mp hi).2
      obtain ⟨x,rfl⟩ := inv i hi
      rw [pe] at sub
      refine mem_map.mpr ⟨x,?_,rfl⟩
      cases x with
      | none => exact mem_insert_self _ _
      | some x =>
        have hx : x.1 ∈ U := sub (mem_insert_self _ _)
        have nx : x.1 ≠ p := by
          intro eq
          apply out
          rw [← eq]
          exact sub (mem_insert_of_mem (mem_insert_self _ _))
        exact mem_insert_of_mem (mem_image.mpr ⟨x,mem_product.mpr
          ⟨mem_erase.mpr ⟨nx,hx⟩,mem_univ _⟩,rfl⟩)
    by_cases small : #U < 2
    · rw [filter_false_of_mem (by
        intro i _ h
        obtain ⟨x,rfl⟩ := inv i h.1
        have l := card_le_card h.2
        rw [pe,three hr] at l
        omega)]
      simp
    have cw : #W ≤ (#U - 1) * (C - 1) + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
      simp [S,card_erase_of_mem hp]
    apply (card_le_card incl).trans
    rw [card_map]
    apply cw.trans
    rw [Nat.mul_sub, mul_one]
    have := Nat.mul_le_mul_left (#U - 1) hC
    rw [mul_one] at this
    omega

end MatchingDeletion.General
