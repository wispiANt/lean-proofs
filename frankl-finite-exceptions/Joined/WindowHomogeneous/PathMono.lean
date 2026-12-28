module

public import Joined.Window.Defs
public import Joined.WindowHomogeneous.PathLaw

@[expose] public section

/-! A shifted test fails along the path once it has failed: `U_s` only makes left shifts. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

variable {d m N : ℕ}

/-- The test does not decrease when a label is replaced by one of larger score. -/
def ShiftUp (d : ℕ) (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) : Prop :=
  ∀ U : Finset (Fin N), U.card = d → ∀ x ∈ U, ∀ y ∉ U, v x < v y → f U ≤ f (insert y (U.erase x))

/-- The label in the row at slot `i`, if the slots with `b` are exchanged. -/
def slotLabel (b : Fin d → Bool) (p : RowPos d m ≃ Fin N) (i : Fin d) : Fin N :=
  p (if b i = true then Sum.inr (Sum.inl i) else Sum.inl (Sum.inl i))

theorem slotLabel_ne (b b' : Fin d → Bool) (p : RowPos d m ≃ Fin N) {i j : Fin d} (h : i ≠ j) :
    slotLabel b p i ≠ slotLabel b' p j := by
  intro he
  have := p.injective he
  split_ifs at this <;> simp_all

theorem slotLabel_inj (b : Fin d → Bool) (p : RowPos d m ≃ Fin N) :
    Function.Injective (slotLabel b p) := fun i j h => by
  by_contra hij; exact slotLabel_ne b b p hij h

theorem pool_labels (b : Fin d → Bool) (p : RowPos d m ≃ Fin N) :
    exchangedPool b p = univ.image (slotLabel b p) := by
  ext x
  simp only [exchangedPool,mem_image,mem_univ,true_and,Sum.exists]
  constructor
  · rintro (⟨i,hi⟩ | ⟨i,-⟩)
    · refine ⟨i,?_⟩
      rw [← hi]; unfold slotLabel exchangedPosition; rfl
    · exact i.elim0
  · rintro ⟨i,hi⟩
    exact Or.inl ⟨i,by rw [← hi]; unfold slotLabel exchangedPosition; rfl⟩

theorem pool_update (b : Fin d → Bool) (p : RowPos d m ≃ Fin N) (i : Fin d) (e : Bool)
    (he : e ≠ b i) : exchangedPool b p = insert (slotLabel b p i)
      ((exchangedPool (Function.update b i e) p).erase (slotLabel (Function.update b i e) p i)) ∧
    slotLabel b p i ∉ exchangedPool (Function.update b i e) p := by
  have ho {j : Fin d} (hj : j ≠ i) : slotLabel (Function.update b i e) p j = slotLabel b p j := by
    unfold slotLabel; rw [Function.update_of_ne hj]
  have hi : slotLabel (Function.update b i e) p i ≠ slotLabel b p i := by
    intro h
    have := p.injective h
    rw [Function.update_self] at this
    cases e <;> cases hb : b i <;> simp_all
  constructor
  · rw [pool_labels,pool_labels]
    ext x
    simp only [mem_image,mem_univ,true_and,mem_insert,mem_erase]
    constructor
    · rintro ⟨j,rfl⟩
      by_cases hj : j = i
      · left; rw [hj]
      · right
        exact ⟨slotLabel_ne _ _ p hj,j,ho hj⟩
    · rintro (h | ⟨h,j,rfl⟩)
      · exact ⟨i,h.symm⟩
      · have hj : j ≠ i := fun hj => h (by rw [hj])
        exact ⟨j,(ho hj).symm⟩
  · rw [pool_labels]
    simp only [mem_image,mem_univ,true_and,not_exists]
    intro j
    by_cases hj : j = i
    · rw [hj]; exact hi
    · exact slotLabel_ne _ _ p hj

theorem shift_marks {v : Fin N → ℝ} {f : Finset (Fin N) → ℝ} (hf : ShiftUp d v f)
    (p : RowPos d m ≃ Fin N) (b b' : Fin d → Bool)
    (h : ∀ i, b' i ≠ b i → v (slotLabel b' p i) < v (slotLabel b p i)) :
    f (exchangedPool b' p) ≤ f (exchangedPool b p) := by
  have key (S : Finset (Fin d)) :
      f (exchangedPool (fun i => if i ∈ S then b' i else b i) p) ≤ f (exchangedPool b p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      refine le_trans ?_ ih
      set c := fun i => if i ∈ S then b' i else b i with hc
      have e₁ : (fun j => if j ∈ insert i S then b' j else b j) = Function.update c i (b' i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj,hc]; simp [hj]
      rw [e₁]
      have hci : c i = b i := by simp [hc,hi]
      by_cases hb : b' i = b i
      · rw [hb,← hci,Function.update_eq_self]
      · obtain ⟨h₁,h₂⟩ := pool_update c p i (b' i) (by rwa [hci])
        rw [h₁]
        refine hf _ (by rw [exchanged_pool_card]; simp) _ ?_ _ h₂ ?_
        · rw [pool_labels]; exact mem_image_of_mem _ (mem_univ _)
        · have e₂ : slotLabel (Function.update c i (b' i)) p i = slotLabel b' p i := by
            unfold slotLabel; rw [Function.update_self]
          have e₃ : slotLabel c p i = slotLabel b p i := by unfold slotLabel; rw [hci]
          rw [e₂,e₃]; exact h i hb
  simpa using key univ

end WindowHomogeneous
