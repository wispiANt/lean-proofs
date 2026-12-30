module

public import HY.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α]
variable {V T U A : Finset α} {E : Finset (Finset α)} {x y : α}

def Minimum (V : Finset α) (E : Finset (Finset α)) (T : Finset α) :=
  T ⊆ V ∧ Hits E T ∧ T.card = tau V E

/-- Removing x leaves exactly A unhit. -/
def Light (E : Finset (Finset α)) (T : Finset α) (x : α) (A : Finset α) :=
  x ∈ T ∧ A ∈ E ∧ x ∈ A ∧ (∀ z ∈ T, z ∈ A → z = x) ∧ Hits (E.erase A) (T.erase x)

theorem swap (h : Five V E) (t : Minimum V E T)
    (a : Light E T x A) (hy : y ∈ A) (ne : y ≠ x) :
    Minimum V E (insert y (T.erase x)) ∧ Light E (insert y (T.erase x)) y A ∧
      insert x ((insert y (T.erase x)).erase y) = T := by
  obtain ⟨hx,ha,hxa,unique,rest⟩ := a
  have out : y ∉ T := fun ht => ne (unique y ht hy)
  have hy' : y ∉ T.erase x := fun ht => out (mem_erase.mp ht).2
  have back := erase_insert hy'
  refine ⟨⟨insert_subset ((h A ha).1 hy) (Subset.trans (erase_subset _ _) t.1), ?_, ?_⟩,
    ⟨mem_insert_self _ _, ha, hy, ?_, by rw [back]; exact rest⟩, by rw [back, insert_erase hx]⟩
  · intro e he
    by_cases eq : e = A
    · subst e
      exact ⟨y, mem_insert_self _ _, hy⟩
    obtain ⟨z,hz,hze⟩ := rest e (mem_erase.mpr ⟨eq,he⟩)
    exact ⟨z,mem_insert_of_mem hz,hze⟩
  · rw [card_insert_of_notMem hy', card_erase_add_one hx, t.2.2]
  · intro z hz hzA
    rcases mem_insert.mp hz with eq | hz
    · exact eq
    exact False.elim ((mem_erase.mp hz).1 (unique z (mem_erase.mp hz).2 hzA))

theorem four_choices (h : Five V E) (a : Light E T x A) : (A.erase x).card = 4 := by
  rw [card_erase_of_mem a.2.2.1, (h A a.2.1).2]

def Move (E : Finset (Finset α)) (T U : Finset α) :=
  ∃ x y A, Light E T x A ∧ y ∈ A ∧ y ≠ x ∧ U = insert y (T.erase x)

theorem reverse_move (h : Five V E) (t : Minimum V E T)
    (m : Move E T U) : Minimum V E U ∧ Move E U T := by
  obtain ⟨x,y,A,a,hy,ne,rfl⟩ := m
  obtain ⟨u,b,back⟩ := swap h t a hy ne
  exact ⟨u,y,x,A,b,a.2.2.1,Ne.symm ne,back.symm⟩

open Classical in
theorem balance (h : Five V E) (F : Finset (Finset α))
    (hf : ∀ T ∈ F, Minimum V E T) (weight : Finset α → Finset α → ℕ) :
    (∑ T ∈ F, ∑ U ∈ F, if Move E T U then weight T U else 0) =
    ∑ T ∈ F, ∑ U ∈ F, if Move E T U then weight U T else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun U hu => sum_congr rfl fun T ht => ?_
  have equiv : Move E T U ↔ Move E U T :=
    ⟨fun m => (reverse_move h (hf T ht) m).2, fun m => (reverse_move h (hf U hu) m).2⟩
  simp only [equiv]

end HenningYeo
