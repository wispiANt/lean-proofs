module

public import EH26.FrameSizes

@[expose] public section

/-! Select one representative per nonzero comparability class, without
requiring a decision procedure for Archimedean equivalence. -/
namespace BM.Compile
open Lean.Grind Std EH26.Frame
variable {A G : Type} [IntModule G] [LE G] [IsLinearOrder G]

theorem select (xs : List A) (f : A → G) :
    ∃ n ≤ xs.length, ∃ rep : Fin n → A,
      (∀ i, rep i ∈ xs ∧ f (rep i) ≠ 0) ∧
      (∀ i j, i ≠ j → ¬Comparable (f (rep i)) (f (rep j))) ∧
      ∀ a ∈ xs, f a ≠ 0 → ∃ i, Comparable (f a) (f (rep i)) := by
  classical
  induction xs with
  | nil => exact ⟨0, Nat.le_refl _, Fin.elim0, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by simp⟩
  | cons a xs ih =>
    obtain ⟨n,b,rep,good,sep,full⟩ := ih
    by_cases seen : f a ≠ 0 → ∃ i, Comparable (f a) (f (rep i))
    · refine ⟨n,by simp; omega,rep,fun i => ⟨.tail _ (good i).1,(good i).2⟩,sep,?_⟩
      exact List.forall_mem_cons.mpr ⟨seen,full⟩
    have nz : f a ≠ 0 := by intro z; exact seen (fun h => False.elim (h z))
    have fresh (i : Fin n) : ¬ Comparable (f a) (f (rep i)) :=
      fun h => seen (fun _ => ⟨i,h⟩)
    let ext : Fin (n+1) → A := Fin.cases a rep
    refine ⟨n+1,by simpa using b,ext,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨.head _,nz⟩
      | succ i => exact ⟨.tail _ (good i).1,(good i).2⟩
    · intro i j ne tie
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact ne rfl
      · exact fresh _ tie
      · exact fresh _ tie.symm
      · exact sep _ _ (fun e => ne (congrArg Fin.succ e)) tie
    intro x hx nn
    rcases List.mem_cons.mp hx with rfl|m
    · have h : Bounded (f x) (f x) := bounded_of_le (le_refl _)
      exact ⟨0,h,h⟩
    obtain ⟨i,hi⟩ := full x m nn
    exact ⟨i.succ,hi⟩
end BM.Compile
