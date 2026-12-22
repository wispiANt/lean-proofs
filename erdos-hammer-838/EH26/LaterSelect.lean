module

public import EH26.LaterTotal

/-! Keep the designated row, then one representative of every
other observed entrance key. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

def Unique (f : X → Nat) (l : List X) :=
  ∀ x ∈ l, ∀ y ∈ l, f y = f x → x = y

theorem choose (f : X → Nat) (x : X) (ys : List X) :
    ∃ zs : List X, zs ⊆ ys ∧ (x::zs).Nodup ∧ Unique f (x::zs) ∧
      ∀ y ∈ ys, ∃ v ∈ x::zs, f v = f y := by
  induction ys with
  | nil =>
    refine ⟨[],List.Subset.refl _,by simp,?_,by simp⟩
    simp [Unique]
  | cons y ys ih =>
    obtain ⟨zs,s,n,u,c⟩ := ih
    by_cases e : ∃ v ∈ x::zs, f v = f y
    · refine ⟨zs,fun _ m => List.mem_cons_of_mem _ (s m),n,u,?_⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact e
      exact c _ m
    have a : x ≠ y := fun h => e ⟨x,List.mem_cons_self,congrArg f h⟩
    have b : y ∉ zs := fun h => e ⟨y,List.mem_cons_of_mem _ h,rfl⟩
    refine ⟨y::zs,?_,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (s m)
    · simp only [List.nodup_cons,List.mem_cons,not_or] at n ⊢
      exact ⟨⟨a,n.1⟩,b,n.2⟩
    · have d (w : X) (h : w ∈ x::y::zs) : w = y ∨ w ∈ x::zs := by
        simp only [List.mem_cons] at *; grind
      intro z hz w hw eq
      rcases d _ hz with rfl|p <;> rcases d _ hw with rfl|q
      · rfl
      · exact False.elim (e ⟨w,q,eq⟩)
      · exact False.elim (e ⟨z,p,eq.symm⟩)
      exact u z p w q eq
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact ⟨_,by simp,rfl⟩
    obtain ⟨v,hv,q⟩ := c z m
    exact ⟨v,by simp only [List.mem_cons] at hv ⊢; grind,q⟩

end EH26.Later
