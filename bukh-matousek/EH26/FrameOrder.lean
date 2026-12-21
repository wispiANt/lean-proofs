module

public import EH26.FrameSymbols

@[expose] public section

/-! The anchored description produces genuine order checks for the
imported pivot verifier, with arbitrary repeated and common labels. -/
namespace EH26.Frame.Symbols
open Lean.Grind Std
variable {G I : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]
variable {A B V S : Type} {D : B → I → I → G} {H : Anchors D} {common : A → G}

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
/-- Any finite word embeds strictly into the interval. -/
theorem embed (H : Anchors D) (n : Nat) :
    ∃ f : Nat → I, (∀ i, i < n → H.Inside (f i)) ∧
      ∀ i j, i < j → j < n → f i < f j := by
  induction n with
  | zero => exact ⟨fun _ => H.l,by intros; omega,by intros; omega⟩
  | succ n ih =>
    obtain ⟨f,inside,inc⟩ := ih
    have step : ∃ y, H.Inside y ∧ ∀ i, i < n → f i < y := by
      by_cases empty : n = 0
      · obtain ⟨y,ly,yr⟩ := H.dense _ _ H.room
        exact ⟨y,⟨ly,yr⟩,by intros; omega⟩
      have last := inside (n-1) (by omega)
      obtain ⟨y,ly,yr⟩ := H.dense _ _ last.2
      refine ⟨y,⟨Preorder.lt_trans last.1 ly,yr⟩,?_⟩
      intro i hi
      by_cases eq : i = n-1
      · rwa [eq]
      exact Preorder.lt_trans (inc _ _ (by omega) (by omega)) ly
    obtain ⟨y,hy,all⟩ := step
    refine ⟨fun i => if i = n then y else f i,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact hy
      · exact inside i (by omega)
    intro i j ij jn
    dsimp only
    rw [ite_eq_right (by omega : i ≠ n)]
    split
    · exact all i (by omega)
    · exact inc i j ij (by omega)

end EH26.Frame.Symbols
