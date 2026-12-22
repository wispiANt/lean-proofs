module

public import EH26.CellsRegister

/-! Unused archive entries have no semantic effect. This matters for
passive menus because an inactive leaf has answer zero and need not
have supplied any observed triangle. -/

@[expose] public section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker

variable {a : Copy} {C : Calendar} {M N : Moves} {s : Nat}

def Matches (a : Copy) (M N : Moves) :=
  ∀ t i, a.leaves i → 0 < a.tree t i → M t (a.tree t i) = N t (a.tree t i)

theorem Matches.take {D} {S : System D} {f : Nat} {d : D} {L : Leaves}
    (m : Matches a M N) (u : ∀ i, L i → a.leaves i)
    (q : Q C S a f s L M d) : Q C S a f s L N d := by
  induction f generalizing s L M N d with
  | zero =>
    rw [Q] at q ⊢
    exact fun i hi => Render.transport (q i hi) (u i hi) (fun _ _ _ => rfl)
      (fun _ _ h p => (m _ _ h p).symm)
  | succ f ih =>
    rw [Q] at q ⊢
    constructor
    · intro h
      obtain ⟨v,hv⟩ := q.1 h
      refine ⟨v,fun i hi => ?_⟩
      obtain ⟨e,he,t⟩ := hv i hi
      refine ⟨_,he,ih ?_ (fun j z => u j z.1) t⟩
      intro t i hi p
      unfold patch
      split
      · rfl
      · exact m _ _ hi p
    · exact fun p e he => ih m u (q.2 p e he)

end EH26.Cells
