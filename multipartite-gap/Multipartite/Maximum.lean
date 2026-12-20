module
public import Multipartite.Limits
public import Mathlib.Algebra.Group.Fin.Basic
@[expose] public section
namespace Gap

def cyclic (k r : ℕ) [NeZero r] : Graph k r where
  V := Fin k × Fin r
  part := Prod.fst
  onto := fun i => ⟨(i,0),rfl⟩
  color x y := x.2 + y.2
  symm _ _ := add_comm _ _

theorem cyclic_spans {k r : ℕ} [NeZero r] (hk : 2 ≤ k) : (cyclic k r).Spanning := by
  intro x c
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  let y := if x.1 = i then j else i
  refine ⟨(y,c-x.2),?_,add_sub_cancel _ _⟩
  change x.1 ≠ y
  have : i ≠ j := by simp [i,j]
  unfold y; split <;> grind

theorem maximum (s : Bool) {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    ∃ G : Graph k r, (s = true → G.Spanning) ∧ G.cost = worst s k r := by
  have : NeZero r := ⟨by omega⟩
  let S := {n | ∃ G : Graph k r, (s = true → G.Spanning) ∧ G.cost = n}
  have nonempty : S.Nonempty := ⟨_,cyclic k r,fun _ => cyclic_spans hk,rfl⟩
  exact Nat.sSup_mem nonempty ⟨2*r-1,by rintro _ ⟨G,_,rfl⟩; exact G.bound hk⟩
end Gap
