module
public import Multipartite.FourFrames
@[expose] public section
namespace Gap.Four.Project
open Finset
open scoped Classical
variable {k : ℕ} (G : Graph k 4) (e : Equiv.Perm (Fin k))

def rename : Graph k 4 where
  V := G.V
  part := e ∘ G.part
  onto := e.surjective.comp G.onto
  color := G.color
  symm := G.symm

theorem adj_eq : (rename G e).Adj = G.Adj := by
  funext c x y
  exact propext (and_congr (not_congr e.injective.eq_iff) Iff.rfl)

theorem reach_eq : (rename G e).Reach = G.Reach := by
  unfold Graph.Reach
  rw [adj_eq]
  rfl

theorem cost_eq : (rename G e).cost = G.cost := by
  unfold Graph.cost Graph.Covers
  rw [reach_eq]
  rfl

theorem word_eq (x : G.V) : (rename G e).word x = G.word x := by
  have eq : (rename G e).rep = G.rep := by
    funext c y
    unfold Graph.rep
    congr 1
    rw [reach_eq]
  unfold Graph.word
  rw [eq]
  rfl

theorem move_pair (hk : 2 ≤ k) (a b : Fin k) (h : a ≠ b) :
    ∃ f : Equiv.Perm (Fin k), f a = ⟨0,by omega⟩ ∧ f b = ⟨1,by omega⟩ := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  let g := Equiv.swap a i
  have ga : g a = i := Equiv.swap_apply_left _ _
  have gb : i ≠ g b := by rw [← ga]; exact g.injective.ne h
  refine ⟨g.trans (Equiv.swap (g b) j),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,ga]
  exact Equiv.swap_apply_of_ne_of_ne gb (by simp [i,j])

end Gap.Four.Project
