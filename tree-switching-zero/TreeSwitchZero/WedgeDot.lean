module

public import TreeSwitchZero.WedgeClosed
public import TreeSwitchZero.WedgeSwap

@[expose] public section


/-! Contracting a closed cofactor vector with a new row computes the
corresponding ordered determinant. -/
namespace TreeSwitchZero.Residue.Forms
open Matrix Finset
variable {V J ι : Type} [DecidableEq V] [Fintype J] [DecidableEq J]

theorem wedge_dot (e : J → V) (w : ι → Vector V) (hw : ∀ i, Closed (w i))
    (l : List ι) (hl : l.length + 1 = Fintype.card J) :
    ∃ u : Vec J V, div e u = 0 ∧ ∀ a, dot (w a ∘ e) u = wedge (fun i => w i ∘ e) (a::l) := by
  let E := Fintype.equivFin J
  let r := E.symm ⟨0, by omega⟩
  have hr : (E r).val = 0 := by simp [r]
  let row (j : J) := (l[(E j).val - 1]?.map w).getD 0
  let M : Matrix J J (RatFun V) := Matrix.of fun i j => row i (e j)
  refine ⟨cofactor M r, cofactor_closed e M r ?_, ?_⟩
  · intro j _ i k
    change deriv _ (row j (e k)) = deriv _ (row j (e i))
    unfold row
    cases l[(E j).val - 1]? with
    | none => exact (map_zero _).trans (map_zero _).symm
    | some a => exact hw a _ _
  · intro a
    let N := wedgeMatrix (fun i => w i ∘ e) (a::l)
    have hn : N r = w a ∘ e := by
      funext j
      simp [N,wedgeMatrix,show (Fintype.equivFin J r).val = 0 from hr]
    rw [← hn]
    apply cofactor_dot M N r
    intro i hi j
    have ne : (E i).val ≠ 0 := fun h => hi (E.injective (Fin.ext (h.trans hr.symm)))
    change (((a::l).map (fun b => w b ∘ e))[(E i).val]?.getD 0) j = row i (e j)
    rw [List.map_cons,List.getElem?_cons,ite_eq_right ne,List.getElem?_map]
    unfold row
    cases l[(E i).val - 1]? <;> rfl

end TreeSwitchZero.Residue.Forms
