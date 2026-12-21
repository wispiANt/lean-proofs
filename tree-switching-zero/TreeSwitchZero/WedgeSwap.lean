module

public import TreeSwitchZero.WedgeList

@[expose] public section


/-! Adjacent transpositions in the enumerated determinant. -/
namespace TreeSwitchZero.Residue.Forms
open Matrix Equiv
variable {J ι R : Type} [Fintype J] [DecidableEq J] [CommRing R]

theorem wedge_swap (w : ι → J → R) (t : List ι) (a b : ι) (l : List ι)
    (h : (t ++ a :: b :: l).length = Fintype.card J) :
    wedge w (t ++ a :: b :: l) = -wedge w (t ++ b :: a :: l) := by
  simp only [List.length_append,List.length_cons] at h
  let e := Fintype.equivFin J
  let i := e.symm ⟨t.length,by omega⟩
  let k := e.symm ⟨t.length+1,by omega⟩
  have hi : (e i).val = t.length := by simp [i]
  have hk : (e k).val = t.length+1 := by simp [k]
  have ne : i ≠ k := by intro he; rw [he,hk] at hi; omega
  let M := wedgeMatrix w (t ++ b :: a :: l)
  have eq : wedgeMatrix w (t ++ a :: b :: l) = M.submatrix (swap i k) id := by
    ext u v
    change (((t ++ a :: b :: l).map w)[(e u).val]?.getD 0) v =
      (((t ++ b :: a :: l).map w)[(e (swap i k u)).val]?.getD 0) v
    simp only [List.getElem?_map]
    by_cases hu : u = i
    · rw [hu,swap_apply_left,hi,hk,List.getElem?_append_right le_rfl,
        List.getElem?_append_right (by omega)]
      simp
    by_cases hv : u = k
    · rw [hv,swap_apply_right,hi,hk,List.getElem?_append_right (by omega),
        List.getElem?_append_right le_rfl]
      simp
    rw [swap_apply_of_ne_of_ne hu hv]
    by_cases small : (e u).val < t.length
    · rw [List.getElem?_append_left small,List.getElem?_append_left small]
    have one : (e u).val ≠ t.length := fun z => hu (e.injective (Fin.ext (z.trans hi.symm)))
    have two : (e u).val ≠ t.length+1 := fun z => hv (e.injective (Fin.ext (z.trans hk.symm)))
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
    simp only [List.getElem?_cons, ite_eq_right (show (e u).val - t.length ≠ 0 by omega),
      ite_eq_right (show (e u).val - t.length - 1 ≠ 0 by omega)]
  rw [wedge, eq, det_permute, Perm.sign_swap ne]
  simp [M,wedge]

end TreeSwitchZero.Residue.Forms
