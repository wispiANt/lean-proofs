module

public import TreeSwitchZero.ShapeCover

@[expose] public section


/-! The determinant of a tree join. Expand in just one row. When
the joining edge is used, exchanging the two root rows gives another
block triangular matrix, with both root rows replaced by unit vectors. -/
namespace TreeSwitchZero.Enumeration
open Matrix Sum Equiv
variable {R U V : Type} [CommRing R]
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def pin (A : Matrix U U R) (i : U) : Matrix U U R :=
  A.updateRow i (fun j => if j = i then 1 else 0)

def linked (A : Matrix U U R) (B : Matrix V V R) (i : U) (j : V) : Matrix (U ⊕ V) (U ⊕ V) R :=
  fromBlocks A (single i j (-1)) (single j i (-1)) B

theorem pin_linked (A : Matrix U U R) (B : Matrix V V R) (i : U) (j : V) :
    det (pin (linked A B i j) (.inr j)) = A.det * (pin B j).det := by
  have eq : pin (linked A B i j) (.inr j) =
      fromBlocks A (single i j (-1)) 0 (pin B j) := by
    ext x y
    cases x <;> cases y <;> simp [pin, linked, updateRow_apply, single_apply, eq_comm]
    grind
  rw [eq,det_fromBlocks_zero₂₁]

theorem det_linked (A : Matrix U U R) (B : Matrix V V R) (i : U) (j : V) :
    det (linked A B i j) = A.det * B.det - (pin A i).det * (pin B j).det := by
  let M := linked A B i j
  let L := fromBlocks A (0 : Matrix U V R) (single j i (-1)) B
  let e : U ⊕ V → R := fun x => if x = .inr j then 1 else 0
  have eq : M = M.updateRow (.inl i) (L (.inl i) + (-1 : R) • e) := by
    ext x y
    cases x <;> cases y <;> simp [M, L, linked, e, updateRow_apply, single_apply, eq_comm]
    all_goals grind
  have lo : M.updateRow (.inl i) (L (.inl i)) = L := by
    ext x y
    cases x <;> cases y <;> simp [M, L, linked, updateRow_apply, single_apply, eq_comm]
    all_goals grind
  let N := M.updateRow (.inl i) e
  let D := A.updateRow i ((-1 : R) • (fun x => if x = i then (1 : R) else 0))
  let C := (0 : Matrix U V R).updateRow i (B j)
  have up : N.submatrix (swap (.inl i) (.inr j)) id = fromBlocks D C 0 (pin B j) := by
    ext x y
    cases x with
    | inl x =>
      by_cases h : x = i
      · subst x
        cases y <;> simp [N,M,D,C,pin,e,linked,updateRow_apply,single_apply,eq_comm]
        grind
      · rw [submatrix_apply, swap_apply_of_ne_of_ne (by simp [h]) (by simp)]
        cases y <;> simp [N,M,D,C,pin,e,linked,updateRow_apply,h,Ne.symm h]
    | inr x =>
      by_cases h : x = j
      · subst x
        cases y <;> simp [N,M,D,C,pin,e,linked,updateRow_apply,eq_comm]
      · rw [submatrix_apply, swap_apply_of_ne_of_ne (by simp) (by simp [h])]
        cases y <;> simp [N,M,D,C,pin,e,linked,updateRow_apply,h,Ne.symm h]
  have hN := congrArg Matrix.det up
  rw [det_permute, Equiv.Perm.sign_swap (by simp),det_fromBlocks_zero₂₁,
    show D.det = (-1 : R) * (pin A i).det from det_updateRow_smul _ _ _ _] at hN
  have nd : N.det = (pin A i).det * (pin B j).det := by simpa using hN
  change M.det = _
  rw [eq,det_updateRow_add,lo,det_updateRow_smul, show L.det = A.det * B.det from
    det_fromBlocks_zero₁₂ _ _ _,nd]
  ring

end TreeSwitchZero.Enumeration
