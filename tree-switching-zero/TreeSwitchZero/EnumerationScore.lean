module

public import TreeSwitchZero.EnumerationDet

@[expose] public section


/-! The two polynomial values carried by a rooted tree are the full
characteristic polynomial and the principal cofactor at the root. -/
namespace TreeSwitchZero.Enumeration
open Matrix Shape Polynomial
open scoped Classical

def score {R : Type} [CommRing R] (x : R) : Shape → R × R
  | tip => (x,1)
  | fork a b =>
    let s := score x a
    let t := score x b
    (s.1 * t.1 - s.2 * t.2, s.1 * t.2)

theorem score_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (t : Shape) :
    (f (score x t).1, f (score x t).2) = score (f x) t := by
  induction t with
  | tip => simp [score]
  | fork a b ia ib =>
    rw [score,score,← ia,← ib]
    simp

noncomputable def cm (m : Model) : Matrix m.Node m.Node ℝ[X] := charmatrix (matrix m)

theorem cm_join (a b : Model) :
    cm (join a b) = linked (cm a) (cm b) a.root b.root := by
  ext i j : 1
  simp only [cm,charmatrix_apply, diagonal_apply, matrix, Matrix.of_apply]
  cases i <;> cases j <;> simp [join,linked,single_apply,eq_comm,and_comm]
  all_goals split_ifs <;> simp_all
  all_goals grind

noncomputable section

theorem score_det (t : Shape) :
    (det (cm (model t)),det (pin (cm (model t)) (model t).root)) =
      score (X : ℝ[X]) t := by
  induction t with
  | tip =>
    have : Subsingleton (model tip).Node := inferInstanceAs (Subsingleton Unit)
    rw [det_eq_elem_of_subsingleton _ (model tip).root,
      det_eq_elem_of_subsingleton _ (model tip).root,pin,updateRow_self,cm,
      charmatrix_apply_eq]
    simp [matrix,model,score]
    rfl
  | fork a b ia ib =>
    rw [model,cm_join]
    rw [score,← ia,← ib]
    dsimp only [join]
    rw [show (fun x y : (join (model a) (model b)).Node => Classical.propDecidable (x = y)) =
      (inferInstanceAs (DecidableEq ((model a).Node ⊕ (model b).Node))) from
        Subsingleton.elim _ _]
    exact Prod.ext (det_linked _ _ _ _) (pin_linked _ _ _ _)

end

theorem score_charpoly (t : Shape) :
    (matrix (model t)).charpoly = (score (X : ℝ[X]) t).1 :=
  congrArg Prod.fst (score_det t)

end TreeSwitchZero.Enumeration
