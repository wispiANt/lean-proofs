module

public import DebSokal.OrderFour.Updates

/-!
# Reducing the unit-weight determinant

Cancel the earlier rows in three successive unit-weight updates. This leaves the product
vector and the three explicit vectors from the update formulas, with the determinant
unchanged.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S A o T)

set_option maxHeartbeats 1600000 in
lemma reduce_seed (f g h t : Vec) :
    det f (f+g) (f+(3:ℝ) • g+h) (f+(7:ℝ) • g+(6:ℝ) • h+t) = det f g h t := by
  have a : ∀ r s, det f (f+g) r s = det f g r s := by
    intro r s
    funext i j k l
    simp only [det,Three.det,Pi.add_apply];ring
  have b : ∀ s, det f g (f+(3:ℝ) • g+h) s = det f g h s := by
    intro s
    funext i j k l
    simp only [det,Three.det,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  rw [a,b]
  funext i j k l
  simp only [det,Three.det,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring

theorem seed_det (l : List ℝ) :
    let n := l.length
    let f := Three.seed l
    let g := f + T n f
    let h := g + T (n+1) g
    let t := h + T (n+2) h
    det f g h t =
    det (G l 0) (S (G l 0 + G l 1))
      (S (G l 0) + S (S (G l 0 + (3 : ℝ) • G l 1 + (2 : ℝ) • G l 2)))
      (((-2 : ℝ) • S (G l 0)) + S (S ((5 : ℝ) • G l 0 + (4 : ℝ) • G l 1)) +
        S (S (S (G l 0 + (7 : ℝ) • G l 1 + (12 : ℝ) • G l 2 + (6 : ℝ) • G l 3)))) := by
  dsimp only
  have e (f g h : Vec) : f + g + ((2:ℝ) • g + h) = f + (3:ℝ) • g + h := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have r (f g h t : Vec) :
      f + (3:ℝ) • g + h + ((4:ℝ) • g + (5:ℝ) • h + t) =
      f + (7:ℝ) • g + (6:ℝ) • h + t := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  rw [seed_eq,first_update,second_update,e,third_update,r,reduce_seed]
  rfl

end DebSokal.Four
