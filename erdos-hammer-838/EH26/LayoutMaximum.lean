module

public import EH26.LayoutLaw

/-! First-order optimality over the simplex of covers. At mesh h choose a rational law within h² of the supremum and compare to its h-moves toward pure paths. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {X : Type} {xs : List X}

namespace Cover
variable (D : Cover xs)

theorem near_top (ys : List X) (t : Rat) (p : 0 < t) :
    ∃ q, D.Valid q ∧ ∀ r, D.Valid r →
      product ys (D.prob r) ≤ product ys (D.prob q) + t*t := by
  let S := fun v => ∃ r, D.Valid r ∧ rat (product ys (D.prob r)) = v
  obtain ⟨a,b,_⟩ := D.positive
  have top : R.Upper S (rat 1) := by
    rintro _ ⟨r,u,rfl⟩
    exact (not_congr (R.lt_rat 1 _)).mpr (Rat.not_lt.mpr
      (prod_unit ys _ (fun x _ => D.bounds u x)).2)
  obtain ⟨v,h,u⟩ := R.complete S ⟨_,a,b,rfl⟩ ⟨_,top⟩
  have pos : (0:R) < rat (t*t) := (R.lt_rat 0 _).mpr (Rat.mul_pos p p)
  apply Classical.byContradiction
  intro no
  have low : R.Upper S (v - rat (t*t)) := by
    rintro _ ⟨q,w,rfl⟩
    by_cases l : rat (product ys (D.prob q)) ≤ v - rat (t*t)
    · exact l
    apply False.elim
    apply no
    refine ⟨q,w,fun r m => Rat.not_lt.mp ?_⟩
    intro e
    have z := (R.lt_rat ..).mpr e
    rw [← R.add_rat] at z
    have := h _ ⟨r,m,rfl⟩
    grind
  have := u _ low
  grind

theorem maximum (ys : List X) (sub : ys ⊆ xs) :
    ∃ r, (∀ i ∈ D.ids, 0 ≤ r i) ∧ sumR D.ids r = 1 ∧
      (∀ x, 0 ≤ D.inclusion r x) ∧ (∀ x ∈ ys, D.inclusion r x ≠ 0) ∧
      ∀ j ∈ D.ids, sumR ys
        (fun x => rat (bit (x ∈ D.path j)) * (D.inclusion r x)⁻¹ - 1) ≤ 0 := by
  let q := fun n => (D.near_top ys _ (R.mesh_pos n)).choose
  have valid (n) : D.Valid (q n) := (D.near_top ys _ (R.mesh_pos n)).choose_spec.1
  obtain ⟨s,d,r,nn,one,lim⟩ := D.cluster q valid
  let t := fun n => R.mesh (s n)
  let f := fun n => D.prob (q (s n))
  let g := D.inclusion r
  have optimal (n) (a) (h : D.Valid a) :
      product ys (D.prob a) ≤ product ys (f n) + t n * t n :=
    (D.near_top ys _ (R.mesh_pos (s n))).choose_spec.2 a h
  have l : Approaches t 0 := mesh_zero d
  have b : Approaches (fun n => product ys (f n)) (big ys g) :=
    prod_limit (f:=f) (fun _ _ => lim _)
  have pos : 0 < big ys g := by
    obtain ⟨a,h,z⟩ := D.positive
    have p : (0:R) < rat (product ys (D.prob a)) :=
      (R.lt_rat 0 _).mpr (prod_positive ys _ (fun x hx => z x (sub hx)))
    have w := closed (Approaches.fixed _) (b.add (l.mul l)) (fun n => optimal n a h)
    grind
  have ne := factor_ne_zero ys g pos
  refine ⟨r,nn,one,fun x => closed (Approaches.fixed 0) (lim x)
    (fun _ => (D.bounds (valid _) x).1),ne,?_⟩
  intro j hj
  let y := fun x => bit (x ∈ D.path j)
  have small (n) : rate (t n) (f n) y ys ≤ t n := by
    have p : 0 < t n := R.mesh_pos _
    have u : t n ≤ 1 := by
      have := Rat.natCast_nonneg (a:=s n)
      have z : 0 < (s n:Rat)+1 := by grind
      apply Rat.le_of_mul_le_mul_right _ z
      unfold t R.mesh
      rw [Rat.div_mul_cancel (Rat.ne_of_gt z)]
      grind
    obtain ⟨a,h,e⟩ := D.toward (valid (s n)) hj _ (Rat.le_of_lt p) u
    have w := optimal n a h
    change D.prob a = move (t n) (f n) y at e
    rw [e] at w
    apply Rat.le_of_mul_le_mul_left _ p
    rw [← secant]
    grind
  have z := closed (rate_limit (xs:=ys) (f:=f) l (fun _ _ => lim _) ne y) l small
  change ¬ 0 < sumR ys (fun x => rat (y x) * (g x)⁻¹ - 1)
  exact fun p => z (R.mul_pos pos p)
end Cover

end EH26.Slack.Construction
