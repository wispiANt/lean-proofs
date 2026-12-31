module
public import AsymmetricCovering.Lines
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AsymmetricCovering.Geometry
open Finset
noncomputable section

variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]


variable (F : Frame I A K) {a b g : A} {z : Space I K} {w : K}

theorem mark_repr (a b : A) (z : Space I K) (w : K) :
    mark F a b z w = z + ray F a (0 - (first z + offset F a b z w)) +
      ray F b (offset F a b z w) := by
  simp only [mark,foot,first_add,first_ray,ray_sub,ray_zero]
  abel

theorem mark_height (hab : a ≠ b) (z : Space I K) (w : K) :
    second (mark F a b z w) = w := by
  have hd := sub_ne_zero.mpr (F.inj.ne hab.symm)
  rw [mark,foot_second,height_translate,offset,mul_div_cancel₀ _ hd]
  ring

theorem plane_unique (hab : a ≠ b) {x y : K}
    (h1 : first (z + ray F a x + ray F b y) = 0)
    (h2 : second (z + ray F a x + ray F b y) = w) :
    z + ray F a x + ray F b y = mark F a b z w := by
  simp only [first_add,first_ray] at h1
  simp only [second_add,second_ray] at h2
  have hy : y = offset F a b z w := by
    rw [offset,eq_div_iff (sub_ne_zero.mpr (F.inj.ne hab.symm)),height]
    linear_combination -F.slope a * h1 + h2
  have hx : x = 0 - (first z + offset F a b z w) := by rw [← hy]; linear_combination h1
  rw [mark_repr,hx,hy]

theorem mark_symm (hab : a ≠ b) (z : Space I K) (w : K) :
    mark F a b z w = mark F b a z w := by
  have h := mark_repr F a b z w
  rw [add_right_comm] at h
  rw [h]
  apply plane_unique F hab.symm
  · rw [← h,mark,foot_first]
  · rw [← h,mark_height F hab]

theorem mark_along (hab : a ≠ b) (z : Space I K) (w x : K) :
    mark F a b (z + ray F a x) w = mark F a b z w := by
  have h := mark_repr F a b (z + ray F a x) w
  rw [add_assoc z,← ray_add] at h
  rw [h]
  apply plane_unique F hab
  · rw [← h,mark,foot_first]
  · rw [← h,mark_height F hab]

/- A nonzero third direction cannot lie in the plane. -/
omit [Fintype I] in
theorem plane_avoid (hab : F.row a ≠ F.row b) (hga : g ≠ a) (hgb : g ≠ b)
    {x y t : K} (h : ray F g t = ray F a x + ray F b y) : t = 0 := by
  have ht := congrFun h (F.row g)
  by_cases ha : F.row g = F.row a
  · simp [ray,ha,hab] at ht
    obtain ⟨hs,hv⟩ := ht
    by_contra hn
    apply hga
    apply F.inj
    exact mul_right_cancel₀ hn (by rwa [← hs] at hv)
  by_cases hb : F.row g = F.row b
  · simp [ray,hb,hab.symm] at ht
    obtain ⟨hs,hv⟩ := ht
    by_contra hn
    apply hgb
    apply F.inj
    exact mul_right_cancel₀ hn (by rwa [← hs] at hv)
  · simpa [ray,ha,hb] using congrArg Prod.fst ht

theorem mark_inj (hab : F.row a ≠ F.row b) (hga : g ≠ a) (hgb : g ≠ b)
    (z : Space I K) (w : K) :
    Function.Injective (fun t => mark F a b (z + ray F g t) w) := by
  intro t u he
  simp only [mark_repr] at he
  generalize offset F a b (z + ray F g t) w = yt at he
  generalize offset F a b (z + ray F g u) w = yu at he
  generalize 0 - (first (z + ray F g t) + yt) = xt at he
  generalize 0 - (first (z + ray F g u) + yu) = xu at he
  apply sub_eq_zero.mp
  apply plane_avoid F hab hga hgb (x := xu-xt) (y := yu-yt)
  rw [ray_sub,ray_sub,ray_sub]
  calc
    _ = (z + ray F g t + ray F a xt + ray F b yt) -
        (z + ray F g u + ray F a xt + ray F b yt) := by abel
    _ = _ := by rw [he]; abel
end
end AsymmetricCovering.Geometry
