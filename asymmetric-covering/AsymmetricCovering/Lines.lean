module
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AsymmetricCovering.Geometry
open Finset
noncomputable section

variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]


/-- Row and slope data from (5.5). The geometry only needs distinct slopes. -/
structure Frame (I A K : Type) where
  row : A → I
  slope : A → K
  inj : Function.Injective slope

abbrev Space (I K : Type) := I → K × K

def first (z : Space I K) := ∑ i, (z i).1
def second (z : Space I K) := ∑ i, (z i).2

variable (F : Frame I A K)

def ray (a : A) (x : K) : Space I K :=
  fun i => if i = F.row a then (x, F.slope a * x) else (0,0)

def foot (a : A) (z : Space I K) := z - ray F a (first z)
def height (a : A) (z : Space I K) := second z - F.slope a * first z
def offset (a b : A) (z : Space I K) (w : K) :=
  (w - height F a z) / (F.slope b - F.slope a)
def mark (a b : A) (z : Space I K) (w : K) :=
  foot F a (z + ray F b (offset F a b z w))

omit [Fintype I] in
@[simp] theorem ray_zero (a : A) : ray F a 0 = 0 := by
  ext i <;> simp [ray]

omit [Fintype I] in
theorem ray_add (a : A) (x y : K) : ray F a (x+y) = ray F a x + ray F a y := by
  funext i
  by_cases h : i = F.row a <;> simp [ray,h,mul_add]

omit [Fintype I] in
theorem ray_sub (a : A) (x y : K) : ray F a (x-y) = ray F a x - ray F a y := by
  funext i
  by_cases h : i = F.row a <;> simp [ray,h,mul_sub]

@[simp] theorem first_ray (a : A) (x : K) : first (ray F a x) = x := by
  simp [first,ray,apply_ite]

@[simp] theorem second_ray (a : A) (x : K) : second (ray F a x) = F.slope a * x := by
  simp [second,ray,apply_ite]

omit [DecidableEq I] in
@[simp] theorem first_add (z y : Space I K) : first (z+y) = first z + first y := by
  simp [first,sum_add_distrib]

omit [DecidableEq I] in
@[simp] theorem second_add (z y : Space I K) : second (z+y) = second z + second y := by
  simp [second,sum_add_distrib]

omit [DecidableEq I] in
@[simp] theorem first_sub (z y : Space I K) : first (z-y) = first z - first y := by
  simp [first,sum_sub_distrib]

omit [DecidableEq I] in
@[simp] theorem second_sub (z y : Space I K) : second (z-y) = second z - second y := by
  simp [second,sum_sub_distrib]

@[simp] theorem foot_first (a : A) (z : Space I K) : first (foot F a z) = 0 := by
  simp [foot]

@[simp] theorem foot_second (a : A) (z : Space I K) : second (foot F a z) = height F a z := by
  simp [foot,height]

@[simp] theorem foot_translate (a : A) (z : Space I K) (x : K) :
    foot F a (z + ray F a x) = foot F a z := by
  simp only [foot, first_add, first_ray, ray_add]
  abel

theorem height_translate (a b : A) (z : Space I K) (x : K) :
    height F a (z + ray F b x) = height F a z + (F.slope b - F.slope a)*x := by
  simp only [height,first_add,first_ray,second_add,second_ray]
  ring

theorem height_inj {a b : A} (hab : a ≠ b) (z : Space I K) :
    Function.Injective (fun x => height F a (z + ray F b x)) := by
  intro x y h
  simp only [height_translate,add_right_inj] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr (F.inj.ne hab.symm)) h

theorem ray_inj (a : A) : Function.Injective (ray F a) := by
  intro x y h
  simpa using congrArg first h

theorem distinct_ray {a b : A} {x y : K} (hx : x ≠ 0)
    (he : ray F a x = ray F b y) : a = b := by
  have h : x = y := by simpa using congrArg first he
  subst y
  apply F.inj
  exact mul_right_cancel₀ hx (by simpa using congrArg second he)

theorem foot_eq (a : A) (z y : Space I K) :
    foot F a z = foot F a y ↔ z = y + ray F a (first z - first y) := by
  rw [ray_sub,foot,foot]
  constructor
  · intro h
    calc
      z = z - ray F a (first z) + ray F a (first z) := by abel
      _ = _ := by rw [h]; abel
  · intro h
    exact sub_eq_iff_eq_add.mpr (h.trans (by abel))

theorem meet {a b : A} (hab : a ≠ b) {z y : Space I K}
    (ha : foot F a z = foot F a y) (hb : foot F b z = foot F b y) : z = y := by
  have hu := (foot_eq F a z y).mp ha
  have hv := (foot_eq F b z y).mp hb
  by_cases hx : first z - first y = 0
  · simpa [hx] using hu
  exact (hab (distinct_ray F hx (add_left_cancel (hu.symm.trans hv)))).elim

end
end AsymmetricCovering.Geometry
