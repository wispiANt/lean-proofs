module
public import FourHoles.Sharp.Island
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
noncomputable section

def LinearMix (f : Point → ℝ) := ∀ (x y : Point) (a b : ℝ), a+b = 1 →
    f (a • x + b • y) = a*f x + b*f y

/-- Homogeneous coordinates in an affine chart on the positive domain. -/
structure Chart where
  w : Point → ℝ
  num : Point → Fin 2 → ℝ
  wl : LinearMix w
  nl : ∀ i, LinearMix (fun x => num x i)

namespace Chart
variable (c : Chart) {x y : Point} {A : Set Point}
def map (x : Point) : Point := fun i => c.num x i / c.w x
def domain : Set Point := {p | 0 < c.w p}

theorem convex : Convex ℝ c.domain := by
  intro p hp q hq a b ha hb sum
  change 0 < c.w _
  rw [c.wl p q a b sum]
  rcases ha.eq_or_lt with rfl|h
  · simp only [zero_mul,zero_add]
    exact mul_pos (by linarith) hq
  exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg hb (le_of_lt hq))

theorem mapMix (hx : x ∈ c.domain) (hy : y ∈ c.domain)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    c.map (a • x + b • y) =
    (a*c.w x / c.w (a • x + b • y)) • c.map x +
    (b*c.w y / c.w (a • x + b • y)) • c.map y := by
  have hp : 0 < c.w (a • x + b • y) := c.convex hx hy ha hb s
  change 0 < c.w x at hx
  change 0 < c.w y at hy
  funext i
  simp only [map,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show c.num (a • x + b • y) i = a*c.num x i+b*c.num y i from c.nl i x y a b s]
  field_simp

theorem imageConvex (sub : A ⊆ c.domain) (h : Convex ℝ A) : Convex ℝ (c.map '' A) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb s
  have u : 0 < c.w p := sub hp
  have v : 0 < c.w q := sub hq
  let t := a*c.w q + b*c.w p
  have tpos : 0 < t := by
    rcases ha.eq_or_lt with e|e
    · unfold t
      rw [←e,zero_mul,zero_add]
      exact mul_pos (by linarith) u
    exact add_pos_of_pos_of_nonneg (mul_pos e v) (mul_nonneg hb u.le)
  let r := a*c.w q/t
  let z := b*c.w p/t
  have hr : 0 ≤ r := div_nonneg (mul_nonneg ha v.le) tpos.le
  have hz : 0 ≤ z := div_nonneg (mul_nonneg hb u.le) tpos.le
  have sum : r+z = 1 := by
    unfold r z
    rw [←add_div,div_self tpos.ne']
  refine ⟨_,h hp hq hr hz sum,?_⟩
  have wt : c.w (r • p + z • q) = c.w p * c.w q / t := by
    rw [c.wl p q r z sum]
    unfold r z
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
    congr 1
    linear_combination c.w p * c.w q * s
  rw [c.mapMix (sub hp) (sub hq) hr hz sum,wt]
  have aeq : r*c.w p / (c.w p*c.w q/t) = a := by unfold r; field_simp
  have beq : z*c.w q / (c.w p*c.w q/t) = b := by unfold z; field_simp
  rw [aeq,beq]

theorem hull (sub : A ⊆ c.domain) :
    convexHull ℝ (c.map '' A) = c.map '' convexHull ℝ A := by
  have incl := convexHull_min sub c.convex
  apply Set.Subset.antisymm
  · exact convexHull_min (Set.image_mono (subset_convexHull ℝ A))
      (c.imageConvex incl (convex_convexHull ℝ A))
  · rintro _ ⟨p,hp,rfl⟩
    let D := c.domain ∩ c.map ⁻¹' convexHull ℝ (c.map '' A)
    have h : Convex ℝ D := by
      intro p hp q hq a b ha hb s
      have g : 0 < c.w (a • p + b • q) := c.convex hp.1 hq.1 ha hb s
      refine ⟨g,?_⟩
      change c.map (a • p + b • q) ∈ convexHull ℝ (c.map '' A)
      rw [c.mapMix hp.1 hq.1 ha hb s]
      exact convex_convexHull ℝ _ hp.2 hq.2
        (div_nonneg (mul_nonneg ha (le_of_lt hp.1)) g.le)
        (div_nonneg (mul_nonneg hb (le_of_lt hq.1)) g.le)
        (by rw [←add_div,← c.wl p q a b s,div_self g.ne'])
    have cover : A ⊆ D := fun x hx => ⟨sub hx,subset_convexHull ℝ _ ⟨x,hx,rfl⟩⟩
    exact (convexHull_min cover h hp).2
end Chart
end
end FourHoles.CornerGeometry
