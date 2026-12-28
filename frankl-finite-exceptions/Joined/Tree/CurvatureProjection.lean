module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

variable {Ω A : Type*}

/-- Orthogonality to every function of an observation, on a finite law. -/
private theorem zero_fibre_pairing [DecidableEq A]
    (S : Finset Ω) (w F : Ω → ℝ) (obs : Ω → A) (G : A → ℝ)
    (hF : ∀ a ∈ S.image obs, (∑ x ∈ S.filter (fun x => obs x = a), w x*F x) = 0) :
    (∑ x ∈ S, w x * F x * G (obs x)) = 0 := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image obs)
    (fun x hx => mem_image_of_mem obs hx) (f := fun x => w x*F x*G (obs x))]
  apply sum_eq_zero
  intro a ha
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), ← sum_mul, hF a ha, zero_mul]

/-- Drop functions of the union in the curvature projection. Subtract
the conditional mean of the two test values before pairing with the
trial error. Because the bracket averages to zero on every union,
the aggregate cutoff and the sum of the linear terms both disappear. -/
theorem curvature_union_projection [DecidableEq A]
    (S : Finset Ω) (w X Y B z₁ z₂ g₁ g₂ : Ω → ℝ)
    (union : Ω → A) (J B₀ Z₀ : A → ℝ) (m : ℝ)
    (hB : ∀ x ∈ S, B x = B₀ (union x))
    (hZ : ∀ x ∈ S, z₁ x + z₂ x = Z₀ (union x))
    (hJ : ∀ a ∈ S.image union,
      (∑ x ∈ S.filter (fun x => union x = a), w x * (g₁ x + g₂ x - J a)) = 0) :
    (∑ x ∈ S, w x * (X x + Y x - B x) * (g₁ x + g₂ x - J (union x))) =
      ∑ x ∈ S, w x * ((X x-m-z₁ x)+(Y x-m-z₂ x)) * (g₁ x + g₂ x - J (union x)) := by
  let F x := g₁ x + g₂ x - J (union x)
  let G a := 2*m + Z₀ a - B₀ a
  have hz := zero_fibre_pairing S w F union G (fun a ha => by
    refine (sum_congr rfl (fun x hx => ?_)).trans (hJ a ha)
    exact congrArg (fun b => w x * (g₁ x+g₂ x-J b)) (mem_filter.mp hx).2)
  have hpoint (x : Ω) (hx : x ∈ S) :
      w x*(X x+Y x-B x)*F x =
        w x*((X x-m-z₁ x)+(Y x-m-z₂ x))*F x + w x*F x*G (union x) := by
    dsimp [G]
    rw [hB x hx, ← hZ x hx]
    ring
  change (∑ x ∈ S, w x*(X x+Y x-B x)*F x) = _
  rw [sum_congr rfl hpoint, sum_add_distrib, hz, add_zero]

/-- Replace two factors of a finite projected error in L², using the
same residual norm against both. This is the quantitative step from
the exact conditional means to the Gaussian operators in (24.7). -/
theorem curvature_projected_approximation
    (S : Finset Ω) (w R F F' G G' : Ω → ℝ) (VR VF VG ε : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hR : (∑ x ∈ S, w x*(R x)^2) ≤ VR)
    (hF : (∑ x ∈ S, w x*(F x-F' x)^2) ≤ VF)
    (hG : (∑ x ∈ S, w x*(G x-G' x)^2) ≤ VG)
    (hε : |∑ x ∈ S, w x*R x*(F x-G x)| ≤ ε) :
    |∑ x ∈ S, w x*R x*(F' x-G' x)| ≤
      ε + Real.sqrt VR * (Real.sqrt VF + Real.sqrt VG) := by
  have cs (H : Ω → ℝ) (V : ℝ) (hV : (∑ x ∈ S, w x*(H x)^2) ≤ V) :
      |∑ x ∈ S, w x*R x*H x| ≤ Real.sqrt VR * Real.sqrt V := by
    let p x := Real.sqrt (w x)*R x
    let q x := Real.sqrt (w x)*H x
    have hmul (x : Ω) (hx : x ∈ S) : p x*q x = w x*R x*H x := by
      dsimp [p,q]
      rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw x hx)]
      ring
    have hp (x : Ω) (hx : x ∈ S) : p x^2 = w x*(R x)^2 := by
      dsimp [p]; rw [mul_pow, Real.sq_sqrt (hw x hx)]
    have hq (x : Ω) (hx : x ∈ S) : q x^2 = w x*(H x)^2 := by
      dsimp [q]; rw [mul_pow, Real.sq_sqrt (hw x hx)]
    have hs := sum_mul_sq_le_sq_mul_sq S p q
    rw [sum_congr rfl hmul, sum_congr rfl hp, sum_congr rfl hq] at hs
    have hG₀ := sum_nonneg (s := S) (fun x hx => mul_nonneg (hw x hx) (sq_nonneg (H x)))
    have hR₀ := sum_nonneg (s := S) (fun x hx => mul_nonneg (hw x hx) (sq_nonneg (R x)))
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (hR₀.trans hR), Real.sq_sqrt (hG₀.trans hV)]
    exact hs.trans (mul_le_mul hR hV hG₀ (hR₀.trans hR))
  have hsum :
      (∑ x ∈ S, w x*R x*(F' x-G' x)) =
        (∑ x ∈ S, w x*R x*(F x-G x)) +
          (∑ x ∈ S, w x*R x*(G x-G' x)) - (∑ x ∈ S, w x*R x*(F x-F' x)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl (fun x _ => by ring)
  rw [hsum]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [mul_add, add_assoc, add_comm (Real.sqrt VR * Real.sqrt VF)]
  exact add_le_add hε (add_le_add (cs (fun x => G x-G' x) VG hG) (cs (fun x => F x-F' x) VF hF))

end WindowTree
