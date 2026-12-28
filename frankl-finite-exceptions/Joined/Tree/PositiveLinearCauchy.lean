module

public import Mathlib.Tactic

@[expose] public section

namespace WindowTree

/-- Cauchy–Schwarz for a positive linear average, including a
finite joint law with nonuniform fibres. -/
theorem positive_linear_average_cauchy {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hE : ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ E f) (f g : Ω → ℝ) :
    (E (fun x => f x*g x))^2 ≤ E (fun x => (f x)^2)*E (fun x => (g x)^2) := by
  let p := E (fun x => (f x)^2)
  let q := E (fun x => (g x)^2)
  let r := E (fun x => f x*g x)
  have hq : 0 ≤ q := hE _ fun _ => sq_nonneg _
  have hp : 0 ≤ p := hE _ fun _ => sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ p-2*t*r+t^2*q := by
    have h := hE (fun x => (f x-t*g x)^2) (fun _ => sq_nonneg _)
    have hpoly : (fun x => (f x-t*g x)^2) =
        (fun x => (f x)^2) - (2*t) • (fun x => f x*g x) + t^2 • (fun x => (g x)^2) := by
      funext x
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hpoly,map_add,map_sub,map_smul,map_smul] at h
    exact h
  change r^2 ≤ p*q
  rcases eq_or_lt_of_le hq with he | hq
  · have hr : r = 0 := by
      by_contra hr
      have h := hquad ((p+1)/(2*r))
      have ht : 2*((p+1)/(2*r))*r = p+1 := by field_simp
      rw [ht,← he,mul_zero,add_zero] at h
      linarith
    rw [hr,← he,zero_pow (by decide : 2 ≠ 0),mul_zero]
  · have h := hquad (r/q)
    have he : p-2*(r/q)*r+(r/q)^2*q = (p*q-r^2)/q := by
      field_simp
      ring
    rw [he,le_div_iff₀ hq,zero_mul] at h
    linarith

end WindowTree
