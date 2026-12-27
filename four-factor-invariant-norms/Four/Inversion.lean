module

public import Four.Characters

@[expose] public section

open Finset
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n]
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

namespace Cyclic
variable (p : Cyclic n)
def wave (a x : Triple n) : ℂ :=
  p.w a.1 x.1 * p.w a.2.1 x.2.1 * p.w a.2.2 x.2.2

lemma orthogonal (x y : Triple n) :
    ∑ a, p.wave a x * star (p.wave a y) = if x = y then (n : ℂ)^3 else 0 := by
  have h (a : Triple n) : p.wave a x * star (p.wave a y) =
      (p.w a.1 x.1 * star (p.w a.1 y.1)) *
      (p.w a.2.1 x.2.1 * star (p.w a.2.1 y.2.1)) *
      (p.w a.2.2 x.2.2 * star (p.w a.2.2 y.2.2)) := by
    simp only [wave,star_mul]
    ring
  simp only [h,Fintype.sum_prod_type,← mul_sum,← sum_mul,p.ortho]
  simp only [Prod.ext_iff]
  split_ifs <;> first | ring1 | grind

def coeff (f : Triple n → ℂ) (a : Triple n) :=
  (n : ℂ)⁻¹ ^ 3 * ∑ y, f y * star (p.wave a y)

theorem inverse (f : Triple n → ℂ) (x : Triple n) :
    ∑ a, p.coeff f a * p.wave a x = f x := by
  have e (a : Triple n) : p.coeff f a * p.wave a x =
      (n : ℂ)⁻¹ ^ 3 * ∑ y, f y * (p.wave a x * star (p.wave a y)) := by
    rw [coeff,mul_assoc,sum_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp only [e,← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum,p.orthogonal,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

end Cyclic
end
end UI4
