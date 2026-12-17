module
public import FiskMinors.Polar
public import FiskMinors.Shift

@[expose] public noncomputable section
open Polynomial Complex
namespace Fisk

def factors (t : ℂ) (s : Multiset ℝ) : ℂ[X] :=
  (s.map fun a : ℝ => C ((a:ℂ)^2+t^2) + C ((a:ℂ)*t)*X).prod

theorem factors_cons (t : ℂ) (a : ℝ) (s : Multiset ℝ) :
    factors t (a ::ₘ s) = (C ((a:ℂ)^2+t^2) + C ((a:ℂ)*t)*X) * factors t s := by
  simp [factors]

private theorem affine_ratio (ℓ : ℂ[X] →ₗ[ℂ] ℂ) (P : ℂ[X]) (hP : ℓ P ≠ 0)
    (h : ∀ y : ℂ, 0 < y.re → ℓ ((X + C y)*P) ≠ 0) :
    0 ≤ (ℓ (X*P) / ℓ P).re := by
  by_contra! hn
  apply h (-(ℓ (X*P) / ℓ P)) (by simpa)
  rw [add_mul, C_mul', map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hP]
  exact add_neg_cancel _

private theorem factor_pos (ℓ : ℂ[X] →ₗ[ℂ] ℂ) (P : ℂ[X]) (hP : ℓ P ≠ 0)
    (h : ∀ y : ℂ, 0 < y.re → ℓ ((X + C y)*P) ≠ 0)
    (a : ℝ) (ha : 0 ≤ a) (t : ℂ) (ht : 0 < t.re) :
    0 < (ℓ ((C ((a:ℂ)^2+t^2) + C ((a:ℂ)*t)*X) * P) / (t * ℓ P)).re := by
  have ht' : t ≠ 0 := by intro e; simp [e] at ht
  have he : ℓ ((C ((a:ℂ)^2+t^2) + C ((a:ℂ)*t)*X) * P) / (t * ℓ P) =
      (↑(a^2 : ℝ):ℂ)*t⁻¹ + t + a*(ℓ (X*P)/ℓ P) := by
    rw [add_mul, mul_assoc _ X P, C_mul', C_mul', map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, ofReal_pow]
    field_simp
  rw [he, add_re, add_re, mul_re, mul_re, ofReal_re, ofReal_re, ofReal_im, ofReal_im,
    zero_mul, zero_mul, sub_zero, sub_zero, inv_re]
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg a) (div_nonneg ht.le (normSq_nonneg t))) ht)
    (mul_nonneg ha (affine_ratio ℓ P hP h))

variable (ℓ : ℂ[X] →ₗ[ℂ] ℂ) (N : ℕ)
  (h : ∀ n ≤ N, ∀ y : ℂ, 0 < y.re → ℓ ((X+C y)^n) ≠ 0)
  (t : ℂ) (ht : 0 < t.re)

include h ht in
private theorem factors_mixed (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 ≤ a)
    (v : Multiset ℂ) (hv : ∀ y ∈ v, 0 < y.re) (hn : s.card + v.card ≤ N) :
    ℓ (factors t s * (v.map fun y => X+C y).prod) ≠ 0 := by
  induction s using Multiset.induction_on generalizing v with
  | empty =>
    simp only [Multiset.card_zero, zero_add] at hn
    simpa [factors] using polar ℓ _ (h _ hn) v rfl hv
  | cons a s ih =>
    rw [Multiset.card_cons] at hn
    have hs' : ∀ x ∈ s, 0 ≤ x := fun x hx => hs x (by simp [hx])
    have hP := ih hs' v hv (by omega)
    have hvar (y : ℂ) (hy : 0 < y.re) :
        ℓ ((X+C y) * (factors t s * (v.map fun z => X+C z).prod)) ≠ 0 := by
      rw [mul_left_comm]
      simpa only [Multiset.map_cons, Multiset.prod_cons] using
        ih hs' (y ::ₘ v) (by simp [hy]; exact hv) (by rw [Multiset.card_cons]; omega)
    have hpos := factor_pos ℓ _ hP hvar a (hs a (by simp)) t ht
    rw [factors_cons, mul_assoc]
    intro hz
    rw [hz] at hpos; simp at hpos

include h ht in
theorem factors_ne_zero (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 ≤ a) (hn : s.card ≤ N) :
    ℓ (factors t s) ≠ 0 := by
  simpa using factors_mixed ℓ N h t ht s hs 0 (by simp) (by simpa)

include h ht in
theorem factors_ratio (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 ≤ a) (hn : s.card < N)
    (a : ℝ) (ha : 0 ≤ a) :
    0 < (t * ℓ (factors t s) / ℓ (factors t (a ::ₘ s))).re := by
  have hP := factors_ne_zero ℓ N h t ht s hs hn.le
  have hvar (y : ℂ) (hy : 0 < y.re) : ℓ ((X+C y)*factors t s) ≠ 0 := by
    rw [mul_comm]
    simpa using factors_mixed ℓ N h t ht s hs {y} (by simp [hy]) (by simp; omega)
  have hp := factor_pos ℓ _ hP hvar a ha t ht
  rw [factors_cons, ← inv_div, inv_re]
  exact div_pos hp (normSq_pos.mpr (by intro hz; rw [hz] at hp; simp at hp))

end Fisk
