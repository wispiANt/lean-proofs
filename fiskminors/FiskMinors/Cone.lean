module
public import FiskMinors.Defs
public import PaperLib.Analysis.Interlacing.Wagner
@[expose] public noncomputable section
open Polynomial
namespace Fisk

def Away (p : P) := ∀ t : ℂ, 0 < t.re → val p (t^2) ≠ 0
def Cert (p q : P) := ∀ t : ℂ, 0 < t.re → 0 < (t * val p (t^2) / val q (t^2)).re

theorem re_ne {t : ℂ} (h : 0 < t.re) : t ≠ 0 := by
  intro ht
  simp [ht] at h

theorem inv_right {t : ℂ} (h : 0 < t.re) : 0 < t⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.mpr (re_ne h))

theorem Away.roots {p : P} (ha : Away p) {z : ℂ} (hz : val p z = 0) :
    z.im = 0 ∧ z.re ≤ 0 := by
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  have h : t.re = 0 := by
    rcases lt_trichotomy t.re 0 with hn|he|hp
    · exact False.elim (ha (-t) (by simpa using hn) (by rwa [neg_sq]))
    · exact he
    · exact False.elim (ha t hp hz)
  simp [sq, h, mul_self_nonneg]

theorem Away.upper {p : P} (ha : Away p) (z : ℂ) (hz : 0 < z.im) : val p z ≠ 0 :=
  fun he => hz.ne' (ha.roots he).1

theorem Away.splits {p : P} (ha : Away p) : p.Splits := by
  apply splits_of_aeval_complex_ne_zero
  · intro e
    exact ha 1 (by simp) (by simp [e, val])
  exact ha.upper

theorem real_val (p : P) (r : ℝ) : val p r = ↑(p.eval r) :=
  eval₂_at_apply Complex.ofRealHom r

theorem Away.nonpos {p : P} (ha : Away p) (hl : 0 < p.leadingCoeff) :
    p.IsNonposRealRooted := by
  refine ⟨⟨ha.splits, hl⟩, fun r hr => ?_⟩
  have he : val p r = 0 := by rw [real_val, (mem_roots'.mp hr).2, Complex.ofReal_zero]
  exact (ha.roots he).2

theorem Cert.cone {p q : P} (h : Cert p q) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Away ((C a * X + C b) * p + q) := by
  intro t ht he
  have h₁ := inv_right (h t ht)
  have h₂ := inv_right ht
  have ht0 := re_ne ht
  have hp : val p (t^2) ≠ 0 := by
    intro e
    simpa [e] using h t ht
  have hq : val q (t^2) ≠ 0 := by
    intro e
    simpa [e] using h t ht
  simp only [val, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, Complex.ofRealHom_eq_coe] at he
  change ((a : ℂ) * t^2 + b) * val p (t^2) + val q (t^2) = 0 at he
  have eq : (t * val p (t^2) / val q (t^2))⁻¹ + a*t + b*t⁻¹ = 0 := by
    rw [inv_div]
    field_simp
    linear_combination he
  have hi := congrArg Complex.re eq
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hi
  linarith [mul_nonneg ha ht.le, mul_nonneg hb h₂.le]

theorem Cert.interlace {p q : P} (h : Cert p q)
    (hp : p.IsNonposRealRooted) (hq : q.IsNonposRealRooted) : p.BrandenInterlaces q :=
  brandenInterlaces_of_splits_linear_mul_add hp hq fun a b ha hb => (h.cone a b ha hb).splits
end Fisk
