module

public import TreeSwitchZero.Rational

@[expose] public section


/-! Rational differential calculus in the coordinate basis dxᵢ/xᵢ.
The commutator of two logarithmic derivatives is a derivation. It kills
polynomials and therefore kills fractions. -/
namespace TreeSwitchZero.Residue
open MvPolynomial
noncomputable section
variable {V : Type} [DecidableEq V]

lemma log_add (i : V) (z u : RatFun V) :
    logDeriv i (z+u) = logDeriv i z + logDeriv i u := by
  obtain ⟨a,b,hb,ha⟩ := present z
  obtain ⟨p,q,hq,hp⟩ := present u
  have h₁ : inc (a*q) = z * inc (b*q) := by rw [map_mul, map_mul, ha, mul_assoc]
  have h₂ : inc (b*p) = u * inc (b*q) := by rw [map_mul, map_mul, hp]; ring
  apply mul_right_cancel₀ (inc_ne (mul_ne_zero hb hq))
  rw [rule i (z+u) (a*q+b*p) (b*q) (by rw [map_add, h₁, h₂, add_mul]),
    add_mul (logDeriv i z), rule i z _ _ h₁, rule i u _ _ h₂, D_add, map_add]
  ring

@[simp] lemma log_zero (i : V) : logDeriv i 0 = 0 := by
  have h := log_add i 0 0
  rw [zero_add] at h
  exact (add_left_cancel (show logDeriv i 0 + logDeriv i 0 = logDeriv i 0 + 0 by
    rw [← h, add_zero]))

def deriv (i : V) : RatFun V →+ RatFun V where
  toFun := logDeriv i
  map_zero' := log_zero i
  map_add' := log_add i

lemma log_inc (i : V) (p : Pol V) : logDeriv i (inc p) = inc (D i p) := by
  have hz : D i (1 : Pol V) = 0 := by
    have h := D_mul i (1 : Pol V) 1
    rw [one_mul, one_mul, mul_one] at h
    exact add_left_cancel (show D i (1 : Pol V) + D i 1 = D i 1 + 0 by rw [← h, add_zero])
  simpa [hz] using rule i (inc p) p 1 (by simp)

lemma log_comm (i j : V) (z : RatFun V) :
    logDeriv i (logDeriv j z) = logDeriv j (logDeriv i z) := by
  have poly (p : Pol V) : logDeriv i (logDeriv j (inc p)) =
      logDeriv j (logDeriv i (inc p)) := by
    simp only [log_inc]
    congr 1
    ext a
    simp only [coeff_D]
    ring
  obtain ⟨p,q,hq,he⟩ := present z
  have h := poly p
  rw [he, log_product, log_product i z (inc q)] at h
  simp only [log_add, log_product, poly q] at h
  apply mul_right_cancel₀ (inc_ne hq)
  linear_combination h

/-- The coefficient of d log h at dxᵢ/xᵢ. -/
def logarithm (h : RatFun V) (i : V) := logDeriv i h / h

theorem closed (h : RatFun V) (i j : V) :
    logDeriv i (logarithm h j) = logDeriv j (logarithm h i) := by
  by_cases hn : h = 0
  · simp [hn, logarithm]
  have e (k : V) : logarithm h k * h = logDeriv k h := div_mul_cancel₀ _ hn
  have eq := log_comm i j h
  rw [← e j, ← e i, log_product, log_product] at eq
  apply mul_right_cancel₀ hn
  unfold logarithm at eq ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (logDeriv j h)] at eq
  exact add_right_cancel eq

end
end TreeSwitchZero.Residue
