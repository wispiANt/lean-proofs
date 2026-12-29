module

public import Myers.Failure
public import Myers.SamplingScore

@[expose] public section

namespace Myers.Sampling
open Finset
variable {n : ℕ} (π : Equiv.Perm (Fin n))

def poly (c : Moments) (p r t m b : ℚ) : ℚ :=
  c.k0+c.P*p+c.PP*p^2+c.PPP*p^3+c.R*r+c.T*t+c.PR*r*p+c.PT*t*p+c.M*m+c.B*b

theorem scaled (c : Moments) (hn : 0 < n) (p r t a b : ℤ) :
    (n:ℚ)^6 * poly c (p/n^2) (r/n^3) (t/n^3) ((a+b : ℚ)/n^4) (b/n^4) =
      c.total n p r t a b := by
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  unfold poly Moments.total
  push_cast
  field_simp

theorem normalized (c : Row) (hn : 0 < n)
    (h : 0 ≤ ∑ v, scalarAt c (colour π) v) :
    0 ≤ poly c.scalar (Three.P π) (Three.R π) (Three.T π) (Three.D π + 1/27) (Three.B π) := by
  unfold scalarAt at h
  rw [sum_eval, Fintype.card_fin] at h
  unfold Three.D Three.P Three.R Three.T Three.B
  rw [sub_add_cancel]
  apply nonneg_of_mul_nonneg_right _ (show 0 < (n:ℚ)^6 by positivity)
  rw [scaled _ hn]
  exact_mod_cast h

theorem p_le_one (hn : 0 < n) : Three.P π ≤ 1 := by
  have h : pairSum (colour π) ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1:ℤ) := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    unfold edge; split <;> norm_num
  simp at h
  unfold Three.P
  apply (div_le_iff₀ (by positivity : (0:ℚ)<n^2)).mpr
  rw [one_mul,sq]
  exact_mod_cast h
end Myers.Sampling

namespace Myers.Three
open Sampling

def Pass (c : Row) (low high : ℚ) : Prop :=
  ∀ {n : ℕ} (π : Equiv.Perm (Fin n)), 0 < n → low ≤ P π → P π ≤ high →
    0 ≤ ∑ v, scalarAt c (colour π) v

theorem extras {p low high : ℚ} (hp : p ≤ 1) (hl : low ≤ p) (hh : p ≤ high) (h0 : 0 ≤ low) :
    0 ≤ (high-p)*(p-1/3)^2 ∧ 0 ≤ (p-low)*(p-1/3)^2 ∧
    0 ≤ (p-low)*(high-p)*p ∧ 0 ≤ (p-low)*(high-p)*(1-p) := by
  have h1 := sub_nonneg.mpr hl
  have h2 := sub_nonneg.mpr hh
  have h3 := sub_nonneg.mpr hp
  have := h0.trans hl
  exact ⟨mul_nonneg h2 (sq_nonneg _), mul_nonneg h1 (sq_nonneg _),
    mul_nonneg (mul_nonneg h1 h2) this, mul_nonneg (mul_nonneg h1 h2) h3⟩
end Myers.Three
