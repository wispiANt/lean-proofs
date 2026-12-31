module
public import AsymmetricCovering.ThinCoins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Marginals for the two-stage thinning. Both ratios are interpreted
as zero at a zero denominator, in which case the desired mass is zero. -/
@[expose] public section
namespace AsymmetricCovering.Thin
open Finset
open scoped Classical
noncomputable section

variable {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]

def joint (w : Ω → ℝ) (p q : ℝ) (z : Ω × Coins A) := w z.1 * weight p q z.2

def permit (V : Ω → Set A) (z : Ω × Coins A) := allow (V z.1) z.2
def forbid (V : Ω → Set A) (z : Ω × Coins A) := exclude (V z.1) z.2

structure Law (V : Ω → Set A) (m : Ω × Coins A → ℝ) (τ β : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ m z
  total : ∑ z, m z = 1
  p_mass : ∀ a, (∑ z, if a ∈ permit V z then m z else 0) = τ
  b_mass : ∀ a, (∑ z, if a ∈ forbid V z then m z else 0) = β

theorem ratio {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    x/y ∈ Set.Icc (0:ℝ) 1 ∧ y * (x/y) = x := by
  rcases (hx.trans hy).eq_or_lt with hz|hz
  · have : x = 0 := by linarith
    simp [this,Set.mem_Icc]
  exact ⟨⟨div_nonneg hx hz.le,(div_le_one hz).mpr hy⟩,mul_div_cancel₀ _ hz.ne'⟩

theorem make_law (w : Ω → ℝ) (V : Ω → Set A) (α τ β : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hv : ∀ a, (∑ x, if a ∈ V x then w x else 0) = α)
    (ht : 0 ≤ τ) (ha : τ ≤ α) (hb : 0 ≤ β) (h : β ≤ 1-τ) :
    Law V (joint w (τ/α) (β/(1-τ))) τ β := by
  obtain ⟨hp,hp'⟩ := ratio ht ha
  obtain ⟨hq,hq'⟩ := ratio hb h
  let p := τ/α
  let q := β/(1-τ)
  have e (a : A) : (∑ x, w x * (if a ∈ V x then p else 0)) = τ := by
    calc
      _ = (∑ x, if a ∈ V x then w x else 0) * p := by
        simp only [sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      _ = _ := by rw [hv]; exact hp'
  constructor
  · exact fun z => mul_nonneg (hw z.1) (weight_nonneg hp hq z.2)
  · simp only [joint,Fintype.sum_prod_type,← mul_sum,weight_total,mul_one,hs]
  · intro a
    rw [Fintype.sum_prod_type]
    apply Eq.trans _ (e a)
    apply sum_congr rfl
    intro x _
    rw [← allow_mass p q a (V x),mul_sum]
    exact sum_congr rfl fun z _ => by simp only [permit,joint,mul_ite,mul_zero,p,q]; congr 1
  · intro a
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x, w x * ((1 - if a ∈ V x then p else 0) * q) := by
        apply sum_congr rfl
        intro x _
        rw [← exclude_mass p q a (V x),mul_sum]
        exact sum_congr rfl fun z _ => by simp only [forbid,joint,mul_ite,mul_zero,p,q]; congr 1
      _ = β := by
        simp only [← mul_assoc,mul_sub,mul_one]
        rw [← sum_mul,sum_sub_distrib,hs,e]
        exact hq'

end
end AsymmetricCovering.Thin
