module

public import CrossUniform.Mixture
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset
namespace CrossUniform.Orders
variable {ι : Type} {s : Finset ι} {m : ℕ} {q : ℕ → ℚ}

/-- A signed sum measures the slack in one test comparison. -/
def slack (s : Finset ι) (z f : ι → ℚ) (p : ℚ) :=
  ∑ i ∈ s, z i * (p - f i)

theorem blend_slack (s : Finset ι) (W : ι → ℕ → ℚ) (f : ι → ℚ) (p : ℚ)
    (m : ℕ) (q : ℕ → ℚ) :
    slack s (fun i => blend q (W i) m) f p =
      blend q (fun b => slack s (fun i => W i b) f p) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slack,blend_const]
  | @insert a s ha ih =>
    have he : (fun b => slack (insert a s) (fun i => W i b) f p) =
        fun b => (p-f a)*W a b + 1 * slack s (fun i => W i b) f p := by
      funext b
      simp [slack,ha,mul_comm]
    rw [he,blend_linear,← ih]
    simp [slack,ha,mul_comm]

/-- The same cutoff distribution works for every test f. -/
theorem mixture_bound (h0 : q 0 = 1) (hm : 0 ≤ q m)
    (hd : ∀ i < m, q (i+1) ≤ q i)
    (W : ι → ℕ → ℚ) (f : ι → ℚ) (p : ℚ)
    (child : ∀ b ≤ m, 0 ≤ slack s (fun i => W i b) f p) :
    0 ≤ slack s (fun i => blend q (W i) m) f p := by
  rw [blend_slack]
  exact (mul_nonneg hm (child m le_rfl)).trans (blend_pos_bound _ _ _ h0 hd child)

/-- Split the weighted numerator using the early-slot mass E.
The child inequalities use the same total slot mass Z. -/
theorem split_bound (s : Finset ι) (Z E f g : ι → ℚ) (p r c : ℚ)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (early : ∀ i ∈ s, E i ≤ c*Z i) (shift : ∀ i ∈ s, g i ≤ f i)
    (hf : 0 ≤ slack s Z f p) (hg : 0 ≤ slack s Z g r) :
    let lhs := ∑ i ∈ s, (E i * f i + (Z i-E i)*g i)
    let rhs := ∑ i ∈ s, Z i * (c*p + (1-c)*r)
    lhs ≤ rhs ∧ (lhs = rhs → (∀ i ∈ s, g i < f i → E i = c*Z i) ∧
      c*slack s Z f p = 0 ∧ (1-c)*slack s Z g r = 0) := by
  have aux : (∑ i ∈ s, ((c*Z i-E i)*(f i-g i))) =
      (∑ i ∈ s, Z i * (c*p + (1-c)*r)) -
      (∑ i ∈ s, (E i * f i + (Z i-E i)*g i)) -
      c*slack s Z f p - (1-c)*slack s Z g r := by
    unfold slack
    classical
    clear early shift hf hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      rw [ih]
      ring
  have hn := sum_nonneg (s := s) (fun i hi =>
    mul_nonneg (sub_nonneg.mpr (early i hi)) (sub_nonneg.mpr (shift i hi)))
  have hp := mul_nonneg hc hf
  have hq := mul_nonneg (sub_nonneg.mpr hc') hg
  dsimp only
  constructor
  · linarith only [aux,hn,hp,hq]
  intro eq
  refine ⟨?_,by linarith only [aux,hn,hp,hq,eq],by linarith only [aux,hn,hp,hq,eq]⟩
  intro i hi hlt
  have hle := single_le_sum (f := fun j => (c*Z j-E j)*(f j-g j))
    (fun j hj => mul_nonneg (sub_nonneg.mpr (early j hj)) (sub_nonneg.mpr (shift j hj))) hi
  by_contra he
  have hpos := mul_pos (sub_pos.mpr ((early i hi).lt_of_ne he)) (sub_pos.mpr hlt)
  linarith only [hpos,hle,aux,eq,hp,hq]

end CrossUniform.Orders
