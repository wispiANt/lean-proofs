module

public import Mathlib.Algebra.BigOperators.Module
public import Joined.ClipSymmetricSum

@[expose] public section

/-! Prefix summation turns the uniform coupling error into a score
error for clipped monotone coefficients. -/

open Finset
open scoped RealInnerProductSpace

noncomputable section

namespace Diffuse

private theorem bridge_prefix_sum_by_parts (n : ℕ) (v f : ℕ → ℝ)
    (hf : ∑ i ∈ range n, f i = 0) :
    (∑ i ∈ range n, v i*f i) =
      ∑ y ∈ Ico 1 n, (v (y-1)-v y)*(∑ i ∈ range y, f i) := by
  have he := Finset.sum_range_by_parts v f n
  simp only [smul_eq_mul,hf,mul_zero,zero_sub,← sum_neg_distrib,← neg_mul,neg_sub] at he
  rw [he]
  apply sum_bij (fun y _ => y+1)
  · intro y hy
    have h := mem_range.mp hy
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro i _ j _ h
    omega
  · intro y hy
    have hh := mem_Ico.mp hy
    refine ⟨y-1,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    simp

/-- The discrete score and its Gaussian counterpart differ by a
weighted sum of prefix errors. This estimate only uses those cuts
where the clipped coefficient vector changes. -/
theorem clipped_prefix_pullback (M L : ℕ) (hL : 0 < L) (hM : 2*L ≤ M)
    (v f g b c : ℕ → ℝ) (r A K C : ℝ) (hr : 0 < r) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hf : ∑ i ∈ range M, f i = 0) (hg : ∑ i ∈ range M, g i = 0)
    (hv₀ : ∀ y ∈ Ico 1 M, y ∉ Ico L (M-L+1) → v (y-1) = v y)
    (hvd : ∀ y ∈ Ico L (M-L+1), v (y-1)-v y =
       (b y-b (y+1))+(c (M-y)-c (M-y+1)))
    (hb₀ : ∀ y, 0 ≤ b y) (hc₀ : ∀ y, 0 ≤ c y)
    (hb : ∀ y > 0, b y ≤ K/Real.sqrt (y:ℝ))
    (hc : ∀ y > 0, c y ≤ K/Real.sqrt (y:ℝ))
    (hbm : ∀ y ∈ Ico L (M-L+1), b (y+1) ≤ b y)
    (hcm : ∀ y ∈ Ico L (M-L+1), c (y+1) ≤ c y)
    (herr : ∀ y ∈ Ico L (M-L+1), |(∑ i ∈ range y, f i)-(∑ i ∈ range y, g i)| ≤
      C*(A+Real.log (2+(min y (M-y):ℕ)/r))) :
    |(∑ i ∈ range M, v i*f i)-(∑ i ∈ range M, v i*g i)| ≤
      2*C*K*(A+Real.log (2+(L:ℝ)/r)+4)/Real.sqrt (L:ℝ) := by
  rw [bridge_prefix_sum_by_parts M v f hf,bridge_prefix_sum_by_parts M v g hg,← sum_sub_distrib]
  simp_rw [← mul_sub]
  let I := Ico L (M-L+1)
  have hsub : I ⊆ Ico 1 M := by
    intro y hy
    have he := mem_Ico.mp hy
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have htrim : (∑ y ∈ I,
      (v (y-1)-v y)*((∑ i ∈ range y, f i)-(∑ i ∈ range y, g i))) =
       ∑ y ∈ Ico 1 M, (v (y-1)-v y)*((∑ i ∈ range y, f i)-(∑ i ∈ range y, g i)) :=
    sum_subset hsub fun y hy hy' => by rw [hv₀ y hy hy',sub_self,zero_mul]
  rw [← htrim]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (y : ℕ) (hy : y ∈ I) :
      |(v (y-1)-v y)*((∑ i ∈ range y, f i)-(∑ i ∈ range y, g i))| ≤
        C*(((b y-b (y+1))+(c (M-y)-c (M-y+1)))*
          (A+Real.log (2+(min y (M-y):ℕ)/r))) := by
    have he := mem_Ico.mp hy
    have h' : M-y ∈ I := mem_Ico.mpr ⟨by omega,by omega⟩
    rw [abs_mul,hvd y hy,abs_of_nonneg (add_nonneg (sub_nonneg.mpr (hbm y hy)) (sub_nonneg.mpr (hcm _ h')))]
    exact (mul_le_mul_of_nonneg_left (herr y hy)
      (add_nonneg (sub_nonneg.mpr (hbm y hy)) (sub_nonneg.mpr (hcm _ h')))).trans_eq (by ring)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (bridge_two_sided_log_weights M L hL hM r A K hr hA hK b c hb₀ hc₀ hb hc hbm hcm) hC).trans_eq
    (by ring)

end Diffuse
