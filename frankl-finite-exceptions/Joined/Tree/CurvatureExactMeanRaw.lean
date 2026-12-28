module

public import Joined.Tree.CurvatureExactMeanParts
public import Joined.Tree.CurvatureNormal
public import Joined.Tree.CurvatureThirdMoment

@[expose] public section

open Finset Window LastTools MeasureTheory
open scoped BigOperators

namespace WindowTree

/-- Rescale the second and third derivative budget at the exact mean. -/
theorem curvature_conditional_parts_exact (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₁ f₂ f₃ : ℝ → ℝ),
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D*(1+|x|)^2) →
      ∀ (q : ℕ) (n k : Fin q → ℕ),
      (∀ i, k i ≤ n i) → ∀ (b : (i : Fin q) → Fin (n i) → ℝ),
      (∀ i, Centered (b i)) → ∀ μ τ : ℝ, 0 ≤ τ →
      let V := fun i => sliceVariance (k i) (score (b i))
      |expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
        (fun X => f (μ+∑ i, score (b i) (X i))) -
          gaussianMean τ (fun x => f (μ+x))| ≤
        C*(∑ i, (((min (k i) (n i-k i) : ℕ) : ℝ)/n i * (∑ j, |b i j|^3) + V i/n i)) +
          A*(|(∑ i, V i)-τ^2|/2) := by
  obtain ⟨C,hC,h⟩ := curvature_exact_mean_smooth_parts
  refine ⟨A*C,mul_pos hA hC,?_⟩
  intro f f₁ f₂ f₃ hderiv hbounds hgrowth q n k hk b hb μ τ hτ V
  let F := fun x => f x / A
  have hF : SmoothTest F := by
    refine ⟨fun x => f₁ x/A, fun x => f₂ x/A, fun x => f₃ x/A, ?_⟩
    intro x
    obtain ⟨hd₁,hd₂,hd₃⟩ := hderiv x
    refine ⟨hd₁.div_const A,hd₂.div_const A,hd₃.div_const A,?_,?_⟩ <;>
      rw [abs_div, abs_of_pos hA, div_le_one hA]
    · exact (hbounds x).1
    · exact (hbounds x).2
  have hFc : Continuous F := continuous_iff_continuousAt.mpr
    (fun x => ((hderiv x).1.div_const A).continuousAt)
  obtain ⟨D,hD,hf⟩ := hgrowth
  have hFg : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |F x| ≤ D*(1+|x|)^2 := by
    refine ⟨D/A, div_nonneg hD hA.le, fun x => ?_⟩
    rw [show |F x| = |f x|/A by exact abs_div (f x) A |>.trans (by rw [abs_of_pos hA])]
    exact (div_le_div_of_nonneg_right (hf x) hA.le).trans_eq (by ring)
  let S := Fintype.piFinset (fun i => slice (n i) (k i))
  let Z := fun X : (i : Fin q) → Row (n i) => μ+∑ i, score (b i) (X i)
  have hE : expectation S (fun X => F (Z X)) = expectation S (fun X => f (Z X))/A := by
    simp only [F,expectation,← sum_div,div_right_comm]
  have hG : gaussianMean τ (fun x => F (μ+x)) = gaussianMean τ (fun x => f (μ+x))/A := by
    simp only [gaussianMean,F,div_eq_mul_inv,integral_mul_const]
  have hh := h q n k hk b hb F hF hFc hFg μ τ hτ
  change |expectation S (fun X => F (Z X)) - gaussianMean τ (fun x => F (μ+x))| ≤ _ at hh
  rw [hE,hG,← sub_div,abs_div,abs_of_pos hA,div_le_iff₀ hA] at hh
  exact hh.trans_eq (by ring)


set_option maxHeartbeats 700000 in
theorem curvature_conditional_raw_parts_shifted_exact (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₁ f₂ f₃ : ℝ → ℝ),
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D*(1+|x|)^2) →
      ∀ (q : ℕ) (n k : Fin q → ℕ), (∀ i, k i ≤ n i) →
      ∀ (c : (i : Fin q) → Fin (n i) → ℝ) (δ τ : ℝ), 0 ≤ τ →
      let μ i := (∑ j, c i j)/(n i : ℝ)
      let V i := ((k i : ℝ)*((n i : ℝ)-k i)/((n i : ℝ)*((n i : ℝ)-1))) *
        ((∑ j, (c i j)^2)-(n i : ℝ)*(μ i)^2)
      |expectation (Fintype.piFinset (fun i => slice (n i) (k i)))
        (fun X => f (δ+∑ i, score (c i) (X i))) - gaussianMean τ (fun x => f ((δ+∑ i, (k i : ℝ)*μ i)+x))| ≤
        C*(∑ i, (8*(((min (k i) (n i-k i) : ℕ) : ℝ)/n i)*(∑ j, |c i j|^3)+V i/n i))+
          A*(|(∑ i, V i)-τ^2|/2) := by
  obtain ⟨C,hC,h⟩ := curvature_conditional_parts_exact A hA
  refine ⟨C,hC,?_⟩
  intro f f₁ f₂ f₃ hderiv hbounds hgrowth q n k hk c δ τ hτ μ V
  let b (i : Fin q) (j : Fin (n i)) := c i j-μ i
  have hb (i : Fin q) : Centered (b i) := by
    simp only [Centered,b,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    by_cases hn : n i = 0
    · simp only [μ,hn,Nat.cast_zero,div_zero,mul_zero,sub_zero]
      exact sum_eq_zero fun j _ => (by have := j.isLt; omega : False).elim
    · rw [show (n i : ℝ)*μ i = ∑ j,c i j by
        dsimp only [μ]; rw [mul_div_cancel₀ _ (by exact_mod_cast hn)],sub_self]
  have hmean (i : Fin q) : expectation (slice (n i) (k i)) (score (b i)) = 0 := by
    rw [expectation,← expect_eq_sum_div_card]
    change smean (univ : Finset (Fin (n i))) (k i) (fun X => ∑ j ∈ X, b i j) = 0
    rw [smean_linear (M := (univ : Finset (Fin (n i)))) (by simpa using hk i)]
    simp only [show (∑ j,b i j) = 0 from hb i,mul_zero]
  have hv (i : Fin q) : sliceVariance (k i) (score (b i)) = V i := by
    have he := (conditional_slice_score_moments (univ : Finset (Fin (n i))) (k i)
      (by simpa using hk i) (c i)).2
    simp only [card_univ,Fintype.card_fin] at he
    unfold sliceVariance
    rw [hmean i]
    change expectation (slice (n i) (k i)) (fun X => (score (b i) X-0)^2) = _
    rw [show V i = (k i : ℝ)*((n i : ℝ)-k i)/((n i : ℝ)*((n i : ℝ)-1)) *
        ((∑ j,(c i j)^2)-(n i : ℝ)*(μ i)^2) from rfl,← he]
    unfold expectation smean
    rw [expect_eq_sum_div_card]
    congr 1
    apply sum_congr rfl
    intro X hX
    have hcard := (mem_powersetCard.mp hX).2
    simp only [score,b,sub_zero,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard,μ]
  have htest (X : (i : Fin q) → Row (n i))
      (hX : X ∈ Fintype.piFinset (fun i => slice (n i) (k i))) :
      (∑ i, (k i : ℝ)*μ i)+(∑ i, score (b i) (X i)) = ∑ i, score (c i) (X i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hc := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hX i)).2
    simp only [score,b,sum_sub_distrib,sum_const,nsmul_eq_mul,hc]
    ring
  have hshift := h f f₁ f₂ f₃ hderiv hbounds hgrowth q n k hk b hb (δ+∑ i, (k i : ℝ)*μ i) τ hτ
  dsimp only at hshift
  simp only [hv] at hshift
  have heq :
      expectation (Fintype.piFinset fun i => slice (n i) (k i))
        (fun X => f ((δ+∑ i, (k i : ℝ)*μ i)+∑ i, score (b i) (X i))) =
      expectation (Fintype.piFinset fun i => slice (n i) (k i))
        (fun X => f (δ+∑ i, score (c i) (X i))) := by
    unfold expectation
    rw [sum_congr rfl fun X hX => congrArg f (by rw [add_assoc,htest X hX])]
  rw [heq] at hshift
  refine hshift.trans (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hC.le) le_rfl)
  have hthird : (∑ j, |b i j|^3) ≤ 8*∑ j, |c i j|^3 := by
    simpa only [b,μ,card_univ,Fintype.card_fin] using conditional_centered_third_moment univ (c i)
  refine add_le_add ((mul_le_mul_of_nonneg_left hthird (by positivity)).trans_eq ?_) le_rfl
  ring

end WindowTree
