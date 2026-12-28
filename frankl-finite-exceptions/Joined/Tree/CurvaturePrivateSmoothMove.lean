module

public import Joined.Tree.CurvatureComplexPhaseMove
public import Joined.Tree.CurvatureWeightedFourier

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

private theorem curvature_signed_pair_expect {Ω : Type*} (S : Finset Ω) (w : Ω → ℂ)
    (A B : Ω → ℂ) :
    (∑ x ∈ S.disjSum S, Sum.elim w (fun y => -w y) x*Sum.elim A B x) =
      (𝔼 x ∈ S, ((S.card : ℂ)*w x)*(A x-B x)) := by
  by_cases hn : S.Nonempty
  · rw [sum_disjSum,expect_eq_sum_div_card]
    simp only [Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,← sub_eq_add_neg]
    rw [← sum_sub_distrib]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hn.card_ne_zero)).mpr
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

/-- Moving the score in the first row of a single trial summand
costs one normalized resize bound per rank. The partner's score
remains at the original central rank. -/
theorem curvature_private_smooth_move {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
    (P : ℝ) (hP : 0 < P) (hMP : (M : ℝ) ≤ P)
    (F : Row a.n → ℝ) (hF : ∀ X, |F X| ≤ 1)
    (i : ℤ) (hi : |i| ≤ (M : ℤ)) (h : ℝ → ℂ) (hd : ContDiff ℝ 4 h) (hs : HasCompactSupport h) :
    let K := ((min b.K b.g : ℕ) : ℝ)
    let H := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (3/4))^j
    let C := 4*(16*(1+(2*Real.pi)^2)+2*H)
    let v (o : ChainOrders b) (j : ℤ) := score c ((chainOfOrders o).row j)/P
    ‖𝔼 o ∈ centralDisjointOrders b, (F ((chainOfOrders o.1).row i) : ℂ)*
      (h (v o.1 i+v o.2 0)-h (v o.1 0+v o.2 0))‖ ≤
      (C*i.natAbs/K)*(∫ t, (1+t^2)*‖𝓕 h t‖) := by
  intro K H C v
  let S := centralDisjointOrders b
  let w (o : ChainOrders b × ChainOrders b) := (F ((chainOfOrders o.1).row i) : ℂ)
  let w₀ (o : ChainOrders b × ChainOrders b) := w o/(S.card : ℂ)
  let X (o : ChainOrders b × ChainOrders b) := v o.1 i
  let Y (o : ChainOrders b × ChainOrders b) := v o.1 0
  let Z (o : ChainOrders b × ChainOrders b) := v o.2 0
  by_cases hn : S.Nonempty
  · have hc₀ : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.card_ne_zero
    have hnorm (o : ChainOrders b × ChainOrders b) : (S.card : ℂ)*w₀ o = w o := by
      dsimp only [w₀]
      field_simp
    have hEq (T : ℝ → ℂ) :
        (∑ x ∈ S.disjSum S, Sum.elim w₀ (fun y => -w₀ y) x*
          T (Sum.elim X Y x + Sum.elim Z Z x)) =
          𝔼 x ∈ S, w x*(T (X x+Z x)-T (Y x+Z x)) := by
      have h := curvature_signed_pair_expect S w₀ (fun x => T (X x+Z x)) (fun x => T (Y x+Z x))
      rw [expect_congr rfl (fun x _ => by rw [hnorm])] at h
      rw [sum_disjSum] at h ⊢
      exact h
    rw [← hEq h]
    refine curvature_weighted_fourier_transfer (S.disjSum S) (Sum.elim w₀ (fun y => -w₀ y))
      (Sum.elim X Y) (Sum.elim Z Z) h (C*i.natAbs/K) (hd.of_le (by norm_num)) hs
      (curvature_quadratic_fourier h hd hs).1 (fun t => ?_)
    have ht := hEq (phase t)
    simp only [phase_add] at ht
    have he :
        (∑ x ∈ S.disjSum S, Sum.elim w₀ (fun y => -w₀ y) x*
          phase t (Sum.elim X Y x)*phase t (Sum.elim Z Z x)) =
        𝔼 x ∈ S, w x*(phase t (X x)-phase t (Y x))*phase t (Z x) := by
      simp only [mul_assoc,ht,← sub_mul]
    rw [he]
    exact curvature_complex_private_phase_move f hf hm hKM hgM hKi hgi m c hc P hP hMP F hF i hi t
  · have hEmpty := not_nonempty_iff_eq_empty.mp hn
    change ‖𝔼 x ∈ S, _‖ ≤ _
    rw [hEmpty,expect_empty,norm_zero]
    have hH : 0 ≤ H := tsum_nonneg fun _ => by positivity
    have hInt : 0 ≤ ∫ t, (1+t^2)*‖𝓕 h t‖ := integral_nonneg fun _ => by positivity
    dsimp only [C,K]
    positivity

end WindowTree
