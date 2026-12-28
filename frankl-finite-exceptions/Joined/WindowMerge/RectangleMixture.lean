module

public import Joined.WindowMerge.WeightedRectangle

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section

theorem rectangle_mixture {I : Type*} [Fintype I] (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (g : ℝ → ℝ) (hg : Measurable g) (hi : ∀ x y, IntervalIntegrable g volume x y)
    (w S A B J : I → ℝ) (T : I → I → ℝ) (p q Q : I → ℝ → ℝ → ℝ)
    (hw : ∑ i, w i = 1)
    (hp : ∀ i, rectBound a b c d (p i)) (hq : ∀ i, rectBound a b c d (q i))
    (hQ : ∀ i, rectBound a b c d (Q i))
    (ht : ∀ i j, T i j = A i+B j+mergeRectangle a b c d g (fun t s => q j t s*p i t s))
    (hs : ∀ i, S i-T i i = mergeRectangle a b c d g (fun t s =>
      Q i t s-q i t s*p i t s)+J i) :
    (∑ i, w i*S i)-(∑ i, w i*∑ j, w j*T i j) =
      mergeRectangle a b c d g (fun t s =>
        (∑ i, w i*Q i t s)-(∑ i, w i*q i t s)*(∑ i, w i*p i t s)) + ∑ i, w i*J i := by
  let R := mergeRectangle a b c d g
  let V (i j : I) (t s : ℝ) := q j t s*p i t s
  have hV (i j) : rectBound a b c d (V i j) := (hq j).mul (hp i)
  have hS (i : I) : S i = A i+B i+R (Q i)+J i := by
    have h := hs i
    rw [ht,mergeRectangle_sub hab hcd g hg hi (hQ i) (hV i i)] at h
    unfold R V at *
    linarith only [h]
  let U (i : I) (t s : ℝ) := ∑ j, w j*V i j t s
  have hU (i) : rectBound a b c d (U i) := rectBound.sum _ w (hV i)
  have hT (i) : (∑ j, w j*T i j) = A i+(∑ j,w j*B j)+R (U i) := by
    simp only [ht,mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hw,one_mul]
    unfold R U
    rw [mergeRectangle_sum hab hcd g hg hi _ w (hV i)]
  have he : (fun t s => (∑ i, w i*q i t s)*(∑ i, w i*p i t s)) =
      (fun t s => ∑ i,w i*U i t s) := by
    funext t s
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold U V
    simp only [← mul_assoc,← Finset.sum_mul]
    ring
  have hh : (fun t s => (∑ i, w i*Q i t s)-(∑ i, w i*q i t s)*(∑ i, w i*p i t s)) =
      (fun t s => (∑ i, w i*Q i t s)-(∑ i, w i*U i t s)) := by
    funext t s
    exact congrArg ((∑ i, w i*Q i t s)-·) (congrFun (congrFun he t) s)
  rw [hh,mergeRectangle_sub hab hcd g hg hi (rectBound.sum _ w hQ) (rectBound.sum _ w hU),
    mergeRectangle_sum hab hcd g hg hi _ w hQ,mergeRectangle_sum hab hcd g hg hi _ w hU]
  simp only [hT,hS,mul_add,Finset.sum_add_distrib,R]
  rw [← Finset.sum_mul,hw]
  ring
end
end WindowMerge
