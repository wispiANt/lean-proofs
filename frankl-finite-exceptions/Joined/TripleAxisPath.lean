module

public import Joined.TrialPairSymmetry
public import Joined.TripleForwardPath

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_axis_path (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u v : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a b k m x y n₁ n₂ : ℕ) (i : ℤ) (hx : (x:ℤ) = a+i) (hy : (y:ℤ) = k-i)
    (P η : ℝ) (hP : 1 ≤ P) (hη : 0 < η)
    (ha : TripleBand (Fintype.card α) n₁ a b x b η P)
    (hb : TripleBand (Fintype.card β) n₂ k m y m η P)
    (f : Finset α → Finset β → ℝ) (mask : Finset α → Finset β → Bool)
    (c : α → ℝ) (hc : ∑ x, c x = 0) (d : β → ℝ) (hd : ∑ y, d y = 0)
    (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hcL : ∀ x, |c x| ≤ L) (hdL : ∀ y, |d y| ≤ L)
    (hf : ∀ X U, |f X U| ≤ if mask X U then (1 : ℝ) else 0)
    (hm : (𝔼 X ∈ powersetCard x univ, 𝔼 Y ∈ powersetCard y univ,
      if mask X Y then (1 : ℝ) else 0) ≤ R^4) :
    let Z := 2*(u.1^2*(p₁:ℝ)+u.2^2*(p₂:ℝ))
    let H := N*(1+Z)
    let W := fun X Y U V => tripleProductWeight p₁ p₂ N u v (trialPartScore c d P X U) (trialPartScore c d P Y V)
    let g := fun (_ : Finset α) (_ : Finset β) => (1:ℝ)
    |trialSized a b k m (trialContinue i f) g W - trialSized x b y m f g W| ≤
      i.natAbs * (((8*L*H/η + 4*(N*Z)*L^2 + 800*N/η^2) / P^2 * R^2 + (10*L*H/η)/P^2*R)) := by
  intro Z H W g
  by_cases hi : 0 ≤ i
  · have ex : x = a+i.natAbs := by omega
    have ey : k = y+i.natAbs := by omega
    subst x k
    have he := triple_forward_path p₁ p₂ N hN u v a b y m i.natAbs n₁ n₂ P η hP hη ha hb
      f mask c hc d hd L R hL hR hcL hdL hf hm
    rw [Int.natCast_natAbs,abs_of_nonneg hi] at he
    exact he
  have ex : a = x+i.natAbs := by omega
  have ey : y = k+i.natAbs := by omega
  subst a y
  have he := triple_forward_path p₁ p₂ N hN u v k m x b i.natAbs n₂ n₁ P η hP hη hb ha
    (fun U X => f X U) (fun U X => mask X U) d hd c hc L R hL hR hdL hcL
    (fun U X => hf X U) (by rw [expect_comm]; exact hm)
  let weight := fun X Y U V => tripleProductWeight p₁ p₂ N u v (trialPartScore d c P X U) (trialPartScore d c P Y V)
  have swap (a k : ℕ) (F : Finset α → Finset β → ℝ) :
      trialSized a b k m F g W = trialSized k m a b (fun U X => F X U) (fun _ _ => 1) weight := by
    unfold trialSized LastTools.smean
    refine (trial_pair_order_symmetry a b k m (fun X Y U V => F X U * g Y V * W X Y U V)).2.trans ?_
    simp only [W,weight,g,trialPartScore,add_comm]
  rw [swap,swap]
  simp only [trialContinue,hi,Int.natCast_nonneg,Int.natAbs_natCast,↓reduceIte] at he ⊢
  exact he

end Window.Pairs
