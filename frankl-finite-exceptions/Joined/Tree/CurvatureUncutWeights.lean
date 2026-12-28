module

public import Joined.SplitProjectionBounds
public import Joined.Tree.CurvatureCompactTaylor
public import Joined.Tree.CurvatureFirstActualWeight
public import Joined.Tree.CurvatureSecondActualSmooth
public import Joined.Tree.CurvatureUncutTail

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

set_option maxHeartbeats 800000 in
/-- Apply the two finite weighted estimates to tests of quadratic
growth using a fixed unit-radius compact approximation. -/
theorem curvature_uncut_weights (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (D₀ : ℝ) (hD₀ : 0 ≤ D₀) :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hM : 0 < M) (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (hSize : b.K+b.g = a.d) (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
      (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
      (P D : ℝ) (hP : 0 < P) (hMP : 320*M ≤ P) (hD : 0 ≤ D)
      (hS : f.average (fun o t => ((f.cutoff o t : ℝ)-m-score c ((chainOfOrders o).row 0))^2) ≤ M*D)
      (hR : pairAggregateError f ≤ M*D)
      (g : ℝ → ℝ) (hg : ContDiff ℝ 6 g)
      (hG : ∀ x, |g x| ≤ D₀*(x^2+1))
      (hgA : ∀ j ≤ 6, ∀ x ∈ Set.Icc (-2) 2, ‖iteratedDeriv j g x‖ ≤ A j),
    let v (o : ChainOrders b) := score c ((chainOfOrders o).row 0)/P
    let R (o : ChainOrders b × ChainOrders b) (u t : Fin f.count) :=
      (f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o
    let κ := ((min b.K b.g : ℕ) : ℝ)
    |centralPairMean f (fun o u t => R o u t*(g (v o.1)-g 0))| ≤
      C*((M : ℝ)^2/κ+M/P*(mergerGain f+D)+(M : ℝ)^2*D/P^2) ∧
    |centralPairMean f (fun o u t => R o u t*g (v o.1+v o.2))| ≤
      C*((M : ℝ)^2/κ+(M : ℝ)^2*D/P^2) := by
  obtain ⟨B,hB,H⟩ := curvature_compact_test_budget A hA
  obtain ⟨K₁,C₁,hC₁,F₁⟩ := curvature_first_actual_weight
  obtain ⟨K₂,C₂,hC₂,F₂⟩ := curvature_second_actual_smooth
  let C := C₁*B+(136+3200+160+C₂)*B+110592*D₀+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨max K₁ K₂,C,hC,?_⟩
  intro a b M L f hf hm hM hKM hgM hKi hgi hK₀ hSize hLo hHi m c hc P D hP hMP hD hS hR g hg hG hgA v R κ
  obtain ⟨χ,hχ,hχ₀,hd,hd',hLip,hLip',hDiff,hTaylor,hS₀,hC₀,hS₁,hC₁',hF,hF',hF₂⟩ := H g hg hgA
  let G (x : ℝ) := χ x*g x
  have hG₀ : G 0 = g 0 := by dsimp only [G]; rw [hχ₀ 0 (by norm_num),one_mul]
  have hMP' : (M : ℝ) ≤ P := by linarith only [hMP,Nat.cast_nonneg (α := ℝ) M]
  have h1 := F₁ f hf hm hM hKM hgM hKi hgi ((le_max_left _ _).trans hK₀)
    hSize hLo hHi m c hc G (deriv G) (deriv (deriv G)) P B D hP hB.le hD hMP'
    hd hd' hLip hLip' (fun x => by simpa only [sub_zero] using hDiff x 0) hR hS
  dsimp only at h1
  rw [hG₀] at h1
  have h2 := F₂ f hf hm hKM hgM hKi hgi ((le_max_right _ _).trans hK₀) hSize hLo hHi m c hc
    P B hP hMP' hB.le G (deriv G) hLip hTaylor hS₀ hC₀ hS₁ hC₁'
  dsimp only at h2
  have hN : (136*B+3200*(∫ x, ‖𝓕 (fun x => (G x : ℂ)) x‖)+
      160*(∫ x, ‖𝓕 (fun x => ((deriv G x : ℝ) : ℂ)) x‖)+
      C₂*(∫ x, (1+x^2)*‖𝓕 (fun x => (G x : ℂ)) x‖)) ≤ (136+3200+160+C₂)*B := by
    have h₁ := mul_le_mul_of_nonneg_left hF (by norm_num : 0 ≤ (3200 : ℝ))
    have h₂ := mul_le_mul_of_nonneg_left hF' (by norm_num : 0 ≤ (160 : ℝ))
    have h₃ := mul_le_mul_of_nonneg_left hF₂ hC₂.le
    linarith only [h₁,h₂,h₃]
  have hG₁ : 0 ≤ mergerGain f := private_merger_gain_nonneg f hf
  have hκ : 0 ≤ κ := Nat.cast_nonneg _
  have hRate₁ : 0 ≤ (M : ℝ)^2/κ+M/P*(mergerGain f+D) := by positivity
  have hRate₂ : 0 ≤ (M : ℝ)^2*D/P^2 := by positivity
  have ht := curvature_uncut_tail_on_pair f hf hm (by omega) (by omega) (by omega) (by omega)
    m c hc P D hP hMP hD hS hR g χ D₀ hD₀ hG hχ hχ₀
  have ht₁ := ht (fun o => v o.1) (Or.inl (fun _ => rfl))
  have ht₂ := ht (fun o => v o.1+v o.2) (Or.inr (fun _ => rfl))
  have hsum (V V' : (ChainOrders b × ChainOrders b) → ℝ) :
      centralPairMean f (fun o u t => R o u t*(V o+V' o)) =
      centralPairMean f (fun o u t => R o u t*V o)+centralPairMean f (fun o u t => R o u t*V' o) := by
    unfold centralPairMean Last.Lev.realExpect
    simp only [mul_add,sum_add_distrib,expect_add_distrib]
  have hC₃ : C₁*B ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hC₂.le hB.le,mul_nonneg hD₀ (by norm_num : 0 ≤ (110592 : ℝ)),hB]
  have hC₄ : (136+3200+160+C₂)*B ≤ C := by
    dsimp [C]; nlinarith only [mul_nonneg hC₁.le hB.le,mul_nonneg hD₀ (by norm_num : 0 ≤ (110592 : ℝ))]
  have hC₅ : 110592*D₀ ≤ C := by
    dsimp [C]; nlinarith only [mul_nonneg hC₁.le hB.le,mul_nonneg hC₂.le hB.le,hB]
  have ht₁' : |centralPairMean f (fun o u t => R o u t*(g (v o.1)-G (v o.1)))| ≤
      (110592*D₀)*((M : ℝ)^2*D/P^2) := ht₁.trans_eq (by ring)
  have ht₂' : |centralPairMean f (fun o u t => R o u t*(g (v o.1+v o.2)-G (v o.1+v o.2)))| ≤
      (110592*D₀)*((M : ℝ)^2*D/P^2) := ht₂.trans_eq (by ring)
  constructor
  · rw [show (fun o u t => R o u t*(g (v o.1)-g 0)) =
      (fun o u t => R o u t*((G (v o.1)-g 0)+(g (v o.1)-G (v o.1)))) from by funext; ring,hsum]
    have hh : |centralPairMean f (fun o u t => R o u t*(G (v o.1)-g 0))| ≤
        C₁*B*((M : ℝ)^2/κ+M/P*(mergerGain f+D)) := by
      simpa only [R,mul_comm] using h1
    exact (abs_add_le ..).trans ((add_le_add (hh.trans (mul_le_mul_of_nonneg_right hC₃ hRate₁))
      (ht₁'.trans (mul_le_mul_of_nonneg_right hC₅ hRate₂))).trans_eq (by ring))
  · rw [show (fun o u t => R o u t*g (v o.1+v o.2)) =
      (fun o u t => R o u t*(G (v o.1+v o.2)+(g (v o.1+v o.2)-G (v o.1+v o.2)))) from by funext; ring,hsum]
    let B₂ := 136*B+3200*(∫ x, ‖𝓕 (fun x => (G x : ℂ)) x‖)+
      160*(∫ x, ‖𝓕 (fun x => ((deriv G x : ℝ) : ℂ)) x‖)+
      C₂*(∫ x, (1+x^2)*‖𝓕 (fun x => (G x : ℂ)) x‖)
    have hB₂ : B₂ ≤ C := hN.trans hC₄
    have h2' : |centralPairMean f (fun o u t => R o u t*G (v o.1+v o.2))| ≤
        B₂*((M : ℝ)^2/κ) := by
      change _ ≤ B₂*(M : ℝ)^2/κ at h2
      exact h2.trans_eq (by ring)
    have hS₂ : 0 ≤ (M : ℝ)^2/κ := div_nonneg (sq_nonneg _) hκ
    exact (abs_add_le ..).trans ((add_le_add
      (h2'.trans (mul_le_mul_of_nonneg_right hB₂ hS₂))
      (ht₂'.trans (mul_le_mul_of_nonneg_right hC₅ hRate₂))).trans_eq (by ring))


end WindowTree
