module

public import Joined.WindowMerge.PathMixtureIntegral
public import Joined.WindowMerge.ResetSmooth

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem reset_average_sum {J : Type*} [Fintype J] (l : ℝ)
    (F : Fin (⌊l+l⌋₊+1) × J → ℝ) :
    (∑ r, (resetCountMass l r.1 / Fintype.card J)*F r) =
      ∑ n, resetCountMass l n*(𝔼 p, F (n,p)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  dsimp only
  rw [← mul_sum,Fintype.expect_eq_sum_div_card]
  ring

theorem private_nonempty {C : Type*} [Fintype C] (p : C → ℝ) (hp : ∑ x, p x = 1) :
    Nonempty C := by
  by_contra! h
  simp at hp

theorem private_reset_average {J C : Type*} [Fintype J] [Fintype C]
    (l : ℝ) (p : C → ℝ) (hp : ∑ x, p x = 1) (q : C)
    (F : (Fin (⌊l+l⌋₊+1) × J) × C → ℝ) (he : ∀ i u, F (i,u) = F (i,q)) :
    (∑ r, (resetCountMass l r.1.1 / Fintype.card J * p r.2)*F r) =
      ∑ n, resetCountMass l n*(𝔼 j, F ((n,j),q)) := by
  refine Eq.trans ?_ (reset_average_sum (J := J) l (fun r => F (r,q)))
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [he,← Finset.sum_mul,← Finset.mul_sum,hp,mul_one]

theorem private_reset_mass {J C : Type*} [Fintype J] [Nonempty J] [Fintype C]
    (l : ℝ) (p : C → ℝ) (hp : ∑ x, p x = 1) :
    (∑ r : (Fin (⌊l+l⌋₊+1) × J) × C, resetCountMass l r.1.1 / Fintype.card J * p r.2) = 1 := by
  obtain ⟨q⟩ := private_nonempty p hp
  simpa [reset_count_mass_sum] using private_reset_average (J := J) l p hp q (fun _ => 1) (by simp)

theorem strict_slot_read_measurable {I : Type*} (n : I → ℕ) (s t : ℝ)
    (F : (r : I) → (Fin (n r) → Fin 3) → ℝ) :
    let Ω (r : I) := Fin (n r) → StartOneTriple
    Measurable (fun x : Sigma Ω => F x.1 (fun i => startOneTripleAStrict (x.2 i) s)) ∧
    Measurable (fun x : Sigma Ω => F x.1 (fun i => startOneTripleBStrict s (x.2 i) t)) := by
  intro Ω
  constructor
  · refine (measurable_sigma_path_iff _).mpr fun r => (measurable_of_finite (F r)).comp ?_
    exact Measurable.of_eval fun i => (start_A_strict_measurable s).comp (measurable_pi_apply i)
  · refine (measurable_sigma_path_iff _).mpr fun r => (measurable_of_finite (F r)).comp ?_
    exact Measurable.of_eval fun i => (start_B_strict_measurable s t).comp (measurable_pi_apply i)

set_option maxHeartbeats 2200000 in
theorem reset_test_kernel {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]
    {C : Type*} [Fintype C] (coin : C → ℝ) (hcoin : ∀ x, 0 ≤ coin x) (hc₁ : ∑ x, coin x = 1)
    (v : Λ → ℝ) (τ d l c L R s t : ℝ) (hτ : 0 ≤ τ) (hd : 0 < d) (hc₀ : 0 < c) (hl : c*d ≤ l)
    (hv : ∀ i, |v i| ≤ τ) (hc : ∑ i, v i = 0)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) (hN : 6 ≤ Fintype.card Λ)
    (slot : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hclip : d/l*(|s|+|t|)*(2*τ) ≤ 3/100)
    (hu : ∀ n (p : P ≃ Λ) i, ∀ e : StartLetters,
      0 ≤ startUnmarkedMass (paddedScores (slot n) p v i) (d/l) L R (e 0) (e 1) (e 2))
    (g : ℝ → ℝ) (hg : Differentiable ℝ g) (M D : ℝ)
    (hM : ∀ t, |deriv g t| ≤ M) (hD : ∀ x y, |deriv g x-deriv g y| ≤ D*|x-y|)
    (hM₀ : 0 ≤ M) (hD₀ : 0 ≤ D)
    (hg₁ : ∀ x, |g x| ≤ 1)
    (a b : Fin (⌊l+l⌋₊+1) × (P ≃ Λ) → ℝ)
    (F G : (r : (Fin (⌊l+l⌋₊+1) × (P ≃ Λ)) × C) → (Fin (r.1.1.val+1) → Fin 3) → ℝ)
    (hF : ∀ r x, |F r x| ≤ 1) (hG : ∀ r x, |G r x| ≤ 1) :
    let I := (Fin (⌊l+l⌋₊+1) × (P ≃ Λ)) × C
    let Ω (r : I) := Fin (r.1.1.val+1) → StartOneTriple
    let w (r : I) := resetCountMass l r.1.1 / Fintype.card (P ≃ Λ) * coin r.2
    let V (r : I) := paddedScores (slot r.1.1) r.1.2 v
    let ν (r : I) := Measure.pi (fun i => startOneTripleMeasure (V r i) (d/l) L R)
    let ζ := finitePathMixture w ν
    let A (x : Sigma Ω) := fun i => startOneTripleAStrict (x.2 i) s
    let B (x : Sigma Ω) := fun i => startOneTripleBStrict s (x.2 i) t
    let X (x : Sigma Ω) := slotScore (V x.1) (a x.1.1) (A x)
    let Y (x : Sigma Ω) := slotScore (V x.1) (b x.1.1) (B x)
    |(∑ r, w r*slotBilinear (V r) (d/l) s t (F r) (G r))-
      d*tripleMean v*(∫ x, deriv g (X x)*deriv g (Y x) ∂ζ)| ≤
      80*(d/l)*τ*(Real.sqrt (∫ x, (F x.1 (A x)-g (X x))^2 ∂ζ)+
        Real.sqrt (∫ x, (G x.1 (B x)-g (Y x))^2 ∂ζ))+
        (192*D*M+Real.sqrt (9312/c)*M^2)*τ^2 := by
  intro I Ω w V ν ζ A B X Y
  let N := fun r : I => r.1.1.val+1
  let H := fun r : I => slotScore (V r) (a r.1)
  let J := fun r : I => slotScore (V r) (b r.1)
  let f (r : I) := g ∘ H r
  let q (r : I) := g ∘ J r
  have hl₀ : 0 < l := (mul_pos hc₀ hd).trans_le hl
  have hκ : 0 ≤ d/l := by positivity
  have hw₀ (r : I) : 0 ≤ w r := mul_nonneg (div_nonneg (reset_count_mass_nonneg l hl₀.le r.1.1) (by positivity)) (hcoin _)
  have hw : ∑ r, w r = 1 := by
    exact private_reset_mass (J := P ≃ Λ) l coin hc₁
  obtain ⟨q₀⟩ := private_nonempty coin hc₁
  haveI (r : I) : IsProbabilityMeasure (ν r) := by
    haveI (i : Fin (N r)) : IsProbabilityMeasure (startOneTripleMeasure (V r i) (d/l) L R) :=
      start_one_triple_probability _ _ _ _ (hs₁.trans hs₂) hκ (hu r.1.1 r.1.2 i)
    unfold ν; infer_instance
  have hV (r : I) i j : |V r i j| ≤ τ := by
    cases i using Fin.cases with
    | zero => simpa [V,paddedScores] using hτ
    | succ i => simpa [V,paddedScores] using hv (r.1.2 (slot r.1.1 (i,j)))
  have hbA : ClipBound Set.univ (fun x : Sigma Ω => (F x.1 (A x)-g (X x))^2) := by
    refine ⟨(strict_slot_read_measurable N s t (fun r i => (F r i-f r i)^2)).1,
      4,by norm_num,fun x _ => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have h : |F x.1 (A x)-g (X x)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hF x.1 (A x),hg₁ (X x)])
    simpa [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hbB : ClipBound Set.univ (fun x : Sigma Ω => (G x.1 (B x)-g (Y x))^2) := by
    refine ⟨(strict_slot_read_measurable N s t (fun r i => (G r i-q r i)^2)).2,
      4,by norm_num,fun x _ => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have h : |G x.1 (B x)-g (Y x)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hG x.1 (B x),hg₁ (Y x)])
    simpa [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hbD : ClipBound Set.univ (fun x : Sigma Ω => deriv g (X x)*deriv g (Y x)) := by
    refine ⟨(strict_slot_read_measurable N s t (fun r => deriv g ∘ H r)).1.mul
      (strict_slot_read_measurable N s t (fun r => deriv g ∘ J r)).2,
      M^2,sq_nonneg _,fun x _ => ?_⟩
    rw [abs_mul,sq]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM₀
  unfold ζ
  rw [path_mixture_integral w ν hw₀ hw _ hbA,path_mixture_integral w ν hw₀ hw _ hbB,
    path_mixture_integral w ν hw₀ hw _ hbD]
  let T := ∑ r, w r*slotBilinear (V r) (d/l) s t (f r) (q r)
  refine (abs_sub_le _ T _).trans (add_le_add ?_ ?_)
  · exact slot_smooth_replacement N w hw₀ hw V (d/l) L R τ s t hs₁ hs₂ hz₁ hz₂ hκ hτ hV
      hclip (fun r => hu r.1.1 r.1.2) F G f q (fun _ _ => hg₁ _) hG
  · unfold T w
    rw [private_reset_average l coin hc₁ q₀ _ (by intros; rfl),
      private_reset_average l coin hc₁ q₀ _ (by intros; rfl)]
    exact reset_smooth_kernel v τ d l c L R s t hτ hd hc₀ hl hv hc hn hN slot hs₁ hs₂ hz₁ hz₂
      hclip hu g hg M D hM hD hM₀ hD₀ (fun n p => a (n,p)) (fun n p => b (n,p))
end
end WindowMerge
