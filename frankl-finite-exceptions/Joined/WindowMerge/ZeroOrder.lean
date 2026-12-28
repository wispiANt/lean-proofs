module

public import Joined.WindowMerge.MergeRef
public import Joined.WindowMerge.ResetEdgeTranslation

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem padded_row_score {n : ℕ} {P Λ J : Type*} [Fintype J] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row : J → P) (k : Fin 3)
    (hr : Function.Injective row) (hk : ∀ j i u, row j = slot (i,u) → u = k)
    (hcover : ∀ i, ∃ j, row j = slot (i,k)) (v : Λ → ℝ) (x : Fin (n+1) → Fin 3) :
    (∑ u ∈ paddedRow slot e row k x, v u) =
      slotScore (paddedScores slot e v)
        ((∑ j, v (e (row j)))-(∑ i, v (e (slot (i,k))))) x := by
  classical
  choose a ha using hcover
  have hai : Function.Injective a := by
    intro i j h
    have heq := (ha i).symm.trans ((congrArg row h).trans (ha j))
    exact congrArg Prod.fst (slot.injective heq)
  let σ := fun i : Fin n => Equiv.swap k (x i.succ)
  let q := permuteMarkedPositions slot σ
  let f j := v (e (q (row j)))-v (e (row j))
  have hsum : (∑ j, f j) = ∑ i, (v (e (slot (i,x i.succ)))-v (e (slot (i,k)))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image a)) (f := f)
      (by
        intro j _ hj
        have hu : row j ∉ Set.range slot := by
          rintro ⟨⟨i,u⟩,hu⟩
          have h : u = k := hk j i u hu.symm
          subst u
          exact hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hr ((ha i).trans hu)⟩)
        simp [f,q,unmarked_apply _ _ _ hu]),Finset.sum_image hai.injOn]
    simp only [f,ha,q,marked_apply,σ,Equiv.swap_apply_left]
  unfold f at hsum
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hsum
  unfold paddedRow slotScore
  rw [Finset.sum_image (e.injective.comp (q.injective.comp hr)).injOn]
  simp only [paddedScores,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_add,Function.comp_apply]
  change (∑ j, v (e (q (row j)))) = _
  linarith only [hsum]

theorem reset_zero_order_uniform {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]
    {C : Type*} [Fintype C] (coin : C → ℝ) (hcoin : ∀ x, 0 ≤ coin x) (hc₁ : ∑ x, coin x = 1)
    (v : Λ → ℝ) (l κ L R : ℝ) (hl : 0 < l) (hκ : 0 ≤ κ)
    (slot : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P)
    (h₀ : L ≤ 0) (h₁ : 0 ≤ R)
    (hu : ∀ n (p : P ≃ Λ) i, ∀ e : StartLetters,
      0 ≤ startUnmarkedMass (paddedScores (slot n) p v i) κ L R (e 0) (e 1) (e 2))
    (F : (P ≃ Λ) → ℝ) :
    let I := (Fin (⌊l+l⌋₊+1) × (P ≃ Λ)) × C
    let Ω (r : I) := Fin (r.1.1.val+1) → StartOneTriple
    let w (r : I) := resetCountMass l r.1.1 / Fintype.card (P ≃ Λ) * coin r.2
    let V (r : I) := paddedScores (slot r.1.1) r.1.2 v
    let ν (r : I) := Measure.pi (fun i => startOneTripleMeasure (V r i) κ L R)
    let ζ := finitePathMixture w ν
    let order (x : Sigma Ω) := (permuteMarkedPositions (slot x.1.1.1)
      (fun i => strictReadOrientation 0 0 (x.2 i.succ))).trans x.1.1.2
    (∫ x, F (order x) ∂ζ) = 𝔼 p, F p := by
  intro I Ω w V ν ζ order
  have hw₀ (r : I) : 0 ≤ w r := mul_nonneg (div_nonneg (reset_count_mass_nonneg l hl.le r.1.1) (by positivity)) (hcoin _)
  have hw : ∑ r, w r = 1 := by
    exact private_reset_mass (J := P ≃ Λ) l coin hc₁
  obtain ⟨q₀⟩ := private_nonempty coin hc₁
  haveI (r : I) : IsProbabilityMeasure (ν r) := by
    haveI (i : Fin (r.1.1.val+1)) : IsProbabilityMeasure (startOneTripleMeasure (V r i) κ L R) :=
      start_one_triple_probability _ _ _ _ (h₀.trans h₁) hκ (hu r.1.1 r.1.2 i)
    unfold ν; infer_instance
  have hf : ClipBound Set.univ (fun x : Sigma Ω => F (order x)) := by
    apply sigma_clip_bound
    intro r
    let H (σ : Fin r.1.1.val → StartLetters) := F ((permuteMarkedPositions (slot r.1.1) σ).trans r.1.2)
    exact ClipBound.of_finite _ H _ (Measurable.of_eval fun i =>
      (strict_read_orientation_measurable 0 0).comp (measurable_pi_apply i.succ))
  unfold ζ
  rw [path_mixture_integral w ν hw₀ hw _ hf]
  unfold w
  rw [private_reset_average l coin hc₁ q₀ _ (by intros; rfl)]
  have hh (n : Fin (⌊l+l⌋₊+1)) :
      (𝔼 p : P ≃ Λ, ∫ x, F (order ⟨((n,p),q₀),x⟩) ∂ν ((n,p),q₀)) = 𝔼 p, F p := by
    have he (p : P ≃ Λ) := padded_integral (slot n) p v κ L R (h₀.trans h₁) hκ
      (fun y => F ((permuteMarkedPositions (slot n) (fun i => strictReadOrientation 0 0 (y i))).trans p))
    have h := strict_chronological_position_density (slot n) v κ L R 0 0 h₀ h₁
      (by simpa using h₀) (by simpa using h₁) hκ F (fun p i => hu n p i.succ)
    refine (Finset.expect_congr rfl (fun p _ => he p)).trans ?_
    simpa only [zero_mul,add_zero,mul_zero,sub_zero,Finset.prod_const_one,mul_one] using h
  simp_rw [hh,← Finset.sum_mul,reset_count_mass_sum,one_mul]
end
end WindowMerge
