module

public import Joined.PriceDensityOverlap
public import Joined.PriceGoodSamples
public import Joined.PriceLocalLimit

@[expose] public section

/-! The original dimension-uniform price dichotomy. -/

open Set Filter MeasureTheory ProbabilityTheory Finset TopologicalSpace
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

private theorem price_join_groups {Ω : Type*} {n q m l : ℕ}
    (Z : Ω → Vec n) (a : Fin q → Ω → ℝ) (E : Set Ω) (η : ℝ)
    (p : Fin m → Ω) (u : Fin l → Ω)
    (hp : p ∈ priceGoodGroup a E η m) (hu : u ∈ priceGoodGroup a E η l)
    (hZero : (∑ i, Z (p i))+(∑ i, Z (u i)) = 0) :
    ∃ X ∈ priceGoodGroup a E η (m+l), (∑ i, Z (X i)) = 0 := by
  let X : Fin (m+l) → Ω := Sum.elim p u ∘ finSumFinEquiv.symm
  have hSum {V : Type} [AddCommMonoid V] (b : Ω → V) :
      (∑ i, b (X i)) = (∑ i, b (p i))+(∑ i, b (u i)) := by
    rw [← Fintype.sum_equiv finSumFinEquiv (fun t => b (X (finSumFinEquiv t))) (fun i => b (X i))
      (fun _ => rfl),Fintype.sum_sum_type]
    simp [X,Function.comp_def]
  refine ⟨X,⟨?_,?_⟩,(hSum Z).trans hZero⟩
  · intro i
    rcases h : finSumFinEquiv.symm i with j | j
    · simpa only [X,Function.comp_apply,h,Sum.elim_inl] using hp.1 j
    · simpa only [X,Function.comp_apply,h,Sum.elim_inr] using hu.1 j
  · intro j
    change ((m+l:ℕ):ℝ)*η < ∑ i, a j (X i)
    rw [hSum,Nat.cast_add,add_mul]
    exact add_lt_add (hp.2 j) (hu.2 j)

set_option maxHeartbeats 1100000 in
private theorem price_capped_samples (n q : ℕ) (hn : 2 ≤ n) (H A η : ℝ)
    (hH : 0 ≤ H) (hη : 0 < η) :
    ∃ R : ℕ, ∀ {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
      [IsCompletelyPseudoMetrizableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
      (ρ : Measure Ω) [IsProbabilityMeasure ρ]
      (Z : Ω → Vec (n+1)) (hZ : Continuous Z)
      (hCap : ρ.map Z ≤ ENNReal.ofReal H • priceSphereLaw (n+1)) (hMeanZ : ∫ x, Z x ∂ρ = 0)
      (a : Fin q → Ω → ℝ) (ha : ∀ j, Measurable (a j)) (haA : ∀ j x, |a j x| ≤ A)
      (hMean : ∀ j, (7/5)*η ≤ ∫ x, a j x ∂ρ)
      (E : Set Ω) (hE : MeasurableSet E) (hρ : ∀ᵐ x ∂ρ, x ∈ E)
      (r : ℕ), R ≤ r → ∃ X ∈ priceGoodGroup a E η r, (∑ i, Z (X i)) = 0 := by
  obtain ⟨lo,hi,hlo,hhi,N,hN,hLocal⟩ := price_uniform_local_limit n hn H hH
  let D := (q:ℝ)*(A^2/((2/5)*η)^2)+1
  let K := hi*2^(n+1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨s,hs⟩ := exists_nat_gt (6*K*D/lo)
  refine ⟨max (3*N) s,?_⟩
  intro Ω _ _ _ _ _ _ ρ _ Z hZ hC hMeanZ a ha haA hMean E hE hρ r hr
  let m := r/2
  let l := r-m
  have hrN : 3*N ≤ r := (le_max_left _ _).trans hr
  have hrS : s ≤ r := (le_max_right _ _).trans hr
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hml : m+l = r := by unfold l m; omega
  have hmN : N ≤ m := by unfold m; omega
  have hlN : N ≤ l := by unfold l m; omega
  have hm : 0 < m := by omega
  have hl : 0 < l := by omega
  have hm₃ : r ≤ 3*m := by unfold m; omega
  have hl₃ : r ≤ 3*l := by unfold l m; omega
  let μ := ρ.map Z
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hZ.measurable.aemeasurable).mpr inferInstance
  have hMeanμ : (∫ x, x ∂μ) = 0 := by
    exact (integral_map hZ.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : Vec (n+1) => x) μ from aestronglyMeasurable_id)).trans hMeanZ
  obtain ⟨f,hf,hf₀,hfI,hfa,hfU,_⟩ := hLocal μ hC hMeanμ m hmN
  obtain ⟨g,hg,hg₀,hgI,hgb,hgU,_⟩ := hLocal μ hC hMeanμ l hlN
  obtain ⟨h,hh,hh₀,_,hhab,_,hhL⟩ := hLocal μ hC hMeanμ r (by omega)
  have hOverlap := price_density_overlap μ m l f g h hf hg hh hfI hf₀ hg₀ hh₀ _ hgU hfa hgb
    (hml.symm ▸ hhab)
  obtain ⟨f',hf'I,hf'B,hf'E,hf'L⟩ := price_good_group_density ρ Z hZ a A η hη
    ha haA hMean E hE hρ m hm f hf hfI hf₀ hfa
  obtain ⟨g',hg'I,hg'B,hg'E,hg'L⟩ := price_good_group_density ρ Z hZ a A η hη
    ha haA hMean E hE hρ l hl g hg hgI hg₀ hgb
  let W := (Real.sqrt (r:ℝ))^(n+1)
  have hW : 0 < W := by unfold W; positivity
  have hUpper (j : ℕ) (hj : 0 < j) (hj₃ : r ≤ 3*j) :
      hi/(Real.sqrt (j:ℝ))^(n+1) ≤ K/W := by
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    have hrj : (r:ℝ) ≤ 3*(j:ℝ) := by exact_mod_cast hj₃
    have hroot : Real.sqrt (r:ℝ) ≤ 2*Real.sqrt (j:ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt hr'.le,mul_pow,Real.sq_sqrt hj'.le]
      nlinarith only [hrj,hj']
    apply (div_le_div_iff₀ (by positivity) hW).mpr
    unfold W K
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot _) hhi.le
  have hLoss (j : ℕ) (hj : 0 < j) (hj₃ : r ≤ 3*j) :
      D/(j:ℝ) ≤ 3*D/(r:ℝ) := by
    apply (div_le_div_iff₀ (by exact_mod_cast hj) hr').mpr
    have hrj : (r:ℝ) ≤ 3*(j:ℝ) := by exact_mod_cast hj₃
    nlinarith only [mul_le_mul_of_nonneg_left hrj hD]
  let F := (fun p : Fin m → Ω => ∑ i, Z (p i)) '' priceGoodGroup a E η m
  let G := (fun p : Fin l → Ω => ∑ i, Z (p i)) '' priceGoodGroup a E η l
  have hKW : 0 ≤ K/W := div_nonneg hK hW.le
  have hgap : K/W*(∫ x, f x-f' x)+K/W*(∫ x, g x-g' x) < ∫ x, f x*g (-x) := by
    have hSmall : 6*K*D < lo*(r:ℝ) := by
      have hrs : (s:ℝ) ≤ r := by exact_mod_cast hrS
      have he := (div_lt_iff₀ hlo).mp (hs.trans_le hrs)
      simpa only [mul_comm (r:ℝ)] using he
    calc
      _ ≤ K/W*(3*D/(r:ℝ))+K/W*(3*D/(r:ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf'L.trans (hLoss m hm hm₃)) hKW)
          (mul_le_mul_of_nonneg_left (hg'L.trans (hLoss l hl hl₃)) hKW)
      _ = (6*K*D/(r:ℝ))/W := by ring
      _ < lo/W := div_lt_div_of_pos_right ((div_lt_iff₀ hr').mpr hSmall) hW
      _ ≤ _ := hhL.trans_eq hOverlap
  obtain ⟨x,hx,hx'⟩ := price_positive_overlap f g f' g' F G _ _ hKW hKW hfI hgI hf'I hg'I
    (fun x => ⟨(hf'B x).1,(hf'B x).2,(hfU x).trans (hUpper m hm hm₃)⟩)
    (fun x => ⟨(hg'B x).1,(hg'B x).2,(hgU x).trans (hUpper l hl hl₃)⟩)
    hf'E hg'E hgap
  obtain ⟨p,hp,hpx⟩ := hx
  obtain ⟨u,hu,hux⟩ := hx'
  have hZero : (∑ i, Z (p i))+(∑ i, Z (u i)) = 0 := by
    change (∑ i, Z (p i)) = x at hpx
    change (∑ i, Z (u i)) = -x at hux
    rw [hpx,hux,add_neg_cancel]
  rw [← hml]
  exact price_join_groups Z a E η p u hp hu hZero

set_option maxHeartbeats 1050000 in
theorem price :
    ∀ (H A η : ℝ) (q : ℕ), 2 ≤ H → 1 ≤ A → 0 < η → η ≤ 1 →
      ∃ R : ℕ, ∀ (r N : ℕ), R ≤ r → 1 ≤ N →
        ∀ (T : Type) [Fintype T] (π₀ : PMF T) (a : T → Fin q → ℝ)
          (E : T → Set (Vec N)), (∀ τ j, |a τ j| ≤ A) →
          (∀ τ, MeasurableSet (E τ)) →
          (∃ (τ : Fin r → T) (g : Fin r → Vec N), (∀ i, g i ∈ E (τ i)) ∧
            ∑ i, g i = 0 ∧ ∀ j, (r : ℝ) * η < ∑ i, a (τ i) j) ∨
          (if q = 0 then
            ∃ v : Vec N, ‖v‖ = 1 ∧
              priceMass π₀ (fun τ => E τ ∩ {g | 0 ≤ inner ℝ v g}) ≤ 1 / H
          else
            ∃ (π : Fin q → ℝ) (v : Vec N), probabilityVector π ∧
              priceMass π₀ (fun τ => E τ ∩
                {g | 2 * η ≤ (∑ j, π j * a τ j) + inner ℝ v g}) ≤ 1 / H) := by
  intro H A η q hH hA hη hη₁
  obtain ⟨n,hn,hSection⟩ := price_selected_law_dimension H A η q hH hA hη hη₁
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨R,hSamples⟩ := price_capped_samples k q (by omega) (2*H) A η (by linarith) hη
  refine ⟨R,?_⟩
  intro r N hr hN T _ π a E ha hE
  letI : TopologicalSpace T := ⊥
  letI : DiscreteTopology T := ⟨rfl⟩
  letI : MeasurableSpace T := ⊤
  letI : DiscreteMeasurableSpace T := ⟨fun _ => trivial⟩
  letI : BorelSpace T := ⟨borel_eq_top_of_discrete.symm⟩
  rcases price_dual_gaussian π a E H A η (by linarith) hη hN ha hE with h | h
  · left
    obtain ⟨u,hu⟩ := h
    change (∀ᵐ x ∂priceMeasure π N, 0 ≤ u x ∧ u x ≤ H) ∧
      (∫ x, u x ∂priceMeasure π N) = 1 ∧
      u =ᵐ[(priceMeasure π N).restrict {x | x.2 ∈ E x.1}ᶜ] 0 ∧
      (∀ j, 2*η ≤ ∫ x, a x.1 j*u x ∂priceMeasure π N) ∧
      (∀ j : Fin N, (∫ x, x.2 j*u x ∂priceMeasure π N) = 0) at hu
    obtain ⟨g,ρ,hρ,hρE,hρC,hρV,hρS⟩ :=
      hSection π a E ha hE u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2
    letI : IsProbabilityMeasure ρ := hρ
    let D : Set (T × Vec (k+1)) := {x | priceSectionValue x.2 g ∈ E x.1}
    have hD : MeasurableSet D := by
      have he : D = ⋃ τ, ({τ} : Set T) ×ˢ {x | priceSectionValue x g ∈ E τ} := by
        ext x
        simp [D]
      rw [he]
      exact MeasurableSet.iUnion fun τ => (measurableSet_singleton _).prod
        ((priceSection_measurable.comp (measurable_const.prodMk measurable_id)) (hE τ))
    let s (j : Fin q) (x : T × Vec (k+1)) := a x.1 j
    have hs (j : Fin q) : Measurable (s j) := (Measurable.of_discrete (f := fun t : T => a t j)).comp measurable_fst
    obtain ⟨X,hX,hZero⟩ := hSamples ρ Prod.snd continuous_snd hρC hρV s hs
      (fun j x => ha x.1 j) hρS D hD hρE r hr
    refine ⟨fun i => (X i).1,fun i => priceSectionValue (X i).2 g,hX.1,?_,hX.2⟩
    have hcoord (j : Fin (k+1)) : (∑ i, (X i).2 j) = 0 := by
      have h := congrArg (fun v : Vec (k+1) => v j) hZero
      simpa using h
    unfold priceSectionValue
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,hcoord,zero_smul,Finset.sum_const_zero]
  · exact Or.inr h

end Diffuse
