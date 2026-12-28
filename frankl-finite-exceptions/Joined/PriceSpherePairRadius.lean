module

public import Joined.PriceRadialLaw
public import Joined.PriceRadiusJacobian
public import Joined.PriceSphereProjectionDensity

@[expose] public section

/-! Distribution of the radius of the sum of two uniform unit directions. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

def priceSphereSum {n : ℕ} (μ : Measure (Vec n)) : Measure (Vec n) :=
  (μ.prod μ).map (fun p : Vec n × Vec n => p.1+p.2)

instance priceSphereSum_probability {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (priceSphereSum μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem price_sphere_sum_invariant {n : ℕ} (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    (priceSphereSum (priceSphereLaw n)).map R = priceSphereSum (priceSphereLaw n) := by
  let σ := priceSphereLaw n
  let S (p : Vec n × Vec n) := p.1+p.2
  let f := Prod.map R R
  have hS : Measurable S := by unfold S; fun_prop
  have hf : Measurable f := R.continuous.measurable.prodMap R.continuous.measurable
  have hEq : R ∘ S = S ∘ f := by funext p; exact R.map_add p.1 p.2
  change ((σ.prod σ).map S).map R = (σ.prod σ).map S
  rw [Measure.map_map R.continuous.measurable hS,hEq,← Measure.map_map hS hf]
  change ((σ.prod σ).map (Prod.map R R)).map S = _
  rw [← Measure.map_prod_map σ σ R.continuous.measurable R.continuous.measurable,
    (priceSphereLaw_invariant R).map_eq]

theorem price_sphere_pair_inner_law (n : ℕ) :
    let σ := priceSphereLaw (n+1)
    (σ.prod σ).map (fun p : Vec (n+1) × Vec (n+1) => ⟪p.1,p.2⟫) =
      σ.map (fun x => x 0) := by
  intro σ
  let e : Vec (n+1) := PiLp.single 2 0 (1:ℝ)
  have he : ‖e‖ = 1 := by unfold e; rw [PiLp.norm_single]; norm_num
  have he' (x : Vec (n+1)) : ⟪e,x⟫ = x 0 := by
    rw [PiLp.inner_apply]
    simp [e,PiLp.single_apply,ite_mul,Finset.sum_ite_eq']
  let f (p : Vec (n+1) × Vec (n+1)) := ⟪p.1,p.2⟫
  have hf : Measurable f := by unfold f; fun_prop
  have hE : Measurable (fun x : Vec (n+1) => x 0) := by fun_prop
  ext A hA
  rw [Measure.map_apply hf hA,Measure.prod_apply (hf hA),Measure.map_apply hE hA]
  have h : (fun x => σ (Prod.mk x ⁻¹' (f ⁻¹' A))) =ᵐ[σ]
      (fun _ => σ ((fun x : Vec (n+1) => x 0) ⁻¹' A)) := by
    filter_upwards [priceSphereLaw_ae_unit (N := n+1) (Nat.succ_pos n)] with x hx
    have hMap := priceSphereLaw_projection_eq x e (hx.trans he.symm)
    have hEval := congrArg (fun μ : Measure ℝ => μ A) hMap
    change (σ.map (fun v => ⟪x,v⟫)) A = (σ.map (fun v => ⟪e,v⟫)) A at hEval
    have hm (u : Vec (n+1)) : Measurable (fun v : Vec (n+1) => ⟪u,v⟫) :=
      (innerSL ℝ u).continuous.measurable
    rw [Measure.map_apply (hm x) hA,Measure.map_apply (hm e) hA] at hEval
    have hpre : Prod.mk x ⁻¹' (f ⁻¹' A) = (fun v => ⟪x,v⟫) ⁻¹' A := rfl
    have hpre' : (fun v => ⟪e,v⟫) ⁻¹' A = (fun v : Vec (n+1) => v 0) ⁻¹' A := by
      ext v
      simp only [Set.mem_preimage,he']
    rwa [hpre',← hpre] at hEval
  rw [lintegral_congr_ae h,lintegral_const,measure_univ,mul_one]

theorem price_sphere_sum_radius_apply (n : ℕ) (hn : 2 ≤ n)
    (A : Set ℝ) (hA : MeasurableSet A) :
    ((priceSphereSum (priceSphereLaw (n+1))).map norm) A =
      ∫⁻ r in A ∩ Ioo (0:ℝ) 2, ENNReal.ofReal r *
        (ENNReal.ofReal (priceGaussianFactor^(n+1)*
          (Real.sqrt (1-(priceRadiusInverse r)^2))^(n-2))*priceRadialIntegral n) := by
  let σ := priceSphereLaw (n+1)
  let F (p : Vec (n+1) × Vec (n+1)) := ⟪p.1,p.2⟫
  have hF : Measurable F := by unfold F; fun_prop
  have hR : Measurable pricePairRadius := by unfold pricePairRadius; fun_prop
  have hUnit := priceSphereLaw_ae_unit (N := n+1) (Nat.succ_pos n)
  have hNorm : (fun p : Vec (n+1) × Vec (n+1) => ‖p.1+p.2‖) =ᵐ[σ.prod σ] pricePairRadius ∘ F := by
    have h₁ : ∀ᵐ p : Vec (n+1) × Vec (n+1) ∂σ.prod σ, ‖p.1‖ = 1 :=
      (measurePreserving_fst (μ := σ) (ν := σ)).quasiMeasurePreserving.ae hUnit
    have h₂ : ∀ᵐ p : Vec (n+1) × Vec (n+1) ∂σ.prod σ, ‖p.2‖ = 1 :=
      (measurePreserving_snd (μ := σ) (ν := σ)).quasiMeasurePreserving.ae hUnit
    filter_upwards [h₁,h₂] with p hp₁ hp₂
    have hSq := norm_add_sq_real p.1 p.2
    change ‖p.1‖ = 1 at hp₁
    change ‖p.2‖ = 1 at hp₂
    rw [hp₁,hp₂] at hSq
    change ‖p.1+p.2‖ = Real.sqrt (2+2*⟪p.1,p.2⟫)
    rw [← Real.sqrt_sq (norm_nonneg (p.1+p.2)),hSq]
    congr 1
    ring
  rw [priceSphereSum,Measure.map_map continuous_norm.measurable (by fun_prop)]
  change ((σ.prod σ).map (fun p : Vec (n+1) × Vec (n+1) => ‖p.1+p.2‖)) A = _
  rw [Measure.map_congr hNorm,← Measure.map_map hR hF,show (σ.prod σ).map F = σ.map (fun x => x 0) from
      price_sphere_pair_inner_law n,Measure.map_apply hR hA,
    priceSphereLaw_coordinate_density n hn _ (hR hA)]
  exact price_pairRadius_pushforward _ A hA

end Diffuse
