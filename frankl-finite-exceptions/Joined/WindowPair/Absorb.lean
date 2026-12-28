module

public import Joined.WindowHomogeneous.PairAlgebra
public import Joined.WindowPair.TrialGain

@[expose] public section

/-! The end of the proof of Proposition 17.1: from 17.2, (17.1), the claim and the bound of
the score at the cutoff follows `H₂ ≤ C(𝔭+δ𝖦)`. The steps are hypotheses here. -/

universe v w

namespace WindowPair

open MeasureTheory ProbabilityTheory

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]

/-- The steps of §17 for one pair of rows. `Z`, `Z'`, `W = Z^T`, `S`, `V(U) = g(u)`,
`u` the data `𝒰`, `H = H₂`, `p = 𝔭`. -/
structure PairSteps (P : Measure Ω) (u : Ω → U) (g : U → ℝ) (S Z Z' W : Ω → ℝ)
    (B C δ τ H p : ℝ) : Prop where
  mu : Measurable u
  mg : Measurable g
  mS : Measurable S
  mZ : Measurable Z
  mZ' : Measurable Z'
  mW : Measurable W
  bg : ∀ y, |g y| ≤ B
  bS : ∀ x, |S x| ≤ B
  bZ : ∀ x, |Z x| ≤ B
  bZ' : ∀ x, |Z' x| ≤ B
  bW : ∀ x, |W x| ≤ B
  /-- `EZ² = H₂`. -/
  sq : ∫ x, Z x^2 ∂P = H
  /-- (17.1). -/
  split : ∫ x, (S x-g (u x)-Z x-W x)^2 ∂P ≤ C*τ
  /-- the claim, squares. -/
  sqW : ∫ x, W x^2 ∂P ≤ H+C*τ
  /-- the claim, cross term. -/
  cross : |(∫ x, Z x*W x ∂P)-∫ x, Z x*Z' x ∂P| ≤ C*(τ+Real.sqrt (τ*H))
  /-- 17.2, first part. -/
  cov : |∫ x, Z x*Z' x ∂P| ≤ H/1000+C*p
  /-- 17.2, second part, in dual form. -/
  proj : ∀ ψ : U → ℝ, Measurable ψ → (∀ y, |ψ y| ≤ 2*B) → |∫ x, Z x*ψ (u x) ∂P| ≤
    ((1/2+1/100)*Real.sqrt H+C*Real.sqrt p)*Real.sqrt (∫ x, ψ (u x)^2 ∂P)
  /-- the score at the cutoff. -/
  excess : ∫ x, (max (|S x-g (u x)|-2*δ) 0)^2 ∂P ≤ C*τ

theorem memLp_of_abs_le {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : MemLp f 2 P :=
  MemLp.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

/-- `2√(aτ) ≤ εa+τ/ε`. -/
theorem two_sqrt_le {a t ε : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hε : 0 < ε) :
    2*(Real.sqrt a*Real.sqrt t) ≤ ε*a+t/ε := by
  have h := sq_nonneg (ε*Real.sqrt a-Real.sqrt t)
  have h₁ := Real.sq_sqrt ha
  have h₂ := Real.sq_sqrt ht
  have : 2*ε*(Real.sqrt a*Real.sqrt t) ≤ ε*(ε*a+t/ε) := by
    have : ε*(ε*a+t/ε) = ε^2*a+t := by field_simp
    rw [this]; nlinarith
  have h₃ : ε*(2*(Real.sqrt a*Real.sqrt t)) ≤ ε*(ε*a+t/ε) := by linarith
  exact le_of_mul_le_mul_left h₃ hε

variable {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → U} {g : U → ℝ}
  {S Z Z' W : Ω → ℝ} {B C δ τ H p : ℝ}

theorem pair_moments (hC : 1 ≤ C) (hτ : 0 ≤ τ)
    (h : PairSteps P u g S Z Z' W B C δ τ H p) :
    (∫ x, (S x-g (u x))^2 ∂P) ≤
      2*H+2*(∫ x, Z x*Z' x ∂P)+(H/1000+9006*C^2*τ) ∧
    H+(∫ x, Z x*Z' x ∂P)-(H/1000+9006*C^2*τ) ≤ ∫ x, (S x-g (u x))*Z x ∂P := by
  have hC₀ : 0 ≤ C := by linarith
  have hH : 0 ≤ H := h.sq ▸ integral_nonneg fun x => sq_nonneg _
  have hmg : Measurable (fun x => g (u x)) := h.mg.comp h.mu
  have hY := h.mS.sub hmg
  have hE := (hY.sub h.mZ).sub h.mW
  have lZ : MemLp Z 2 P := memLp_of_abs_le h.mZ h.bZ
  have lW : MemLp W 2 P := memLp_of_abs_le h.mW h.bW
  have lS : MemLp S 2 P := memLp_of_abs_le h.mS h.bS
  have lg : MemLp (fun x => g (u x)) 2 P := memLp_of_abs_le hmg fun x => h.bg (u x)
  let Y (x : Ω) := S x-g (u x)
  let E (x : Ω) := S x-g (u x)-Z x-W x
  have lY : MemLp Y 2 P := lS.sub lg
  have lE : MemLp E 2 P := (lY.sub lZ).sub lW
  set a := Real.sqrt H with ha
  set t := Real.sqrt τ with ht
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have haa : a^2 = H := Real.sq_sqrt hH
  have htt : t^2 = τ := Real.sq_sqrt hτ
  have hE₂ : Real.sqrt (∫ x, E x^2 ∂P) ≤ C*t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,h.split.trans ?_⟩
    rw [mul_pow,htt]; exact mul_le_mul_of_nonneg_right (by nlinarith) hτ
  have hZ₂ : Real.sqrt (∫ x, Z x^2 ∂P) = a := by rw [h.sq]
  have hW₂ : Real.sqrt (∫ x, W x^2 ∂P) ≤ a+C*t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,h.sqW.trans ?_⟩
    have : (a+C*t)^2 = H+2*(a*(C*t))+C^2*τ := by rw [← haa,← htt]; ring
    rw [this]
    have h₁ : 0 ≤ a*(C*t) := by positivity
    have h₂ : C*τ ≤ C^2*τ := mul_le_mul_of_nonneg_right (by nlinarith) hτ
    linarith
  have hZE : |∫ x, Z x*E x ∂P| ≤ a*(C*t) := by
    refine (abs_integral_mul_le lZ lE).trans ?_
    rw [hZ₂]; exact mul_le_mul_of_nonneg_left hE₂ ha₀
  have hWE : |∫ x, W x*E x ∂P| ≤ (a+C*t)*(C*t) :=
    (abs_integral_mul_le lW lE).trans (mul_le_mul hW₂ hE₂ (Real.sqrt_nonneg _) (by positivity))
  have hsq : Real.sqrt (τ*H) = t*a := Real.sqrt_mul hτ H
  have hcr := h.cross
  rw [hsq] at hcr
  set z := ∫ x, Z x*Z' x ∂P
  set y := ∫ x, Z x*W x ∂P
  have hcr' := abs_le.mp hcr
  have hZE' := abs_le.mp hZE
  have hWE' := abs_le.mp hWE
  have iZZ : Integrable (fun x => Z x^2) P := lZ.integrable_sq
  have iWW : Integrable (fun x => W x^2) P := lW.integrable_sq
  have iEE : Integrable (fun x => E x^2) P := lE.integrable_sq
  have iZW : Integrable (fun x => Z x*W x) P := lZ.integrable_mul lW
  have iZE : Integrable (fun x => Z x*E x) P := lZ.integrable_mul lE
  have iWE : Integrable (fun x => W x*E x) P := lW.integrable_mul lE
  have hYY : (∫ x, Y x^2 ∂P) = H+(∫ x, W x^2 ∂P)+(∫ x, E x^2 ∂P)+2*y+
      2*(∫ x, Z x*E x ∂P)+2*∫ x, W x*E x ∂P := by
    have he : (fun x => Y x^2) = fun x => ((((Z x^2+W x^2)+E x^2)+2*(Z x*W x))+
        2*(Z x*E x))+2*(W x*E x) := by funext x; simp only [Y,E]; ring
    have i₁ : Integrable (fun x => Z x^2+W x^2) P := iZZ.add iWW
    have i₂ : Integrable (fun x => (Z x^2+W x^2)+E x^2) P := i₁.add iEE
    have j₁ : Integrable (fun x => 2*(Z x*W x)) P := iZW.const_mul _
    have j₂ : Integrable (fun x => 2*(Z x*E x)) P := iZE.const_mul _
    have j₃ : Integrable (fun x => 2*(W x*E x)) P := iWE.const_mul _
    have i₃ : Integrable (fun x => ((Z x^2+W x^2)+E x^2)+2*(Z x*W x)) P := i₂.add j₁
    have i₄ : Integrable (fun x => (((Z x^2+W x^2)+E x^2)+2*(Z x*W x))+2*(Z x*E x)) P :=
      i₃.add j₂
    rw [he,integral_add i₄ j₃,integral_add i₃ j₂,integral_add i₂ j₁,integral_add i₁ iEE,
      integral_add iZZ iWW,integral_const_mul,integral_const_mul,integral_const_mul,h.sq]
  have hYZ : (∫ x, Y x*Z x ∂P) = H+y+∫ x, Z x*E x ∂P := by
    have he : (fun x => Y x*Z x) = fun x => (Z x^2+Z x*W x)+Z x*E x := by
      funext x; simp only [Y,E]; ring
    have i₁ : Integrable (fun x => Z x^2+Z x*W x) P := iZZ.add iZW
    rw [he,integral_add i₁ iZE,integral_add iZZ iZW,h.sq]
  -- one error term for all
  let e := H/1000+9006*C^2*τ
  have hat : 6*C*(a*t) ≤ H/1000+9000*C^2*τ := by
    rw [← haa,← htt]; nlinarith [sq_nonneg (a-3000*(C*t))]
  have hCτ : C*τ ≤ C^2*τ := mul_le_mul_of_nonneg_right (by nlinarith) hτ
  have hct : (C*t)*(C*t) = C^2*τ := by rw [← htt]; ring
  have hat₀ : 0 ≤ a*t := mul_nonneg ha₀ ht₀
  have hCat : 0 ≤ C*(a*t) := mul_nonneg hC₀ hat₀
  have hYb : (∫ x, Y x^2 ∂P) ≤ 2*H+2*z+e := by
    rw [hYY]
    have h₁ := h.sqW
    have h₂ : (∫ x, E x^2 ∂P) ≤ C*τ := h.split
    have h₃ : (a+C*t)*(C*t) = C*(a*t)+C^2*τ := by rw [← hct]; ring
    have h₄ : a*(C*t) = C*(a*t) := by ring
    have h₅ : C*(τ+t*a) = C*τ+C*(a*t) := by ring
    rw [h₃] at hWE'; rw [h₄] at hZE'; rw [h₅] at hcr'
    simp only [e]
    linarith [hcr'.2,hZE'.2,hWE'.2]
  have hYZb : H+z-e ≤ ∫ x, Y x*Z x ∂P := by
    rw [hYZ]
    have h₄ : a*(C*t) = C*(a*t) := by ring
    have h₅ : C*(τ+t*a) = C*τ+C*(a*t) := by ring
    rw [h₄] at hZE'; rw [h₅] at hcr'
    have : 0 ≤ C^2*τ := by positivity
    simp only [e]
    linarith [hcr'.1,hZE'.1]
  exact ⟨hYb,hYZb⟩

theorem pair_upper (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hτp : τ ≤ p)
    (h : PairSteps P u g S Z Z' W B C δ τ H p) :
    (∫ x, (S x-g (u x))*Z x ∂P) ≤
      Real.sqrt (∫ x, (S x-g (u x))^2 ∂P)*((1/2+1/100)*Real.sqrt H+C*Real.sqrt p)+
        9006*C^2*Real.sqrt (H*(p+δ*trialGain S u P)) := by
  have hC₀ : 0 ≤ C := by linarith
  have hG := trialGain_nonneg S u P
  set G := trialGain S u P
  have hp : 0 ≤ p := hτ.trans hτp
  have hH : 0 ≤ H := h.sq ▸ integral_nonneg fun x => sq_nonneg _
  have hCτ : C*τ ≤ C^2*τ := mul_le_mul_of_nonneg_right (by nlinarith) hτ
  have lZ : MemLp Z 2 P := memLp_of_abs_le h.mZ h.bZ
  have lS : MemLp S 2 P := memLp_of_abs_le h.mS h.bS
  let Y (x : Ω) := S x-g (u x)
  set a := Real.sqrt H with ha
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hZ₂ : Real.sqrt (∫ x, Z x^2 ∂P) = a := by rw [h.sq]
  -- the conditional mean
  let ψ (y : U) := condMean S u P B y-g y
  have hψm : Measurable ψ := condMean_measurable.sub h.mg
  obtain ⟨x₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (h.bS x₀)
  have hψb (y) : |ψ y| ≤ 2*B := by
    have := abs_sub (condMean S u P B y) (g y)
    have := condMean_abs (S := S) (u := u) (P := P) hB₀ y; have := h.bg y
    simp only [ψ]; linarith
  let D (x : Ω) := S x-condMean S u P B (u x)
  have hcm : Measurable (fun x => condMean S u P B (u x)) := condMean_measurable.comp h.mu
  have lD : MemLp D 2 P :=
    lS.sub (memLp_of_abs_le hcm fun x => condMean_abs hB₀ (u x))
  have lψ : MemLp (fun x => ψ (u x)) 2 P := memLp_of_abs_le (hψm.comp h.mu) fun x => hψb (u x)
  have hsplit : (∫ x, Y x*Z x ∂P) = (∫ x, D x*Z x ∂P)+∫ x, Z x*ψ (u x) ∂P := by
    have i₁ : Integrable (fun x => D x*Z x) P := lD.integrable_mul lZ
    have i₂ : Integrable (fun x => Z x*ψ (u x)) P := lZ.integrable_mul lψ
    rw [← integral_add i₁ i₂]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [Y,D,ψ]; ring)
  have hres := residual_le (P := P) h.mS h.mu h.mg h.bS h.bg hδ
  have hD₂ : Real.sqrt (∫ x, D x^2 ∂P) ≤ 4*C*Real.sqrt (p+δ*G) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hres.trans ?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have h₁ := h.excess
    have h₂ : 0 ≤ δ*G := mul_nonneg hδ hG
    have h₃ : C*τ ≤ C^2*p := hCτ.trans (mul_le_mul_of_nonneg_left hτp (sq_nonneg _))
    have h₄ : δ*G ≤ C^2*(δ*G) := le_mul_of_one_le_left h₂ (by nlinarith)
    change 8*δ*G+_ ≤ _
    have h₅ : 0 ≤ C^2*(δ*G) := by positivity
    have h₆ : 0 ≤ C^2*p := by positivity
    calc
      _ ≤ 8*(δ*G)+16*(C*τ) := by linarith
      _ ≤ 8*(C^2*(δ*G))+16*(C^2*p) := by linarith
      _ ≤ _ := by linarith
  have hψY : Real.sqrt (∫ x, ψ (u x)^2 ∂P) ≤ Real.sqrt (∫ x, Y x^2 ∂P) :=
    Real.sqrt_le_sqrt (condMean_sub_sq_le (P := P) h.mS h.mu h.mg h.bS h.bg)
  set w₁ := (1/2+1/100)*a+C*Real.sqrt p with hw
  have hw₀ : 0 ≤ w₁ := by positivity
  have hup : (∫ x, Y x*Z x ∂P) ≤
      Real.sqrt (∫ x, Y x^2 ∂P)*w₁+9006*C^2*Real.sqrt (H*(p+δ*G)) := by
    rw [hsplit]
    have h₁ := (le_abs_self _).trans (abs_integral_mul_le lD lZ)
    have h₂ := (le_abs_self _).trans (h.proj ψ hψm hψb)
    rw [hZ₂] at h₁
    have h₃ : Real.sqrt (∫ x, D x^2 ∂P)*a ≤ 9006*C^2*Real.sqrt (H*(p+δ*G)) := by
      rw [Real.sqrt_mul hH]
      calc
        _ ≤ 4*C*Real.sqrt (p+δ*G)*a := mul_le_mul_of_nonneg_right hD₂ ha₀
        _ = (4*C)*(a*Real.sqrt (p+δ*G)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h₄ : w₁*Real.sqrt (∫ x, ψ (u x)^2 ∂P) ≤ Real.sqrt (∫ x, Y x^2 ∂P)*w₁ := by
      rw [mul_comm w₁]; exact mul_le_mul_of_nonneg_right hψY hw₀
    rw [← ha,← hw] at h₂
    linarith
  exact hup

theorem pair_gain_steps {C : ℝ} (hC : 1 ≤ C) : ∃ C' : ℝ, 0 < C' ∧
    ∀ {Ω : Type v} {U : Type w} [MeasurableSpace Ω] [MeasurableSpace U] (P : Measure Ω)
      [IsProbabilityMeasure P] (u : Ω → U) (g : U → ℝ) (S Z Z' W : Ω → ℝ) (B δ τ H p : ℝ),
      0 ≤ δ → 0 ≤ τ → τ ≤ p → PairSteps P u g S Z Z' W B C δ τ H p →
      H ≤ C'*(p+δ*trialGain S u P) := by
  obtain ⟨C₁,hC₁,hab⟩ := WindowHomogeneous.pair_absorb (C := 9006*C^2) (by nlinarith)
  refine ⟨2*C₁,by positivity,?_⟩
  intro Ω U _ _ P _ u g S Z Z' W B δ τ H p hδ hτ hτp h
  have hC₀ : 0 ≤ C := by linarith
  have hG := trialGain_nonneg S u P
  have hp : 0 ≤ p := hτ.trans hτp
  have hH : 0 ≤ H := h.sq ▸ integral_nonneg fun x => sq_nonneg _
  have h₂ : 0 ≤ δ*trialGain S u P := mul_nonneg hδ hG
  have hKC : C*p ≤ 9006*C^2*p := mul_le_mul_of_nonneg_right (by nlinarith) hp
  have hKτ : 9006*C^2*τ ≤ 9006*C^2*p := mul_le_mul_of_nonneg_left hτp (by positivity)
  have hKp : C*Real.sqrt p ≤ 9006*C^2*Real.sqrt p :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  obtain ⟨hYb,hYZb⟩ := pair_moments hC hτ h
  have hfin := hab H (∫ x, Z x*Z' x ∂P) (Real.sqrt (∫ x, (S x-g (u x))^2 ∂P))
    ((1/2+1/100)*Real.sqrt H+C*Real.sqrt p) p (p+δ*trialGain S u P)
    (H/1000+9006*C^2*τ) (∫ x, (S x-g (u x))*Z x ∂P) hH
    (Real.sqrt_nonneg _) (by positivity) hp (by positivity)
    (by rw [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]; exact hYb) hYZb
    (h.cov.trans (by linarith)) (by linarith) (by linarith) (pair_upper hC hδ hτ hτp h)
  refine hfin.trans ?_
  have : 0 ≤ C₁*(δ*trialGain S u P) := by positivity
  linarith

end WindowPair
