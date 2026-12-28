module

public import Joined.PairFiniteInputs
public import Joined.TrialSampleDesign

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem pair_allowed_finite (M decay L D : ℝ) (hL : 0 ≤ L) (hD : 1 ≤ D) :
    ∃ J H C₂ : ℝ, ∀ {Ω : Type*} (designs : Finset Ω)
    (mass : Ω → ℝ) (hmass : ∀ x ∈ designs, 0 ≤ mass x) (hunit : ∑ x ∈ designs, mass x = 1)
    (α β : Ω → Type) [∀ x, Fintype (α x)] [∀ x, Fintype (β x)]
    [∀ x, DecidableEq (α x)] [∀ x, DecidableEq (β x)]
    (A₁ A₂ : ∀ x, Finset (α x)) (B₁ B₂ : ∀ x, Finset (β x))
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f g₀ : ∀ x, ℤ → Finset (α x) → Finset (β x) → Bool)
    (c₁ : ∀ x, α x → ℝ) (c₂ : ∀ x, β x → ℝ)
    (t₀ u₀ : Ω → ℝ) (P S r ε cap : ℝ) (hP : 1 ≤ P) (hS : 1 ≤ S)
    (hr : 3 ≤ r) (hε : 0 ≤ ε) (hSP : S ≤ P) (v : Ω → ℝ≥0) (weight : Ω → ℝ → ℝ → ℝ),
    let η := 1/(2*D)
    let upper x := pairSurvival (A₁ x) (A₂ x) (B₁ x) (B₂ x) l h (f x) (g₀ x)
    let K := P^2
    let C₀ := 8*L*J/η + 4*M*L^2 + 800*J/η^2
    let C₁ := 10*L*J/η
    let B := 8*L*H/η + 4*M*L^2 + 800*H/η^2 + 10*L*H/η
    let a := l+l
    let b := h+h
    let s (x : Ω) (z : ℤ) := ((A₁ x).card : ℤ)+(A₂ x).card+z
    let t (x : Ω) (z : ℤ) := ((B₁ x).card : ℤ)+(B₂ x).card-z
    let d (x : Ω) := trialSplitWeight (A₁ x) (A₂ x) (B₁ x) (B₂ x) (c₁ x) (c₂ x) P (weight x)
    let L₀ := max 1 M
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let R := 8 * (M * (4*L)^2)^4 + 128 * (M*2)^4 * Q / η^4
    let C := 1 + R
    let E₀ := 4*C₂*(S/K+(ε+1/K)*S/P)*S
    let ρ (z : ℤ) := D*(ε+(1+z.natAbs)/K)
    let moment (x : Ω) := 2^16 *
      (trialCutoffAverage (A₁ x) (B₁ x) l h (f x) (fun i => (i.natAbs : ℝ)^16) +
       trialCutoffAverage (A₂ x) (B₂ x) l h (g₀ x) (fun i => (i.natAbs : ℝ)^16))
    (∀ x ∈ designs, Disjoint (A₁ x) (A₂ x) ∧ Disjoint (B₁ x) (B₂ x) ∧
      TrialRankTest l h (A₁ x) (B₁ x) (f x) ∧ TrialRankTest l h (A₂ x) (B₂ x) (g₀ x) ∧
      (∑ i, c₁ x i) = 0 ∧ (∑ i, c₂ x i) = 0 ∧ AllowedWeight (weight x) ((contrastVariance (1/(r-1)) (v x)).toNNReal) M decay ∧
      (∀ i, |c₁ x i| ≤ L) ∧ (∀ i, |c₂ x i| ≤ L) ∧
      PairDesignSizes (Fintype.card (α x)) (A₁ x).card (A₂ x).card l h r (t₀ x) P D ε ∧
      PairDesignSizes (Fintype.card (β x)) (B₁ x).card (B₂ x).card (-h) (-l) r (u₀ x) P D ε ∧
      (∑ i, c₁ x i^2)+(∑ i, c₂ x i^2) ≤ r*S^2 ∧
      (v x:ℝ) = (1-1/r)*((∑ i, c₁ x i^2)+(∑ i, c₂ x i^2))/(r*P^2)) →
    (∑ x ∈ designs, mass x * moment x) ≤ cap*S^16 →
    let base (x : Ω) := trialCentralPrimitive (A₁ x) (A₂ x) (B₁ x) (B₂ x) l h
      (f x) (g₀ x) (c₁ x) (c₂ x) P (weight x)
    let W := fun x => (ℤ → TrialOrders (α x) (β x) → ℤ) × (ℤ → TrialOrders (α x) (β x) → ℤ)
    let valid := fun x (w : W x) =>
      (∀ z ∈ Icc a b, TrialReads (A₁ x) (B₁ x) true l h (s x z) (t x z) (f x) (w.1 z)) ∧
      (∀ z ∈ Icc a b, TrialReads (A₂ x) (B₂ x) false l h (s x z) (t x z) (g₀ x) (w.2 z))
    let mean := fun x (w : W x) =>
      let p (z : ℤ) (c : TrialOrders (α x) (β x)) :=
        let orders := trialOrdersAt (α x) (β x) (s x z) (t x z)
        let wt := fun o => d x z c o (w.1 z (c*o))
        ∑ o ∈ orders, if decide (z-w.1 z (c*o) ≤ w.2 z (c*o)) then trialMass orders wt o else 0
      base x +
        ∑ z ∈ Icc a b, 𝔼 c, p z c * (1-p z c)
    let E :=
      128*L₀*(C₂+64*C)*(S^2/K + ε*S^2/P + S^3/(K*P)) +
      (64*C*S^2/K + (C₀+C₁)*64^2*S^2/K +
        2*B*64*S^2/K + 2*B*64^2*S^3/(K*P) + E₀)
    0 ≤ J ∧ 0 ≤ H ∧ 0 ≤ C₂ ∧
    ∃ w : ∀ x, W x, (∀ x ∈ designs, valid x (w x)) ∧ ∃ μ : ℤ → ℝ,
      (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
      (∃ ν : Ω → ℤ → ℝ, (∀ x ∈ designs, (∀ i ∈ Icc a b, 0 ≤ ν x i) ∧
        (∑ i ∈ Icc a b, ν x i) = 1 ∧
        ∀ z ∈ Icc a b, (∑ i ∈ Icc z b, ν x i) ≤ upper x z) ∧
        ∀ i, μ i = ∑ x ∈ designs, mass x * ν x i) ∧
      (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ ∑ x ∈ designs, mass x * upper x z) ∧
      (∀ h : ℝ, 0 ≤ h → h ≤ 3 →
        (∑ i ∈ Icc a b, μ i * |(i : ℝ)|^h) ≤ (1+cap)*(192*(4*L₀))*S^h) ∧
      (∑ x ∈ designs, mass x * mean x (w x)) - (1+cap)*E ≤ ∑ i ∈ Icc a b, (i : ℝ) * μ i := by
  have hD' : 0 < D := by linarith
  have hη : 0 < 1/(2*D) := by positivity
  obtain ⟨J,H,C₂,law⟩ := trial_sample_design M decay L (2*D) D hL (by positivity) hD
  refine ⟨J,H,C₂,?_⟩
  intro Ω designs mass hmass hunit α β _ _ _ _ A₁ A₂ B₁ B₂ l h hl hh f g₀ c₁ c₂ t₀ u₀
    P S r ε cap hP hS hr hε hSP v weight η upper K C₀ C₁ B a b s t d L₀ Q R C E₀ ρ moment valid hmoment
  refine law designs mass hmass hunit α β A₁ A₂ B₁ B₂ l h hl hh upper f g₀ c₁ c₂ P η S r ε cap
    hP hη hS hr hε hSP (fun x => (contrastVariance (1/(r-1)) (v x)).toNNReal) weight ?_ hmoment
  intro x hx
  obtain ⟨hac,hbd,hf,hg,hc,hd,hq',hbc,hbd',h₁,h₂,hv,he⟩ := valid x hx
  obtain ⟨hu,heq,n₁,n₂,ha,hb,hs,ht⟩ :=
    pair_finite_inputs (A₁ x) (A₂ x) (B₁ x) (B₂ x) l h hl hh hac hbd (f x) (g₀ x) hf hg
      r P D ε S L (t₀ x) (u₀ x) (c₁ x) (c₂ x) (v x) h₁ h₂ hSP hbc hbd' hv he
  refine ⟨hac,hbd,hu,hf,hg,hc,hd,hq',n₁,n₂,ha,hb,?_,hs,ht⟩
  have hr₁ : 0 < r-1 := by linarith
  have hv₀ : 0 ≤ contrastVariance (1/(r-1)) (v x) := by unfold contrastVariance; positivity
  rw [Real.coe_toNNReal _ hv₀, heq,sub_self,abs_zero]
  dsimp only
  positivity

end Window.Pairs
