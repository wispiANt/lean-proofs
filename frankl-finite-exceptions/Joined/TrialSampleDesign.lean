module

public import Joined.TrialCentralPrimitive
public import Joined.TrialConditionalSecond
public import Joined.TrialDesignLoss
public import Joined.TrialDesignMixture
public import Joined.TrialSamplePair

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 6000000

theorem trial_sample_design (M decay L B₀ D : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B₀) (hD : 1 ≤ D) :
    ∃ J H C₂ : ℝ, ∀ {Ω : Type*} (designs : Finset Ω)
    (mass : Ω → ℝ) (hmass : ∀ x ∈ designs, 0 ≤ mass x) (hunit : ∑ x ∈ designs, mass x = 1)
    (α β : Ω → Type) [∀ x, Fintype (α x)] [∀ x, Fintype (β x)]
    [∀ x, DecidableEq (α x)] [∀ x, DecidableEq (β x)]
    (A₁ A₂ : ∀ x, Finset (α x)) (B₁ B₂ : ∀ x, Finset (β x))
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (upper : Ω → ℤ → ℝ≥0)
    (f g₀ : ∀ x, ℤ → Finset (α x) → Finset (β x) → Bool)
    (c₁ : ∀ x, α x → ℝ) (c₂ : ∀ x, β x → ℝ)
    (P η S r ε cap : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hS : 1 ≤ S)
    (hr : 3 ≤ r) (hε : 0 ≤ ε) (hSP : S ≤ P) (v : Ω → ℝ≥0) (weight : Ω → ℝ → ℝ → ℝ),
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
    (∀ x ∈ designs, Disjoint (A₁ x) (A₂ x) ∧ Disjoint (B₁ x) (B₂ x) ∧ Antitone (upper x) ∧
      TrialRankTest l h (A₁ x) (B₁ x) (f x) ∧ TrialRankTest l h (A₂ x) (B₂ x) (g₀ x) ∧
      (∑ i, c₁ x i) = 0 ∧ (∑ i, c₂ x i) = 0 ∧ AllowedWeight (weight x) (v x) M decay ∧
      ∃ n₁ n₂, TrialMargins (Fintype.card (α x)) n₁ (A₁ x).card (A₂ x).card l h η P ∧
      TrialMargins (Fintype.card (β x)) n₂ (B₁ x).card (B₂ x).card (-h) (-l) η P ∧
      |(2/r)*(∑ i, c₁ x i^2)/P^2 + (2/r)*(∑ i, c₂ x i^2)/P^2 - v x| ≤ S/K+ρ 0*S/P ∧
      (∀ z ∈ Icc a b, ρ z ≤ 1/2 ∧
        TrialSampling (c₁ x) (A₁ x).card (((A₂ x).card : ℤ)+z).toNat r (ρ z) P L S B₀ ∧
        TrialSampling (c₂ x) (B₁ x).card (((B₂ x).card : ℤ)-z).toNat r (ρ z) P L S B₀) ∧
      ∀ z ∈ Icc a b, (𝔼 p : TrialOrders (α x) (β x),
        trialPartitionBit (A₁ x) (A₂ x) (B₁ x) (B₂ x) l h z (f x) (g₀ x)
          ((trialFront (α x) (s x z)).map p.1.toEmbedding)
          ((trialFront (β x) (t x z)).map p.2.toEmbedding)) ≤ upper x z) →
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
  obtain ⟨J,H,C₂,hpair⟩ := trial_sample_pair M decay L B₀ D hL hB hD
  refine ⟨J,H,C₂,?_⟩
  intro Ω designs mass hmass hunit α β _ _ _ _ A₁ A₂ B₁ B₂ l h hl hh upper f g₀ c₁ c₂
    P η S r ε cap hP hη hS hr hε hSP v weight K C₀ C₁ B a b s t d L₀ Q R C E₀ ρ moment
    hdata hbudget base W valid mean E
  have hn : designs.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hunit
    exact zero_ne_one hunit
  obtain ⟨x₀,hx₀⟩ := hn
  obtain ⟨_,_,_,_,_,_,_,hw₀,_⟩ := hdata x₀ hx₀
  obtain ⟨hJ,hH,h₂,_⟩ := hpair _ _ hw₀
  refine ⟨hJ,hH,h₂,?_⟩
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hw₀.2.2.2.2.2.1 0 (by decide) 0 0)
  have hp : 0 < P := by linarith
  have hS' : 0 < S := by linarith
  have hk : 0 < K := by unfold K; positivity
  have hD' : 0 < D := by linarith
  have h₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have h₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hB' : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C R Q; positivity
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  have hL' : 0 ≤ L₀ := by linarith
  have hρ : 0 ≤ ρ 0 := by unfold ρ; positivity
  have hE₀ : 0 ≤ E₀ := by unfold E₀; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine trial_design_mixture designs mass moment W valid mean (fun x z => upper x z)
    a b S cap (192*(4*L₀)) E hmass hunit ?_ hS (by linarith) hE hbudget ?_
  · intro x hx
    obtain ⟨_,_,_,hf,hg,_,_,_,_,_,ha,hb,_⟩ := hdata x hx
    obtain ⟨_,_,_,_,_,_,_⟩ := ha
    obtain ⟨_,_,_,_,_,_,_⟩ := hb
    have hfit (i) (hi : i ∈ Icc l h) : TrialFits (A₁ x) (B₁ x) i ∧ TrialFits (A₂ x) (B₂ x) i := by
      rw [mem_Icc] at hi
      unfold TrialFits
      split <;> simp only [card_sdiff_of_subset (subset_univ _),card_univ] <;> omega
    have hm₁ := (trial_conditional_second l h hl hh _ _ _ (fun i hi => (hfit i hi).1) hf S hS).1
    have hm₂ := (trial_conditional_second l h hl hh _ _ _ (fun i hi => (hfit i hi).2) hg S hS).1
    exact mul_nonneg (by norm_num) (add_nonneg hm₁ hm₂)
  intro x hx A hA hmom
  obtain ⟨hac,hbd,hupper,hf,hg,hc,hd,hv,n₁,n₂,ha,hb,hvar,hs,ht⟩ := hdata x hx
  obtain ⟨T,U,hT,hU,hend,X,Y,hX,hY,μ,hμ,hunit',htail,habs,hmean⟩ :=
    (hpair _ _ hv).2.2.2 _ _ _ _ hac hbd l h hl hh _ hupper _ _ hf hg _ _ hc hd P η hP hη n₁ n₂ ha hb
      S A hS hA r ε hr hε hSP hvar hs hmom ht
  refine ⟨(X,Y),⟨hX,hY⟩,μ,hμ,hunit',htail,?_,?_⟩
  · rw [mul_assoc (192:ℝ)]
    exact habs
  obtain ⟨hx₁,hx₂,hxy⟩ := hend (c₁ x) (c₂ x) P (weight x)
  have he := trial_central_primitive _ _ _ _ hac hbd l h hl hh _ _ T U hT hU
    (c₁ x) (c₂ x) P (weight x) hx₁ hx₂ hxy
  have hcost := trial_design_loss A L₀ C C₀ C₁ C₂ B 0 0
    (S^2/K + ε*S^2/P + S^3/(K*P)) (S^2/K) (S^3/(K*P)) hA hL' hC h₀ h₁ h₂ hB'
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  have hrem : E₀ ≤ A^2*E₀ := le_mul_of_one_le_left hE₀ (by nlinarith)
  refine le_trans ?_ hmean
  let gain :=
      let p (z : ℤ) (c : TrialOrders (α x) (β x)) :=
        let orders := trialOrdersAt (α x) (β x) (s x z) (t x z)
        let wt := fun o => d x z c o (X z (c*o))
        ∑ o ∈ orders, if decide (z-X z (c*o) ≤ Y z (c*o)) then trialMass orders wt o else 0
      ∑ z ∈ Icc a b, 𝔼 c, p z c * (1-p z c)
  change base x + gain - A^2*E ≤ (𝔼 o, trialCentralWeight (A₁ x) (A₂ x) (B₁ x) (B₂ x)
    (trialPotential (c₁ x) (c₂ x) P (weight x) (T o + U o)) o) + gain -
    128*A*L₀*(C₂+64*A*C)*(S^2/K + ε*S^2/P + S^3/(K*P)) -
    (64*A*C*S^2/K + (C₀+C₁)*(64*A)^2*S^2/K +
      2*B*(64*A)*S^2/K + 2*B*(64*A)^2*S^3/(K*P) + E₀)
  rw [← he]
  unfold E base
  linear_combination hcost + hrem

end Window.Pairs
