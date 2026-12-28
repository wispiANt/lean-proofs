module

public import Joined.TripleBiasCommonComparison
public import Joined.TripleClipLaw
public import Joined.TripleCutoffDistribution
public import Joined.TripleDesignMixture
public import Joined.TripleDesignSizes
public import Joined.TripleDesignVariance
public import Joined.TripleExtendLaw
public import Joined.TripleGroupDraws
public import Joined.TripleNestedScore
public import Joined.TriplePartitionMean
public import Joined.TriplePartitionMoment

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

theorem triple_bias_conditional_law (L J d₀ : ℝ) (hL : 0 ≤ L) (hJ : 1 ≤ J) (hd₀ : 0 < d₀) :
    ∃ W M : ℝ, 0 ≤ W ∧ 1 ≤ M ∧ ∀ {Ω : Type*} (s : Finset Ω) (mass : Ω → ℝ)
    (_ : ∀ x ∈ s, 0 ≤ mass x) (_ : ∑ x ∈ s, mass x = 1)
    (α β : Ω → Type) [∀ x, Fintype (α x)] [∀ x, Fintype (β x)]
    [∀ x, DecidableEq (α x)] [∀ x, DecidableEq (β x)]
    (A C E : ∀ x, Finset (α x)) (B D F : ∀ x, Finset (β x))
    (l h : ℤ) (_ : l ≤ 0) (_ : 0 ≤ h) (_ : l+3*h ≤ 0)
    (f g k : ∀ x, ℤ → Finset (α x) → Finset (β x) → Bool)
    (c : ∀ x, α x → ℝ) (d : ∀ x, β x → ℝ)
    (r P H : ℝ) (_ : 1 ≤ P) (t u : Ω → ℝ) (v : Ω → ℝ≥0) (e : Ω → ℝ),
    let lo := l+l+l
    let hi := h+h+h
    let j x := triplePartitionTest (A x) (C x) (B x) (D x) l h (f x) (g x)
    let X x := A x ∪ C x
    let U x := B x ∪ D x
    let b x := triplePartitionTest (X x) (E x) (U x) (F x) (l+l) (h+h) (j x) (tripleExtend l h (k x))
    let survival x i := trialAtRank (X x ∪ E x) (U x ∪ F x) i (fun Y V => if b x i Y V then 1 else 0)
    let ψ (i : ℤ) := (i.natAbs:ℝ)^16
    let m x := trialCutoffAverage (A x) (B x) l h (f x) ψ + trialCutoffAverage (C x) (D x) l h (g x) ψ +
      trialCutoffAverage (E x) (F x) l h (k x) ψ + Real.exp (6*e x)*P^16
    let w x := normalizedTilt d₀ (v x)
    let goal x := tripleRow (A x) (B x) l h (f x) (c x) (d x) P (w x) +
      tripleRow (C x) (D x) l h (g x) (c x) (d x) P (w x) +
      tripleRow (E x) (F x) l h (k x) (c x) (d x) P (w x)
    (∀ x ∈ s, Disjoint (A x) (C x) ∧ Disjoint (B x) (D x) ∧ Disjoint (X x) (E x) ∧
      Disjoint (U x) (F x) ∧ TrialRankTest l h (A x) (B x) (f x) ∧
      TrialRankTest l h (C x) (D x) (g x) ∧ TrialRankTest l h (E x) (F x) (k x) ∧
      (∑ i, c x i) = 0 ∧ (∑ i, d x i) = 0 ∧ (∀ i, |c x i| ≤ L) ∧ (∀ i, |d x i| ≤ L) ∧
      TripleDesignSizes (Fintype.card (α x)) (A x).card (C x).card (E x).card l h r (t x) P J ∧
      TripleDesignSizes (Fintype.card (β x)) (B x).card (D x).card (F x).card (-h) (-l) r (u x) P J ∧
      (v x:ℝ) = (1-1/r)*((∑ i, c x i^2)+(∑ i, d x i^2))/(r*P^2) ∧ d₀*(v x:ℝ) ≤ 1/32 ∧
      TripleResidualFloor (A x) (B x) l h (f x) (c x) (d x) P (e x) ∧
      TripleResidualFloor (C x) (D x) l h (g x) (c x) (d x) P (e x) ∧
      TripleResidualFloor (E x) (F x) l h (k x) (c x) (d x) P (e x)) →
    (∑ x ∈ s, mass x * m x) ≤ H*P^16 →
    ∃ ν : ℤ → ℝ, (∀ i, 0 ≤ ν i) ∧ (∑ i ∈ Icc lo hi, ν i) = 1 ∧
      (∃ μ : Ω → ℤ → ℝ, (∀ x ∈ s, (∀ i ∈ Icc lo hi, 0 ≤ μ x i) ∧
        (∑ i ∈ Icc lo hi, μ x i) = 1 ∧ ∀ i ∈ Ioc lo hi,
          (∑ z ∈ Icc i hi, μ x z) ≤ survival x i) ∧
        ∀ i, ν i = ∑ x ∈ s, mass x * μ x i) ∧
      (∀ i ∈ Icc lo hi, (∑ z ∈ Icc lo hi, ν z * (if i ≤ z then 1 else 0)) =
        ∑ x ∈ s, mass x * survival x i) ∧
      (∀ φ : ℤ → ℝ, (∑ i ∈ Icc lo hi, ν i * φ i) =
        ∑ x ∈ s, mass x * trialCutoffAverage (X x ∪ E x) (U x ∪ F x) lo hi (b x) φ) ∧
      (∑ i ∈ Icc lo hi, ν i * ψ i) ≤ M*(1+H)*P^16 ∧
      (∑ x ∈ s, mass x * goal x) - W*(1+H) ≤ ∑ i ∈ Icc lo hi, ν i * (i:ℝ) := by
  obtain ⟨W,M,hW,hM,cmp⟩ := triple_bias_common_comparison L J d₀ hL hJ hd₀
  refine ⟨W,M,hW,hM,?_⟩
  intro Ω s mass hmass hunit α β _ _ _ _ A C E B D F l h hl hh hclip f g k c d
    r P H hP t u v e lo hi j X U b survival ψ m w goal valid havg
  have he (x) (hx : x ∈ s) : ∃ μ : ℤ → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i ∈ Icc lo hi, μ i) = 1 ∧
      (∀ i ∈ Icc lo hi, (∑ z ∈ Icc lo hi, μ z * (if i ≤ z then 1 else 0)) = survival x i) ∧
      (∀ φ : ℤ → ℝ, (∑ i ∈ Icc lo hi, μ i * φ i) =
        trialCutoffAverage (X x ∪ E x) (U x ∪ F x) lo hi (b x) φ) ∧
      (∑ i ∈ Icc lo hi, μ i * ψ i) ≤ M*(P^16+m x) ∧
      goal x-W*(1+m x/P^16) ≤ ∑ i ∈ Icc lo hi, μ i*(i:ℝ) := by
    obtain ⟨hac,hbd,hae,hbf,hf,hg,hk,hc,hd,hbc,hbd',ha,hb,hv,hs,ff,fg,fk⟩ := valid x hx
    obtain ⟨ht,hm,hmean⟩ := cmp (A x) (C x) (E x) (B x) (D x) (F x) l h hl hh (f x) (g x)
      (k x) hac hbd hae hbf hf hg hk (c x) (d x) hc hd hbc hbd' r (t x) (u x) P (v x)
      ha hb hv hs hclip (e x) ff fg fk
    obtain ⟨_,_,_,_,_,n₁,ma,mc⟩ := triple_design_sizes _ _ _ _ _ _ _ _ _ _ ha
    obtain ⟨_,_,_,_,_,n₂,mb,md⟩ := triple_design_sizes _ _ _ _ _ _ _ _ _ _ hb
    rw [← card_union_of_disjoint hac] at mc
    rw [← card_union_of_disjoint hbd,← neg_add,← neg_add] at md
    have hj := (triple_partition_law _ _ _ _ l h hl hh n₁ n₂ _ _ ma mb hac hbd _ _ hf hg).1
    have hk' := (triple_extend_test _ _ l h hl hh _ hk (c x) (d x) P (e x) fk).1
    have hfit := (triple_partition_law _ _ _ _ (l+l) (h+h) (add_nonpos hl hl)
      (add_nonneg hh hh) n₁ n₂ _ _ mc md hae hbf _ _ hj hk').2.1
    have hfit' : TrialReadFits (X x ∪ E x) (U x ∪ F x) lo hi
        (Fintype.card (α x)) (Fintype.card (β x)) := by
      unfold lo hi X U TrialReadFits
      unfold TrialReadFits at hfit
      omega
    obtain ⟨μ,hn,hu,hsurv,heq⟩ := triple_cutoff_distribution _ _ lo hi _ _
      (by unfold lo; omega) (by unfold hi; omega) hfit' (b x) ht
    exact ⟨μ,hn,hu,hsurv,heq,(heq ψ).trans_le hm,hmean.trans_eq (heq (fun i => (i:ℝ))).symm⟩
  choose! μ hn hu hsurv heq hm hmean using he
  obtain ⟨hn',hu',hm',hmean'⟩ := triple_design_mixture s mass m goal μ lo hi P H W M hP hW hM
    hmass hunit havg (fun x hx => ⟨hn x hx,hu x hx,hm x hx,hmean x hx⟩)
  refine ⟨_,hn',hu',?_,?_,?_,hm',hmean'⟩
  · refine ⟨μ,fun x hx => ⟨fun i _ => hn x hx i,hu x hx,?_⟩,fun _ => rfl⟩
    intro i hi'
    rw [← hsurv x hx i (Ioc_subset_Icc_self hi')]
    simp only [mul_ite,mul_one,mul_zero,← sum_filter]
    have hfilter : (Icc lo hi).filter (fun z => i ≤ z) = Icc i hi := by
      ext z
      simp
      have := (mem_Ioc.mp hi').1
      omega
    rw [hfilter]
  · intro i hi'
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun x hx => by rw [← mul_sum,hsurv x hx i hi']
  · intro φ
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun x hx => by rw [← mul_sum,heq x hx φ]

end Window.Pairs
