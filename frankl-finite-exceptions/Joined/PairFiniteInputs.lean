module

public import Joined.PairDefinitions
public import Joined.PairDesignSizes
public import Joined.PairSurvival

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem pair_finite_inputs {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f)
    (hg : TrialRankTest l h C D g)
    (r P J ε S L t u : ℝ) (c : α → ℝ) (d : β → ℝ) (v : ℝ≥0)
    (hx : PairDesignSizes (Fintype.card α) A.card C.card l h r t P J ε)
    (hy : PairDesignSizes (Fintype.card β) B.card D.card (-h) (-l) r u P J ε)
    (hS : S ≤ P) (hc : ∀ x, |c x| ≤ L) (hd : ∀ y, |d y| ≤ L)
    (hv : (∑ x, c x^2)+(∑ y, d y^2) ≤ r*S^2)
    (he : (v:ℝ) = (1-1/r)*((∑ x, c x^2)+(∑ y, d y^2))/(r*P^2)) :
    let ρ (z : ℤ) := J*(ε+(1+z.natAbs)/P^2)
    let upper := pairSurvival A C B D l h f g
    let s (z : ℤ) := (A.card:ℤ)+C.card+z
    let t (z : ℤ) := (B.card:ℤ)+D.card-z
    Antitone upper ∧
    (2/r)*(∑ i, c i^2)/P^2 + (2/r)*(∑ i, d i^2)/P^2 = contrastVariance (1/(r-1)) v ∧
    ∃ n₁ n₂, TrialMargins (Fintype.card α) n₁ A.card C.card l h (1/(2*J)) P ∧
      TrialMargins (Fintype.card β) n₂ B.card D.card (-h) (-l) (1/(2*J)) P ∧
      (∀ z ∈ Icc (l+l) (h+h), ρ z ≤ 1/2 ∧
        TrialSampling c A.card ((C.card:ℤ)+z).toNat r (ρ z) P L S (2*J) ∧
        TrialSampling d B.card ((D.card:ℤ)-z).toNat r (ρ z) P L S (2*J)) ∧
      ∀ z ∈ Icc (l+l) (h+h), (𝔼 p : TrialOrders α β, trialPartitionBit A C B D l h z f g
        ((trialFront α (s z)).map p.1.toEmbedding)
        ((trialFront β (t z)).map p.2.toEmbedding)) ≤ upper z := by
  intro ρ upper s t'
  obtain ⟨n₁,ha,hs⟩ := pair_design_sizes _ _ _ _ _ _ _ _ _ _ _ c hx hS hc
    (le_trans (le_add_of_nonneg_right (by positivity)) hv)
  obtain ⟨n₂,hb,ht⟩ := pair_design_sizes _ _ _ _ _ _ _ _ _ _ _ d hy hS hd
    (le_trans (le_add_of_nonneg_left (by positivity)) hv)
  obtain ⟨_,hu,heq⟩ := pair_survival A C B D l h hl hh n₁ n₂ _ _ ha hb hac hbd f g hf hg
  refine ⟨hu,?_,n₁,n₂,ha,hb,?_,fun z hz => (heq z hz).le⟩
  · simp only [PairDesignSizes,Nat.cast_ofNat] at hx
    have hr : 0 < r := by linarith [hx.2.1]
    have hr' : 0 < r-1 := by linarith [hx.2.1]
    have hp : 0 < P := by linarith [hx.2.2.1,hx.2.2.2.1]
    rw [contrastVariance,he]
    field_simp
    <;> ring
  · intro z hz
    have he' := (ht (-z) (by rw [mem_Icc] at hz ⊢; omega)).2
    dsimp only at he'
    rw [Int.natAbs_neg,← sub_eq_add_neg] at he'
    exact ⟨(hs z hz).1,(hs z hz).2,he'⟩

end Window.Pairs
