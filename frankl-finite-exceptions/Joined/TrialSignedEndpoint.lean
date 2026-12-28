module

public import Joined.LastTools.Slice
public import Joined.TrialPrivatePairCutoffs
public import Joined.TrialTerminal

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialCentral {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (f g : Finset α → Finset β → ℝ) (W : Finset α → Finset α → Finset β → Finset β → ℝ) :=
  LastTools.smean univ A.card fun X => LastTools.smean (univ \ X) C.card fun Y =>
    LastTools.smean univ B.card fun V => LastTools.smean (univ \ V) D.card fun Z =>
      f X V * g Y Z * W X Y V Z

noncomputable def trialCentralWeight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (W : Finset α → Finset α → Finset β → Finset β → ℝ) (o : TrialPairOrders A C B D) :=
  W (A.map o.1.toEmbedding) (C.map o.1.toEmbedding)
    (B.map o.2.1.toEmbedding) (D.map o.2.1.toEmbedding)

noncomputable def trialPrior {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : ℤ → Finset α → Finset β → Bool) (i : ℤ) :=
  trialContinue i (fun x y => (if f i x y then (1 : ℝ) else 0) - baseline i)

theorem trial_private_signed_endpoint {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (A C : Finset α) (B D : Finset β) (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : ℤ → Finset α → Finset β → Bool)
    (hfit : ∀ i ∈ Icc l h, TrialFits A B i) (hfit' : ∀ j ∈ Icc l h, TrialFits C D j)
    (hf : TrialRankTest l h A B f) (hg : TrialRankTest l h C D g) :
    ∃ T U : TrialPairOrders A C B D → ℤ,
      (∀ o, T o ∈ Icc l h) ∧ (∀ o, U o ∈ Icc l h) ∧
      ∀ W : Finset α → Finset α → Finset β → Finset β → ℝ,
      (∀ i ∈ Icc l h, (𝔼 o, cutoffDifference (T o) i * trialCentralWeight A C B D W o) =
        trialCentral A C B D (trialPrior f i) (fun _ _ => 1) W) ∧
      (∀ j ∈ Icc l h, (𝔼 o, cutoffDifference (U o) j * trialCentralWeight A C B D W o) =
        trialCentral A C B D (fun _ _ => 1) (trialPrior g j) W) ∧
      (∀ i ∈ Icc l h, ∀ j ∈ Icc l h,
        (𝔼 o, cutoffDifference (T o) i * cutoffDifference (U o) j * trialCentralWeight A C B D W o) =
          trialCentral A C B D (trialPrior f i) (trialPrior g j) W) := by
  obtain ⟨T,U,ht,hu,hpair⟩ :=
    trial_private_pair_cutoffs l h (hl.trans hh) A C B D hac hbd f g hfit hfit' hf hg
  refine ⟨T,U,ht,hu,?_⟩
  intro W
  have hz : (0 : ℤ) ∈ Icc l h := mem_Icc.mpr ⟨hl,hh⟩
  let d (i : ℤ) (b : Bool) := (if b then (1 : ℝ) else 0) - baseline i
  have hone : trialContinue 0 (fun (_ : Finset α) (_ : Finset β) => 1) = fun _ _ => 1 := by
    funext X Y
    simp [trialContinue,trialPrivateRowTest]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have he := hpair i hi 0 hz (d i) (fun _ => 1) W
    rw [hone] at he
    simpa only [d,decide_eq_true_eq,cutoffDifference,mul_one,trialCentralWeight,
      trialCentral,LastTools.smean,trialPrior] using he
  · intro j hj
    have he := hpair 0 hz j hj (fun _ => 1) (d j) W
    rw [hone] at he
    simpa only [d,decide_eq_true_eq,cutoffDifference,one_mul,trialCentralWeight,
      trialCentral,LastTools.smean,trialPrior] using he
  · intro i hi j hj
    simpa only [d,decide_eq_true_eq,cutoffDifference,trialCentralWeight,
      trialCentral,LastTools.smean,trialPrior] using hpair i hi j hj (d i) (d j) W

end Window.Pairs
