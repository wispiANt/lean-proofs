module

public import Joined.TrialBandRoom

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialEarlier {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (f g : ℤ → Finset α → Finset β → Bool)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (F : ℝ → ℝ → ℝ) (i j : ℤ) :=
  trialSized ((A.card : ℤ)+i).toNat ((C.card : ℤ)+j).toNat
    ((B.card : ℤ)-i).toNat ((D.card : ℤ)-j).toNat
    (trialSigned f i) (trialSigned g j) (trialRankWeight c d P F (i+j-1))

def TrialLayout {α β : Type*} [Fintype α] [Fintype β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (n₁ n₂ : ℕ) (η P : ℝ) : Prop :=
  ∀ i ∈ Icc l h, ∀ j ∈ Icc l h,
    TrialBand (Fintype.card α) n₁ A.card C.card ((A.card : ℤ)+i).toNat ((C.card : ℤ)+j).toNat η P ∧
    TrialBand (Fintype.card β) n₂ B.card D.card ((B.card : ℤ)-i).toNat ((D.card : ℤ)-j).toNat η P

theorem trial_layout_room {α β : Type*} [Fintype α] [Fintype β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (n₁ n₂ : ℕ) (η P : ℝ)
    (hlayout : TrialLayout A C B D l h n₁ n₂ η P)
    (i j : ℤ) (hi : i ∈ Icc l h) (hj : j ∈ Icc l h) :
    let a := ((A.card : ℤ)+i).toNat
    let b := ((C.card : ℤ)+j).toNat
    let k := ((B.card : ℤ)-i).toNat
    let m := ((D.card : ℤ)-j).toNat
    0 < k ∧ 0 < m ∧ TrialExchangeRoom (Fintype.card α) (Fintype.card β) a b k m η P := by
  intro a b k m
  obtain ⟨hα,hβ⟩ := hlayout i hi j hj
  obtain ⟨_,_,_,_,_,_,ha,hb,h₁⟩ := trial_band_room _ _ _ _ _ _ _ _ hα
  obtain ⟨_,_,hk,hm,_,_,_,_,h₂⟩ := trial_band_room _ _ _ _ _ _ _ _ hβ
  obtain ⟨_,_,_,_,_,_,_,ha₁,ha₂,hb₁,hb₂⟩ := hα
  obtain ⟨_,_,_,_,_,_,_,hk₁,hk₂,hm₁,hm₂⟩ := hβ
  obtain ⟨hu,hv,hw,hr,_,_⟩ := h₁ a b a ha₁ ha₂ hb₁ hb₂ ha₁
  exact ⟨hk,hm,hu,hv,hw,hr,ha,hb,(h₂ k m k hk₁ hk₂ hm₁ hm₂ hk₁).2.2.2.2.2⟩

end Window.Pairs
