module

public import Joined.TrialBothPaths
public import Joined.TrialObservedSupport
public import Joined.TrialPathAtRank

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_observed_transport (M decay : ℝ) :
    ∃ H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ H ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (_hl : l ≤ 0) (_hh : 0 ≤ h)
    (f g : ℤ → Finset α → Finset β → Bool) (X Y : TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (_hc : ∑ x : α, c x = 0) (_hd : ∑ y : β, d y = 0)
    (L : ℝ) (_hL : 0 ≤ L) (_hbc : ∀ x, |c x| ≤ L) (_hbd : ∀ y, |d y| ≤ L)
    (P η S R : ℝ) (_hP : 1 ≤ P) (_hη : 0 < η) (_hS : 1 ≤ S) (_hR : 1 ≤ R)
    (_hf : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (_hg : trialCutoffAverage C D l h g (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (i j : ℤ) (_hi : i ∈ Icc l h) (_hj : j ∈ Icc l h)
    (active other mixed : Bool) (_hi0 : active = false → i = 0)
    (_hj0 : other = false → j = 0) (n₁ n₂ : ℕ),
    let z := i+j
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let q (n : ℤ) : ℝ := if n = 0 then 1 else min 1 (R*S^4/(n.natAbs : ℝ)^4)
    let a := ((A.card : ℤ)+i).toNat
    let b := ((C.card : ℤ)+j).toNat
    let k := ((B.card : ℤ)-i).toNat
    let m := ((D.card : ℤ)-j).toNat
    let f' (x u) := trialObserved active i (f i x u)
    let g' (y v) := trialObserved other j (g j y v)
    let W (x y : Finset α) (u v : Finset β) :=
      if mixed then trialRankWeight c d P weight z x y u v -
        trialRankWeight c d P weight (z-1) x y u v
      else trialRankWeight c d P weight z x y u v
    TrialReadFits A B l h s t → TrialReadFits C D l h s t →
    TrialReads A B true l h s t f X → TrialReads C D false l h s t g Y →
    TrialBand (Fintype.card α) n₁ A.card C.card a b η P →
    TrialBand (Fintype.card β) n₂ B.card D.card k m η P →
    |trialSized a b k m f' g' W -
      trialCentral A C B D (trialContinue i f') (trialContinue j g') W| ≤
      ((i.natAbs : ℝ) + j.natAbs) * trialPathCost M H L P η (q i) (q j) mixed := by
  obtain ⟨H,hH⟩ := trial_both_paths M decay
  refine ⟨H,?_⟩
  intro weight v hw
  obtain ⟨h0,hstep⟩ := hH weight v hw
  refine ⟨h0,?_⟩
  intro α β _ _ _ _ A C B D l h hl hh f g X Y c d hc hd L hL hbc hbd P η S R hP hη hS hR
    hf hg i j hi hj active other mixed hi0 hj0 n₁ n₂ z s t q a b k m f' g' W hfit hfit' hX hY h₁ h₂
  obtain ⟨hi₁,hi₂⟩ := trial_observed_support A B true l h s t hl hh hfit f X hX S R hS hR hf i hi active hi0
  obtain ⟨hj₁,hj₂⟩ := trial_observed_support C D false l h s t hl hh hfit' g Y hY S R hS hR hg j hj other hj0
  have hqi : 0 ≤ q i ∧ q i ≤ 1 := (trial_common_profile S R hS hR i).1
  have hqj : 0 ≤ q j ∧ q j ≤ 1 := (trial_common_profile S R hS hR j).1
  have he : W = trialPathWeight c d P weight (0,z/P) (1,-1) (-1,-1) mixed := by
    funext X Y U V
    exact (trial_path_weight_at_rank c d P weight z mixed X Y U V).symm
  rw [abs_sub_comm,he]
  obtain ⟨ha,_,_,hk,_,_⟩ := hfit
  obtain ⟨hb,_,_,hm,_,_⟩ := hfit'
  simp only [mem_Icc] at hi hj
  exact hstep A.card C.card B.card D.card a b k m n₁ n₂ i j
    (by unfold a; omega) (by unfold b; omega) (by unfold k; omega) (by unfold m; omega)
    P η hP hη h₁ h₂ f' g' (fun x u => trialMarked active i (f i x u))
    (fun y v => trialMarked other j (g j y v)) c hc d hd L (q i) (q j)
    hL hqi.1 hqj.1 hqi.2 hqj.2 hbc hbd
    (fun x _ u _ => (hi₁ x u).le) hi₂ (fun y _ v _ => (hj₁ y v).le) hj₂
    (0,z/P) (1,-1) (-1,-1) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) mixed

end Window.Pairs
