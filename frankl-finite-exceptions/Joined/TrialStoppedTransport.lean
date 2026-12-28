module

public import Joined.TrialLayout
public import Joined.TrialObservedTransport
public import Joined.TrialSizedSub

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_stopped_transport (M decay : ℝ) :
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
    let f' (x u) := trialObserved active i (f i x u)
    let g' (y v) := trialObserved other j (g j y v)
    let W (x y : Finset α) (u v : Finset β) :=
      if mixed then trialRankWeight c d P weight z x y u v -
        trialRankWeight c d P weight (z-1) x y u v
      else trialRankWeight c d P weight z x y u v
    TrialReadFits A B l h s t → TrialReadFits C D l h s t →
    TrialReads A B true l h s t f X → TrialReads C D false l h s t g Y →
    TrialLayout A C B D l h n₁ n₂ η P →
    (mixed = true → active = true ∧ other = true) →
    |(𝔼 p : TrialOrders α β, 𝔼 o ∈ trialOrdersAt α β s t,
      trialObserved active i (decide (i ≤ X (p*o))) * trialObserved other j (decide (j ≤ Y (p*o))) *
      trialSplitWeight A C B D c d P weight z p o i) -
      (if mixed then trialEarlier A C B D f g c d P weight i j else 0) -
      trialCentral A C B D (trialContinue i f') (trialContinue j g') W| ≤
      ((i.natAbs : ℝ) + j.natAbs) * trialPathCost M H L P η (q i) (q j) mixed := by
  obtain ⟨H,hH⟩ := trial_observed_transport M decay
  refine ⟨H,?_⟩
  intro weight v hw
  obtain ⟨h0,hstep⟩ := hH weight v hw
  refine ⟨h0,?_⟩
  intro α β _ _ _ _ A C B D l h hl hh f g X Y c d hc hd L hL hbc hbd P η S R hP hη hS hR
    hf hg i j hi hj active other mixed hi0 hj0 n₁ n₂ z s t q f' g' W hfit hfit' hX hY hsize hm
  obtain ⟨h₁,h₂⟩ := hsize i hi j hj
  refine le_trans (le_of_eq ?_) (hstep A C B D l h hl hh f g X Y c d hc hd L hL hbc hbd P η S R
    hP hη hS hR hf hg i j hi hj active other mixed hi0 hj0 n₁ n₂ hfit hfit' hX hY h₁ h₂)
  apply congrArg abs
  refine congrArg₂ (· - ·) ?_ rfl
  have he := trial_split_disjoint A C B D l h f g X Y c d P weight i j hi hj
    (trialObserved active i) (trialObserved other j) hfit hfit' hX hY
  rw [he]
  cases mixed
  · simp only [Bool.false_eq_true,↓reduceIte,sub_zero]
  · obtain ⟨rfl,rfl⟩ := hm rfl
    exact trial_sized_sub _ _ _ _ (trialSigned f i) (trialSigned g j)
      (trialRankWeight c d P weight z) (trialRankWeight c d P weight (z-1))

end Window.Pairs
