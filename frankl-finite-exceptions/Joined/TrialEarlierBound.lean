module

public import Joined.TrialAggregateOverlap
public import Joined.TrialInsideBoundary
public import Joined.TrialOutsideGap
public import Joined.TrialRankSupport
public import Joined.TrialSplitDisjoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 2600000

def TrialExchangeRoom (n m a b k r : ℕ) (η P : ℝ) : Prop :=
  (a : ℝ) + b ≤ (4/5 : ℝ) * n ∧ (a : ℝ) ≤ (↑(6 : ℕ) : ℝ) * b ∧ (b : ℝ) ≤ (↑(6 : ℕ) : ℝ) * a ∧
    a-1 + 2*b ≤ n ∧ (η*P)^2 ≤ a ∧ (η*P)^2 ≤ b ∧
    (η*P)^2 ≤ (m : ℝ) - ↑(k+r : ℕ)

theorem trial_earlier_bound (M decay : ℝ) :
    ∃ H : ℝ, ∀ (weight : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight weight v M decay →
    0 ≤ H ∧ ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (_hl : l ≤ 0) (_hh : 0 ≤ h)
    (f g : ℤ → Finset α → Finset β → Bool) (X Y : TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (_hc : ∑ x : α, c x = 0) (_hd : ∑ y : β, d y = 0)
    (L : ℝ) (_hL : 0 ≤ L) (_hbc : ∀ x, |c x| ≤ L) (_hbd : ∀ y, |d y| ≤ L)
    (P η S R : ℝ) (_hP : 1 ≤ P) (_hη : 0 < η) (_hS : 1 ≤ S) (_hR : 1 ≤ R)
    (_hf : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (_hg : trialCutoffAverage C D l h g (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (i j : ℤ) (_hi : i ∈ Ioc l h) (_hj : j ∈ Ioc l h),
    let z := i+j-1
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let q (k : ℤ) : ℝ := if k = 0 then 1 else min 1 (R*S^4/(k.natAbs : ℝ)^4)
    let a := ((A.card : ℤ)+i).toNat
    let b := ((C.card : ℤ)+j).toNat
    let k := ((B.card : ℤ)-i).toNat
    let m := ((D.card : ℤ)-j).toNat
    TrialReadFits A B l h s t → TrialReadFits C D l h s t →
    TrialReads A B true l h s t f X → TrialReads C D false l h s t g Y →
    0 < k → 0 < m → TrialExchangeRoom (Fintype.card α) (Fintype.card β) a b k m η P →
    |(𝔼 p : TrialOrders α β, 𝔼 o ∈ trialOrdersAt α β s t,
      cutoffDifference (X (p*o)) i * cutoffDifference (Y (p*o)) j *
      trialSplitWeight A C B D c d P weight z p o (i-1)) -
      trialSized a b k m (trialSigned f i) (trialSigned g j) (trialRankWeight c d P weight z)| ≤
      (8*L*H/η + 4*M*L^2 + 800*H/η^2) / P^2 * (q i ^ 2 * q j ^ 2) +
      (10*L*H/η) / P^2 * (q i * q j) := by
  obtain ⟨H,hstep⟩ := trial_aggregate_overlap M decay
  refine ⟨H,?_⟩
  intro weight v hw
  obtain ⟨hH,he⟩ := hstep weight v hw
  refine ⟨hH,?_⟩
  intro α β _ _ _ _ A C B D l h hl hh f g X Y c d hc hd L hL hbc hbd P η S R hP hη hS hR
    hf hg i j hi hj z s t q a b k m hfit hfit' hX hY hk hm hr
  obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  have h₁ := mem_Icc.mpr ⟨hi₁.le,hi₂⟩
  have h₂ := mem_Icc.mpr ⟨hj₁.le,hj₂⟩
  obtain ⟨_,hi2,hi4⟩ := trial_rank_support A B true l h s t hl hh hfit f X hX S R hS hR hf i h₁
  obtain ⟨_,hj2,hj4⟩ := trial_rank_support C D false l h s t hl hh hfit' g Y hY S R hS hR hg j h₂
  obtain ⟨hA,_,_,_,_,ht⟩ := hfit
  obtain ⟨hC,_,_,_,_,_⟩ := hfit'
  obtain ⟨hsize,hab,hba,hroom,ha,hb,hout⟩ := hr
  have hs : s < Fintype.card α := by unfold s z; unfold a b at hroom; omega
  let AA := trialFront α (A.card+i)
  let CC := trialBack α s (C.card+j-1)
  let BB := trialFront β (B.card-i)
  let DD := trialBack β t (D.card-j)
  obtain ⟨hac,hacard,hccard,p,hp,u,hu,hprev,hback⟩ := trial_inside_boundary α s
    (A.card+i) (C.card+j) (by omega) (by omega) (by unfold s z; omega) hs
  obtain ⟨hbd',hbcard,hdcard,r,hr',hnext⟩ := trial_outside_gap β t
    (B.card-i) (D.card-j) (by unfold k at hk; omega) (by unfold m at hm; omega)
    (by unfold t z; omega) ht
  have ea : a = AA.card := by unfold a AA; omega
  have eb : b = CC.card+1 := by unfold b CC; omega
  have ek : k = BB.card := by unfold k BB; omega
  have em : m = DD.card := by unfold m DD; omega
  have hqi : 0 ≤ q i := (trial_common_profile S R hS hR i).1.1
  have hqj : 0 ≤ q j := (trial_common_profile S R hS hR j).1.1
  unfold trialAtRank at hi2 hi4 hj2 hj4
  rw [show ((A.card : ℤ)+i).toNat=AA.card from ea,
    show ((B.card : ℤ)-i).toNat=BB.card from ek] at hi2 hi4
  rw [show ((C.card : ℤ)+j).toNat=CC.card+1 from eb,
    show ((D.card : ℤ)-j).toNat=DD.card from em] at hj2 hj4
  rw [ea,eb] at hsize hab hba hroom
  rw [ea] at ha
  rw [eb] at hb
  rw [ek] at hk
  rw [em] at hm
  rw [ek,em,← card_union_of_disjoint hbd'] at hout
  have hstep' := he AA CC BB DD hac p hp hbd' u hu hsize hab hba hk hm hroom
    (trialSigned f i) (trialSigned g j) c hc L (q i^2) (q j^2) (q i) (q j)
    hL (sq_nonneg _) (sq_nonneg _) hqi hqj hbc hi2 hj2 hi4 hj4 r hr' d hd hbd P hP
    η hη ha hb hout z (trialOrdersAt α β s t) (trial_order_preserves s t).1 Prod.fst Prod.snd
  refine le_trans (le_of_eq ?_) hstep'
  apply congrArg abs
  refine congrArg₂ (· - ·) ?_ ?_
  · refine expect_congr rfl fun π _ => expect_congr rfl fun o _ => ?_
    have hx := (hX (π*o)).2 i h₁
    have hy := (hY (π*o)).2 j h₂
    simp only [cutoffDifference,← hx,← hy,trialSplitWeight,show z-(i-1)=j by unfold z;omega,
      trialSigned,trialRead,trialSegment,Bool.false_eq_true,↓reduceIte,
      show (A.card : ℤ)+(i-1)=A.card+i-1 by omega,
      show (B.card : ℤ)-(i-1)=B.card-i+1 by omega,hprev,hnext,hback]
    rw [hback]
    rfl
  · change trialSized a b k m _ _ _ = trialCentral AA (insert u CC) BB DD _ _ _
    unfold trialCentral trialSized
    rw [card_insert_of_notMem (show u ∉ CC from fun h => hu (mem_union_right _ h)),ea,eb,ek,em]

end Window.Pairs
