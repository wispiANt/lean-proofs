module

public import Joined.Recover.LocalRankProbabilities
public import Joined.Recover.LocalRankSummation
public import Joined.Recover.RankEventSum
public import Joined.Recover.RankRightTail

@[expose] public section

open Finset
open Classical

namespace Window.Recover

noncomputable def rankEventWeight (a : Parameters) (J k : ℕ) (P : Row a.n → Prop) : ℝ :=
  let b := Split.pure a J
  let R := b.rank ((k : ℤ)-J)
  b.W ((k : ℤ)-J)*density R P

theorem rankW_nonneg {a : Parameters} (b : Split a) (j : ℤ) : 0 ≤ b.W j := by
  unfold Split.W
  positivity

theorem rankEventWeight_le (a : Parameters) (J k : ℕ) (P : Row a.n → Prop) :
    rankEventWeight a J k P ≤ (Split.pure a J).W ((k : ℤ)-J) := by
  apply le_trans (mul_le_mul_of_nonneg_left (rank_density_le_one _ P) (rankW_nonneg _ _))
  simp

theorem rankEventWeight_zero (a : Parameters) (J k : ℕ) (P : Row a.n → Prop)
    (h : ¬ ((Split.pure a J).rank ((k : ℤ)-J)).Nonempty) :
    rankEventWeight a J k P = 0 := by
  unfold rankEventWeight
  dsimp only [Split.pure] at *
  unfold Split.W
  have hR := not_nonempty_iff_eq_empty.mp h
  rw [hR,card_empty,Nat.cast_zero,zero_div,zero_mul]

/-- An absolute constant in the complete local barrier-count sum. -/
noncomputable def localBarrierConstant : ℝ := 24+24*Real.exp (4/(1/6912 : ℝ))

set_option maxHeartbeats 1800000 in
/-- Finite count for Lemma 10.3(a), including both signs of the centered
rank and the exponentially small part far to the right. -/
theorem local_barrier_count (a : Parameters) (J Y : ℕ) (H : ℝ)
    (ha : a.Valid) (hv : 0 < a.ϑ) (hv' : a.ϑ ≤ 1/30000)
    (hSetup : LocalRankSetup a J Y) (hJmem : J ∈ feasibleWidths a)
    (hY : (a.r : ℝ)*(1/a.ϑ^2) ≤ Y) (hY' : (Y : ℝ) ≤ 2*(1 : ℝ)*a.r/a.ϑ^2)
    (hH : 0 ≤ H) (hHW : H ≤ a.W) :
    (((slice a.n a.d).filter (fun X => nearbyClass a 1 J X ∧ H ≤ barrierHeight a J X)).card : ℝ) ≤
      localBarrierConstant * Real.exp (-H/864)*peakAtom a/a.ϑ := by
  let b := Split.pure a J
  let v := a.ϑ
  let L := centeredRankSlope b
  let P := fun X => nearbyClass a 1 J X ∧ H ≤ barrierHeight a J X
  letI : DecidablePred P := Classical.decPred P
  let F k := rankEventWeight a J k P
  let W := b.W 0
  let E := Real.exp (-H/864)
  have hW : 0 ≤ W := rankW_nonneg b 0
  have hR : 0 < a.r := by have := ha.1; omega
  have hdl : a.d ≤ a.n := by have := ha.2.2; omega
  have hvol : (0 : ℝ) < (slice a.n a.d).card := by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hdl
  have henv (i : ℤ) : b.W i ≤ W*Real.exp (L*i) :=
    rank_exponential_envelope b hSetup.cut_lt.le hSetup.inside_le hSetup.inside_pos
      hSetup.inside_lt hSetup.outside_pos hSetup.outside_lt i
  have hbar (k : ℕ) (hk : k ≤ a.d) (hk₂ : k ≤ 2*J)
      (hRank : (b.rank ((k : ℤ)-J)).Nonempty) (hlow : -H/(2*v) ≤ (k : ℝ)-J) :
      density (b.rank ((k : ℤ)-J)) P ≤ 8*Real.exp (-H/432) := by
    by_cases hH0 : H=0
    · rw [show Real.exp (-H/432)=1 by rw [hH0]; norm_num]
      simpa using (rank_density_le_one _ P).trans (by norm_num : (1 : ℝ) ≤ 8)
    · have ⟨hk₁,hl₁⟩ := rank_local_size_bounds b hSetup.cut_lt.le hSetup.inside_le k hk hRank
      have ⟨hk₂',hl₂'⟩ := hSetup.rates k (a.d-k) (by omega) hk₂
      exact (rank_density_mono _ P (fun X => H ≤ barrierHeight a J X) (fun _ _ hp => hp.2)).trans
        (barrier_rank_tail a J k (a.d-k) hR hSetup.cut_pos hSetup.cut_lt hSetup.inside_le
          hk₁ hl₁ (by omega) hk₂' hl₂' hv (by linarith) (lt_of_le_of_ne hH (Ne.symm hH0))
          hSetup.α_lower hSetup.β_lower hlow)
  have hN₀ (i : ℕ) (hi : i < J+1) : F (J-i) ≤ W*Real.exp (-L*i) := by
    have he : (((J-i : ℕ) : ℤ)-J) = -(i : ℤ) := by omega
    refine (rankEventWeight_le a J (J-i) P).trans ?_
    simpa only [b,he,Int.cast_neg,Int.cast_natCast,mul_neg,neg_mul] using henv (-(i : ℤ))
  have hN₁ (i : ℕ) (hi : i < J+1) (hvH : v*i < H/2) :
      F (J-i) ≤ W*Real.exp (-L*i)*8*Real.exp (-(1/432 : ℝ)*H) := by
    by_cases hp : (b.rank (((J-i : ℕ) : ℤ)-J)).Nonempty
    · have he : (((J-i : ℕ) : ℤ)-J) = -(i : ℤ) := by omega
      have hlow : -H/(2*v) ≤ ((J-i : ℕ) : ℝ)-J := by
        rw [Nat.cast_sub (by omega : i ≤ J)]
        have h : (i : ℝ) ≤ H/(2*v) := by
          rw [le_div_iff₀ (by positivity)]
          linarith only [hvH]
        have hn := neg_le_neg h
        rw [← neg_div] at hn
        linarith only [hn]
      have h := hbar (J-i) (by have := hSetup.inside_le; omega) (by omega) hp hlow
      have h'' : b.W (((J-i : ℕ) : ℤ)-J) ≤ W*Real.exp (-L*i) := by
        have h0 := henv (-(i : ℤ))
        rw [← he] at h0
        convert h0 using 2 <;> push_cast [Nat.cast_sub (by omega : i ≤ J)] <;> ring
      dsimp only [F,rankEventWeight]
      have hB := mul_le_mul h'' h (rank_density_nonneg _ _) (by positivity)
      refine hB.trans_eq ?_
      rw [show -H/432=-(1/432 : ℝ)*H by ring]
      ring
    · change ¬ ((Split.pure a J).rank (((J-i : ℕ) : ℤ)-J)).Nonempty at hp
      change rankEventWeight a J (J-i) P ≤ _
      rw [rankEventWeight_zero a J (J-i) P hp]
      positivity
  have hNeg := local_barrier_negative_sum hv (by linarith) hSetup.slope_lower hH
    (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ 1/432) hW (J+1)
    (fun i => F (J-i)) hN₀ hN₁
  have hPosMid (i : ℕ) (hi : i < a.d-J) (hi' : i < J) :
      F (J+1+i) ≤ (6*W*E)*Real.exp
        (3*v*(i+1 : ℕ)-(1/6912 : ℝ)*min (((i+1 : ℕ) : ℝ)) (((i+1 : ℕ) : ℝ)^2*v^2/1)) := by
    let k := J+1+i
    let z : ℝ := (i+1 : ℕ)
    have he : (k : ℤ)-J=(i+1 : ℕ) := by dsimp [k]; omega
    by_cases hp : (b.rank ((k : ℤ)-J)).Nonempty
    · have hlow : -H/(2*v) ≤ (k : ℝ)-J := by
        have h : 0 ≤ (k : ℝ)-J := by exact_mod_cast (show (0 : ℤ) ≤ (k : ℤ)-J by dsimp [k]; omega)
        exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH) (by positivity)).trans h
      have hk : k ≤ a.d := by dsimp [k]; omega
      have hk₂ : k ≤ 2*J := by dsimp [k]; omega
      have h₁ := hbar k hk hk₂ hp hlow
      have h₂ := (rank_density_mono _ P (nearbyClass a 1 J) (fun _ _ hp => hp.1)).trans
        (nearby_rank_rescaled a J k Y 1 hR hv (by norm_num) hSetup hY hY' hk
          (by dsimp [k]; omega) hk₂ hp)
      have hz : (k : ℝ)-J=z := by dsimp [k,z]; push_cast; ring
      rw [hz] at h₂
      have hB := local_events_sqrt (rank_density_nonneg _ P) h₁ h₂
      have hC : density (b.rank ((k : ℤ)-J)) P ≤
          6*E*Real.exp (-((1/6912 : ℝ)*min z (z^2*v^2/1))) := by
        refine hB.trans ?_
        have hcoef : Real.sqrt (8*4 : ℝ) ≤ 6 := Real.sqrt_le_iff.mpr (by norm_num)
        have he : (8*Real.exp (-H/432))*(4*Real.exp (-((1/3456 : ℝ)*min z (z^2*v^2/1)))) =
            (8*4)*Real.exp (-H/432+ -((1/3456 : ℝ)*min z (z^2*v^2/1))) := by
          rw [Real.exp_add]
          ring
        rw [he,Real.sqrt_mul (by norm_num),← Real.exp_half]
        change _ ≤ 6*Real.exp (-H/864)*Real.exp _
        rw [show (-H/432+ -((1/3456 : ℝ)*min z (z^2*v^2/1)))/2 =
          -H/864+ -((1/6912 : ℝ)*min z (z^2*v^2/1)) by ring,Real.exp_add,mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      have henv' : b.W ((k : ℤ)-J) ≤ W*Real.exp (3*v*z) := by
        rw [he]
        apply (henv _).trans
        have h : L*z ≤ 3*v*z := mul_le_mul_of_nonneg_right hSetup.slope_upper (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hW
      have h := mul_le_mul henv' hC (rank_density_nonneg _ _) (by positivity)
      change F k ≤ _ at h
      refine h.trans_eq ?_
      change W*Real.exp (3*v*z)*(6*E*Real.exp (-((1/6912 : ℝ)*min z (z^2*v^2/1)))) =
        6*W*E*Real.exp (3*v*z-(1/6912 : ℝ)*min z (z^2*v^2/1))
      rw [sub_eq_add_neg,Real.exp_add]
      ring
    · change ¬ ((Split.pure a J).rank ((k : ℤ)-J)).Nonempty at hp
      change rankEventWeight a J k P ≤ _
      rw [rankEventWeight_zero a J k P hp]
      positivity
  have hFar (i : ℕ) : F (J+1+i) ≤ b.W ((i+1 : ℕ) : ℤ) := by
    have he : ((J+1+i : ℕ) : ℤ)-J=(i+1 : ℕ) := by omega
    simpa only [he,b] using rankEventWeight_le a J (J+1+i) P
  have hMid := local_positive_tail_sum hv (by linarith) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1/6912) (by linarith only [hv'] : 4*v ≤ 1/6912)
    (by positivity : 0 ≤ 6*W*E) J (a.d-J) (fun i => F (J+1+i))
    (fun i => b.W ((i+1 : ℕ) : ℤ)) (fun _ => rankW_nonneg _ _) (s := 0)
    (fun i _ hi => False.elim ((not_lt_of_ge (by positivity : 0 ≤ v*(i+1 : ℕ))) hi))
    hPosMid (fun i _ _ => hFar i)
  norm_num only [neg_zero,zero_div,Real.exp_zero,mul_one] at hMid
  have hFarMass := rank_right_mass b hSetup.cut_lt.le hSetup.inside_le hSetup.inside_pos
    hSetup.inside_lt hSetup.outside_pos hSetup.outside_lt
    (hSetup.slope_upper.trans (by linarith only [hv'])) (a.d-J)
  have hRight : ∑ i ∈ range (a.d-J), b.W (((J+i)+1 : ℕ) : ℤ) ≤ (4*W*E)/v := by
    have hExp : Real.exp (-(J : ℝ)/16) ≤ E := by
      have h := hHW.trans (by linarith only [hSetup.inside_large] : a.W ≤ 2*(J : ℝ))
      exact Real.exp_le_exp.mpr (by linarith only [h,hH])
    have hh : ∑ i ∈ range (a.d-J), b.W (((J+i)+1 : ℕ) : ℤ) ≤ 4*Real.exp (-(J : ℝ)/16)*W := by
      simpa only [show b.K=J from rfl,W,Nat.add_right_comm] using hFarMass
    refine hh.trans ?_
    rw [le_div_iff₀ hv]
    have hmul := mul_le_mul hExp (show v ≤ 1 by linarith only [hv']) hv.le (Real.exp_pos _).le
    nlinarith only [mul_le_mul_of_nonneg_right hmul (show 0 ≤ 4*W by positivity)]
  have hNeg' : ∑ i ∈ range (J+1), F (J-i) ≤ (20*W*E)/v := by
    have hE₁ : Real.exp (-(1/432 : ℝ)*H) ≤ E := Real.exp_le_exp.mpr (by linarith only [hH])
    have hE₂ : Real.exp (-H/4) ≤ E := Real.exp_le_exp.mpr (by linarith only [hH])
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hE₁ (by norm_num : (0 : ℝ) ≤ 2*8))
      (mul_le_mul_of_nonneg_left hE₂ (by norm_num : (0 : ℝ) ≤ 4))
    refine hNeg.trans ((mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ W/v)).trans_eq ?_)
    ring
  have hSum : ∑ k ∈ range (a.d+1), F k ≤ localBarrierConstant*E*W/v := by
    rw [sum_rank_sides F hSetup.inside_le]
    have hm := add_le_add hNeg' (hMid.trans (add_le_add_right hRight _))
    unfold localBarrierConstant
    nlinarith only [hm,show (24+24*Real.exp (4/(1/6912 : ℝ)))*E*W/v =
      (20*W*E)/v + (4*(6*W*E)*Real.exp (4*1/(1/6912 : ℝ))/v + (4*W*E)/v) by ring]
  have hPeak : W ≤ peakAtom a/(slice a.n a.d).card := by
    unfold W Split.W
    rw [pure_rank_count a hSetup.inside_le hSetup.cut_lt.le]
    exact div_le_div_of_nonneg_right (peak_atom_dominates a hJmem) hvol.le
  have hCount := event_count_over_ranks b P
  change (((slice a.n a.d).filter P).card : ℝ)/(slice a.n a.d).card = ∑ k ∈ range (a.d+1), F k at hCount
  have hE : 0 ≤ localBarrierConstant*E/v := by unfold localBarrierConstant; positivity
  have hh := (div_le_iff₀ hvol).mp (hCount.trans_le hSum)
  have hh' := mul_le_mul_of_nonneg_left hPeak hE
  have hh'' := mul_le_mul_of_nonneg_right hh' hvol.le
  have he₁ : localBarrierConstant*E*W/v*(slice a.n a.d).card ≤
      (localBarrierConstant*E/v)*(peakAtom a/(slice a.n a.d).card)*(slice a.n a.d).card := by
    convert hh'' using 1 <;> ring
  have ht : (((slice a.n a.d).filter P).card : ℝ) ≤ localBarrierConstant*E*peakAtom a/v :=
    (hh.trans he₁).trans_eq (by field_simp [hvol.ne'] <;> ring)
  convert ht using 2 <;> try rfl
  apply congrArg card
  ext X
  simp only [mem_filter]
  exact Iff.rfl

end Window.Recover
