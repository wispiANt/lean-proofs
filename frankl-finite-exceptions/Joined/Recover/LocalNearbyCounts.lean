module

public import Joined.Recover.LocalBarrierCounts

@[expose] public section

open Finset
open Classical

namespace Window.Recover

/-- The tail function for positive ranks in Lemma 10.3(b). -/
noncomputable def nearbyCountTail (B z : ℝ) : ℝ :=
  16*Real.exp (4*B/(1/3456 : ℝ))*Real.exp (-z/2)

set_option maxHeartbeats 1500000 in
/-- The finite positive-rank count after a cutoff on the centered rank,
with the large-rank term kept separate. -/
theorem local_nearby_count (a : Parameters) (J Y : ℕ) (B z₀ : ℝ)
    (ha : a.Valid) (hv : 0 < a.ϑ) (hv' : a.ϑ ≤ 1/30000)
    (hSetup : LocalRankSetup a J Y) (hJmem : J ∈ feasibleWidths a)
    (hB : 1 ≤ B) (hz₀ : 1 ≤ z₀)
    (hY : (a.r : ℝ)*(B/a.ϑ^2) ≤ Y) (hY' : (Y : ℝ) ≤ 2*B*a.r/a.ϑ^2) :
    (((slice a.n a.d).filter (fun X => nearbyClass a B J X ∧
      z₀/a.ϑ ≤ centeredAtWidth a X (width a J))).card : ℝ) ≤
      (nearbyCountTail B z₀+4*Real.exp (-(J : ℝ)/16))*peakAtom a/a.ϑ := by
  let b := Split.pure a J
  let v := a.ϑ
  let L := centeredRankSlope b
  let P := fun X => nearbyClass a B J X ∧ z₀/v ≤ centeredAtWidth a X (width a J)
  letI : DecidablePred P := Classical.decPred P
  let F k := rankEventWeight a J k P
  let W := b.W 0
  have hW : 0 ≤ W := rankW_nonneg b 0
  have hR : 0 < a.r := by have := ha.1; omega
  have hcut_value (k : ℕ) (X : Row a.n) (hX : X ∈ b.rank ((k : ℤ)-J)) :
      centeredAtWidth a X (width a J) = (k : ℝ)-J := by
    have hK : prefixCount (width a J) X = k := by
      have h : ((prefixCount (width a J) X : ℕ) : ℤ)-J=(k : ℤ)-J := (mem_filter.mp hX).2
      omega
    unfold centeredAtWidth
    rw [hK]
    have he : (a.r : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    have hw : (width a J : ℝ)=(a.t : ℝ)+a.r*J := by simp [width]
    rw [hw]
    field_simp [he]
    ring
  have hzero (k : ℕ) (hk : (k : ℝ)-J < z₀/v) : F k=0 := by
    have he : ((b.rank ((k : ℤ)-J)).filter P) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun X hx => ?_
      have hX := mem_filter.mp hx
      exact hk.not_ge ((hcut_value k X hX.1) ▸ hX.2.2)
    change b.W ((k : ℤ)-J)*density (b.rank ((k : ℤ)-J)) P = 0
    unfold density
    rw [he,card_empty,Nat.cast_zero,zero_div,mul_zero]
  have hFar (i : ℕ) : F (J+1+i) ≤ b.W ((i+1 : ℕ) : ℤ) := by
    have he : ((J+1+i : ℕ) : ℤ)-J=(i+1 : ℕ) := by omega
    simpa only [he,b] using rankEventWeight_le a J (J+1+i) P
  have hCut (i : ℕ) (_ : i < a.d-J) (hi : v*(i+1 : ℕ) < z₀) : F (J+1+i)=0 := by
    apply hzero
    have hvp : 0 < v := hv
    have hh : ((i+1 : ℕ) : ℝ) < z₀/v := by
      apply (lt_div_iff₀ hvp).mpr
      rw [mul_comm]
      exact hi
    rw [show ((J+1+i : ℕ) : ℝ)-(J : ℝ) = ((i+1 : ℕ) : ℝ) by
      push_cast
      ring]
    exact hh
  have hMid (i : ℕ) (hi : i < a.d-J) (hi' : i < J) :
      F (J+1+i) ≤ (4*W)*Real.exp
        (3*v*(i+1 : ℕ)-(1/3456 : ℝ)*min (((i+1 : ℕ) : ℝ)) (((i+1 : ℕ) : ℝ)^2*v^2/B)) := by
    let k := J+1+i
    let z : ℝ := (i+1 : ℕ)
    have he : (k : ℤ)-J=(i+1 : ℕ) := by dsimp [k]; omega
    by_cases hp : (b.rank ((k : ℤ)-J)).Nonempty
    · have hk : k ≤ a.d := by dsimp [k]; omega
      have hk₂ : k ≤ 2*J := by dsimp [k]; omega
      have hz : (k : ℝ)-J=z := by dsimp [k,z]; push_cast; ring
      have h₂ : density (b.rank ((k : ℤ)-J)) P ≤
          4*Real.exp (-((1/3456 : ℝ)*min z (z^2*v^2/B))) := by
        have hRaw := nearby_rank_rescaled a J k Y B hR hv hB hSetup hY hY' hk
          (by dsimp [k]; omega) hk₂ hp
        dsimp only at hRaw
        rw [hz] at hRaw
        exact (rank_density_mono (b.rank ((k : ℤ)-J)) P (nearbyClass a B J)
          (fun _ _ hp => hp.1)).trans hRaw
      have henv' : b.W ((k : ℤ)-J) ≤ W*Real.exp (3*v*z) := by
        rw [he]
        apply (rank_exponential_envelope b hSetup.cut_lt.le hSetup.inside_le hSetup.inside_pos
          hSetup.inside_lt hSetup.outside_pos hSetup.outside_lt _).trans
        have h : L*z ≤ 3*v*z := mul_le_mul_of_nonneg_right hSetup.slope_upper (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hW
      change b.W ((k : ℤ)-J)*density (b.rank ((k : ℤ)-J)) P ≤
        4*W*Real.exp (3*v*z-(1/3456 : ℝ)*min z (z^2*v^2/B))
      rw [show 3*v*z-(1/3456 : ℝ)*min z (z^2*v^2/B) =
        3*v*z+ -((1/3456 : ℝ)*min z (z^2*v^2/B)) by ring, Real.exp_add]
      calc
        _ ≤ (W*Real.exp (3*v*z))*(4*Real.exp (-((1/3456 : ℝ)*min z (z^2*v^2/B)))) :=
          mul_le_mul henv' h₂ (rank_density_nonneg _ _) (by positivity)
        _ = _ := by ring
    · change ¬ ((Split.pure a J).rank ((k : ℤ)-J)).Nonempty at hp
      change rankEventWeight a J k P ≤ _
      rw [rankEventWeight_zero a J k P hp]
      positivity
  have hSum := local_positive_tail_sum hv (by linarith)
    (by linarith only [hB] : 0 < B) (by norm_num : (0 : ℝ) < 1/3456)
    (by linarith only [hv'] : 4*v ≤ 1/3456) (by positivity : 0 ≤ 4*W) J (a.d-J)
    (fun i => F (J+1+i)) (fun i => b.W ((i+1 : ℕ) : ℤ))
    (fun _ => rankW_nonneg _ _) hCut hMid (fun i _ _ => hFar i)
  have hFarMass := rank_right_mass b hSetup.cut_lt.le hSetup.inside_le hSetup.inside_pos
    hSetup.inside_lt hSetup.outside_pos hSetup.outside_lt
    (hSetup.slope_upper.trans (by linarith only [hv'])) (a.d-J)
  have hRight : ∑ i ∈ range (a.d-J), b.W (((J+i)+1 : ℕ) : ℤ) ≤ (4*Real.exp (-(J : ℝ)/16)*W)/v := by
    have hh : ∑ i ∈ range (a.d-J), b.W (((J+i)+1 : ℕ) : ℤ) ≤ 4*Real.exp (-(J : ℝ)/16)*W := by
      simpa only [show b.K=J from rfl,W,Nat.add_right_comm] using hFarMass
    refine hh.trans (le_div_self (by positivity) hv (by linarith only [hv']))
  have hZero : ∑ i ∈ range (J+1), F (J-i) = 0 :=
    sum_eq_zero fun i _ => hzero (J-i) (by
      have hh : ((J-i : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.sub_le J i
      have hp : 0 < z₀/v := by positivity
      linarith only [hh,hp])
  have hFinal : ∑ k ∈ range (a.d+1), F k ≤
      (nearbyCountTail B z₀+4*Real.exp (-(J : ℝ)/16))*W/v := by
    rw [sum_rank_sides F hSetup.inside_le,hZero,zero_add]
    refine hSum.trans ((add_le_add_right hRight _).trans_eq ?_)
    unfold nearbyCountTail
    ring
  have hdl : a.d ≤ a.n := by have := ha.2.2; omega
  have hvol : (0 : ℝ) < (slice a.n a.d).card := by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hdl
  have hPeak : W ≤ peakAtom a/(slice a.n a.d).card := by
    unfold W Split.W
    rw [pure_rank_count a hSetup.inside_le hSetup.cut_lt.le]
    exact div_le_div_of_nonneg_right (peak_atom_dominates a hJmem) hvol.le
  have hCount := event_count_over_ranks b P
  change (((slice a.n a.d).filter P).card : ℝ)/(slice a.n a.d).card = ∑ k ∈ range (a.d+1), F k at hCount
  have hh := (div_le_iff₀ hvol).mp (hCount.trans_le hFinal)
  have hT : 0 ≤ nearbyCountTail B z₀+4*Real.exp (-(J : ℝ)/16) := by unfold nearbyCountTail; positivity
  let T := nearbyCountTail B z₀+4*Real.exp (-(J : ℝ)/16)
  have hu : W*(slice a.n a.d).card ≤ peakAtom a := (le_div_iff₀ hvol).mp hPeak
  have ht : (((slice a.n a.d).filter P).card : ℝ) ≤ T*peakAtom a/v := by
    refine hh.trans ?_
    calc
      _ = T*(W*(slice a.n a.d).card)/v := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hT) hv.le
  convert ht using 2 <;> try rfl
  apply congrArg card
  ext X
  simp only [mem_filter]
  exact Iff.rfl

end Window.Recover
