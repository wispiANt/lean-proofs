module

public import Joined.Location.AuxiliaryAtoms
public import Joined.Location.PrecisionBandGeometry
public import Joined.Location.PrecisionPartCoordinates

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

private noncomputable def castScore {L L' : ℕ} (he : L = L') (v : Fin L → ℝ) : Fin L' → ℝ :=
  cast (congrArg (fun n => Fin n → ℝ) he) v

private theorem cast_score_centered {L L' : ℕ} (he : L = L') (v : Fin L → ℝ)
    (hv : ∑ x,v x = 0) : ∑ x,castScore he v x = 0 := by subst L'; exact hv

private theorem cast_score_max {L L' : ℕ} (he : L = L') (v : Fin L → ℝ) (B : ℝ)
    (hv : ∀ x, |v x| ≤ B) : ∀ x, |castScore he v x| ≤ B := by subst L'; exact hv

private theorem cast_score_part_slope {L L' : ℕ} (he : L = L') (m : ℕ) (v : Fin L → ℝ) :
    precisionPartSlope m (castScore he v) = precisionPartSlope m v := by subst L'; rfl

private theorem cast_score_part_variance {L L' : ℕ} (he : L = L') (m : ℕ) (r : ℝ) (v : Fin L → ℝ) :
    precisionPartVariance m r (castScore he v) = precisionPartVariance m r v := by subst L'; rfl

private theorem cast_score_rank_mean {L L' : ℕ} (he : L = L') (d m k : ℕ) (y : ℝ) (v : Fin L → ℝ) :
    expectation (naturalRank L' d m k) (fun X => |halfspaceScore (castScore he v) X-y|) =
    expectation (naturalRank L d m k) (fun X => |halfspaceScore v X-y|) := by subst L'; rfl

set_option maxHeartbeats 1000000 in
/-- The conditional sign error of the second clip decays away from
the block cutoff on the actual auxiliary rank band. -/
theorem location_precision_conditional_sign {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K h : ℕ → ℕ} (hLoc : LocationWidths s K)
    (hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ 2)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (B : ℝ) (hB : 0 < B)
    (hv : ∀ᶠ i in atTop, let a := s.params i
      let b' := Split.pure (auxiliaryParameters a (h i)) (K i)
      (∑ x,v i x) = 0 ∧ maxAbs (v i) ≤ B/b'.P ∧
      (1/2:ℝ)/b'.P ≤ precisionPartSlope b'.m (v i)) :
    let c := min ((1/2:ℝ)^2/64) ((1/2:ℝ)/(16*(2*B)))
    ∀ᶠ i in atTop, let a := s.params i
      let b' := Split.pure (auxiliaryParameters a (h i)) (K i)
      let V := 4*precisionPartVariance b'.m a.r (v i)+1/(K i:ℝ)
      ∀ j : ℤ, |j| ≤ locationBandRadius (K i) → 4 ≤ |j| →
        rankTestMean b' (fun X => |halfspaceScore (v i) X-precisionRankCut j|) j ≤
          4*Real.exp (-c*min ((|(j:ℝ)|)^2/(b'.P^2*V)) |(j:ℝ)|) := by
  intro c
  obtain ⟨D,hD,hGeo⟩ := location_precision_band_geometry hs hCase hLoc hh
  filter_upwards [hGeo,hv,hh,hLoc.1,(location_rank_tendsto hs hCase hLoc).eventually_gt_atTop 0] with
    i hGeo hV hH hLoc hK
  intro a b' V j hj hj₄
  let L := a.r*a.d
  let b := Split.pure a (K i)
  let m := b'.m
  let N := b'.N
  let P := b'.P
  let h₀ := ((a.t-h i:ℕ):ℝ)/a.r
  have hr : 0 < a.r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
  have hr' : (0:ℝ) < a.r := by exact_mod_cast hr
  have hd : 0 < a.d := hK.trans_le hLoc.1
  have hK' : (0:ℝ) < K i := by exact_mod_cast hK
  have hP : 0 < P := Real.sqrt_pos.mpr hK'
  have hV' : 0 < V := add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (precision_part_variance_nonneg m a.r (v i) hr'.le))
    (div_pos zero_lt_one hK')
  have hn : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hbM : b'.m ≤ b.m := hGeo.1
  have hmL : m ≤ L := hbM.trans (hLoc.2.le.trans hn)
  have hmN : m+N = L := Nat.add_sub_of_le hmL
  let u := castScore hmN.symm (v i)
  obtain ⟨k,l,hk,hl,hD,hk₀,hkm,hl₀,hlN,hRates⟩ := hGeo.2.2.2.2.2 j hj
  have hPos : 0 < |(k:ℝ)-K i| := by
    have hj' : (4:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast hj₄
    have he : (k:ℝ) = (K i:ℝ)+j := by exact_mod_cast hk
    rw [he,add_sub_cancel_left]
    exact (by norm_num : (0:ℝ) < 4).trans_le hj'
  have hsep : 2*|h₀| ≤ |(k:ℝ)-K i| := by
    have hj' : (4:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast hj₄
    have he : (k:ℝ) = (K i:ℝ)+j := by exact_mod_cast hk
    rw [he,add_sub_cancel_left,abs_of_nonneg (show 0 ≤ h₀ by unfold h₀; positivity)]
    exact (show 2*h₀ ≤ 4 by have : h₀ ≤ 2 := hH.2; linarith).trans hj'
  have hMean : ((k:ℝ)+l)/((m+N:ℕ):ℝ)*m = (K i:ℝ)+h₀ := by
    rw [← Nat.cast_add,hD,hmN]
    exact auxiliary_prefix_mean a (K i) (h i) hr hd
  have hSl : (1/2:ℝ)/P ≤ precisionPartSlope m u := by
    rw [cast_score_part_slope]
    exact hV.2.2
  have hMax (x : Fin L) : |v i x| ≤ B/P := by
    have h := le_sup (f := fun y => (|v i y|).toNNReal) (mem_univ x)
    have hh : |v i x| ≤ maxAbs (v i) := by
      unfold maxAbs
      rw [← Real.coe_toNNReal _ (abs_nonneg _)]
      exact NNReal.coe_le_coe.mpr h
    exact hh.trans hV.2.1
  have hVar : 4*precisionPartVariance m a.r u ≤ V := by
    rw [cast_score_part_variance]
    exact le_add_of_nonneg_right (by positivity)
  have h := precision_rank_disagreement_of_variance hGeo.2.2.1
    (hGeo.2.2.2.1.trans_le hGeo.2.1) hkm.le (hlN.le.trans hGeo.2.1)
    u (cast_score_centered _ _ hV.1) a.r P (1/2) B V h₀ hr' hP (by norm_num) hB hV'
    (K i) hMean hSl (cast_score_max _ _ _ hMax) hRates hVar hPos hsep
  have hej : (k:ℤ)-K i = j := by omega
  have hRaw : expectation (naturalRank (m+N) (k+l) m k) (fun X =>
      |halfspaceScore u X-precisionRankCut ((k:ℤ)-K i)|) ≤
      4*Real.exp (-c*min ((|((((k:ℤ)-K i):ℤ):ℝ)|)^2/(P^2*V))
        |((((k:ℤ)-K i):ℤ):ℝ)|) := h
  have hFinal : expectation (naturalRank L a.d m k)
      (fun X => |halfspaceScore (v i) X-precisionRankCut j|) ≤
      4*Real.exp (-c*min ((|(j:ℝ)|)^2/(P^2*V)) |(j:ℝ)|) := by
    have hEq := cast_score_rank_mean hmN.symm (k+l) m k (precisionRankCut j) (v i)
    conv at hEq => rhs; rw [hD]
    have hRaw' : expectation (naturalRank (m+N) (k+l) m k)
        (fun X => |halfspaceScore u X-precisionRankCut j|) ≤
        4*Real.exp (-c*min ((|(j:ℝ)|)^2/(P^2*V)) |(j:ℝ)|) := by
      simpa only [hej] using hRaw
    exact hEq.symm.le.trans hRaw'
  have hRank : b'.rank j = naturalRank L a.d m k := by
    have he : (k:ℤ)-b'.K = j := hej
    exact he ▸ signed_rank_eq_natural_rank b' k
  unfold rankTestMean
  rw [hRank]
  exact hFinal

end Window.Location
