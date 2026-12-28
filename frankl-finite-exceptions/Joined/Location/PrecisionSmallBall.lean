module

public import Joined.Location.Homogeneous
public import Joined.Location.PrefixNormal
public import Joined.Location.SliceDistribution

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The finite-population normal bound gives a small-ball estimate
with an explicit atom error, valid even for shrinking bands. -/
theorem score_small_ball_finite {L d : ℕ} (hd : 0 < d) (hdL : d < L)
    (v : Fin L → ℝ) (hv : ∑ x,v x = 0) (hV : 0 < ∑ x,(v x)^2)
    (B : ℝ) (hB : 0 ≤ B) (hMax : ∀ x, |v x| ≤ B) :
    let σ := √(vfac (univ : Row L) d*(∑ x,(v x)^2))
    ∀ t > 0, density (slice L d) (fun X => |score v X| ≤ t) ≤ (3*t+40*B)/σ := by
  classical
  intro σ t ht
  let S := slice L d
  have hdL' : d < (univ : Row L).card := by simpa only [card_univ,Fintype.card_fin] using hdL
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos (vfac_pos hd hdL') hV)
  have hCDF (y : ℝ) : |density S (fun X => score v X ≤ y)-normalCDF (y/σ)| ≤ 20*B/σ := by
    have h := _root_.Location.slice_cdf_natural_variance (univ : Row L) d hd hdL' v hv hV B 0 hB (fun x _ => hMax x) y
    have he : sprob (univ : Row L) d (fun X => (∑ x ∈ X,v x)+0 ≤ y) =
        density S (fun X => score v X ≤ y) := by
      unfold sprob density S score
      simp only [smean_eq,add_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_one,slice,card_powersetCard,
        card_univ,Fintype.card_fin]
    rw [he,LastTools.Phi_eq_gaussian,abs_zero,add_zero] at h
    exact h
  have hF : (S.filter (fun X => |score v X| ≤ t)) ⊆
      (S.filter (fun X => score v X ≤ t)) \ (S.filter (fun X => score v X ≤ -2*t)) := by
    intro X hX
    obtain ⟨hXS,hXt⟩ := mem_filter.mp hX
    have ht' := abs_le.mp hXt
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hXS,ht'.2⟩,
      fun h => by have h₀ := (mem_filter.mp h).2; linarith only [h₀,ht'.1,ht]⟩
  have hSub : (S.filter (fun X => score v X ≤ -2*t)) ⊆ S.filter (fun X => score v X ≤ t) := by
    intro X hX
    obtain ⟨hXS,hXt⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨hXS,by linarith only [hXt,ht]⟩
  have hBound : density S (fun X => |score v X| ≤ t) ≤
      density S (fun X => score v X ≤ t)-density S (fun X => score v X ≤ -2*t) := by
    unfold density
    rw [← sub_div,← Nat.cast_sub (card_le_card hSub),← card_sdiff_of_subset hSub]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hF) (Nat.cast_nonneg _)
  have hGap := normal_cdf_increment (div_le_div_of_nonneg_right (by linarith only [ht] : -2*t ≤ t) hσ.le)
  have hU := (le_abs_self _).trans (hCDF t)
  have hL := (neg_le_abs _).trans (hCDF (-2*t))
  refine hBound.trans ?_
  rw [show t/σ-(-2*t)/σ = 3*t/σ by ring] at hGap
  have h : (density S fun X => score v X ≤ t)-(density S fun X => score v X ≤ -2*t) ≤
      20*B/σ+20*B/σ+3*t/σ := by linarith only [hGap,hU,hL]
  exact h.trans_eq (by ring)

/-- Homogeneous score normalization in H makes the actual variance
factor (1-1/r). Thus the finite small-ball atom error stays uniform. -/
theorem homogeneous_score_small_ball_finite {r d : ℕ} (hr : 2 ≤ r) (hd : 0 < d)
    (v : Fin (r*d) → ℝ) (hV : HomogeneousScores (r*d) d v) (B : ℝ)
    (hB : 0 ≤ B) (hMax : ∀ x, |v x| ≤ B) :
    ∀ t > 0, density (slice (r*d) d) (fun X => |score v X| ≤ t) ≤ 6*t+80*B := by
  let L := r*d
  have hdL : d < L := by unfold L; simpa only [one_mul] using
    Nat.mul_lt_mul_of_pos_right (show 1 < r by omega) hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hL : 1 < L := (show 1 ≤ d by omega).trans_lt hdL
  have hL' : (0:ℝ) < L := by exact_mod_cast (zero_lt_one.trans hL)
  have he : (d:ℝ)*(∑ x,(v x)^2) = ((L-1:ℕ):ℝ) := by
    have he := hV.2.2
    have hn : (0:ℝ) < (L-1:ℕ) := by exact_mod_cast (show 0 < L-1 by omega)
    exact (div_eq_iff hn.ne').1 he |>.trans (one_mul _)
  have hEnergy : 0 < ∑ x,(v x)^2 := by
    apply pos_of_mul_pos_left _ hd'.le
    rw [mul_comm,he]
    exact_mod_cast (show 0 < L-1 by omega)
  let σ := √(vfac (univ : Row L) d*(∑ x,(v x)^2))
  have hσ : 1/2 ≤ σ := by
    have hEq : vfac (univ : Row L) d*(∑ x,(v x)^2) = 1-1/(r:ℝ) := by
      let E := ∑ x,(v x)^2
      have hN : (0:ℝ) < (L:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hL)
      have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL.le
      have hAux : ((d:ℝ)*E)/((L:ℝ)-1) = 1 := by
        apply (div_eq_iff hN.ne').2
        rw [one_mul,he,Nat.cast_sub hL.le,Nat.cast_one]
      have hRate : (d:ℝ)/L = 1/(r:ℝ) := by
        unfold L
        rw [Nat.cast_mul]
        field_simp
      change vfac (univ : Row L) d*E = _
      unfold vfac
      rw [card_univ,Fintype.card_fin,show (d:ℝ)*((L:ℝ)-d)/((L:ℝ)*((L:ℝ)-1))*E =
        (1-(d:ℝ)/L)*((d:ℝ)*E/((L:ℝ)-1)) by field_simp,hAux,hRate,mul_one]
    unfold σ
    rw [hEq]
    have hR : (2:ℝ) ≤ r := by exact_mod_cast hr
    have hInv : 1/(r:ℝ) ≤ 1/2 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) hR)
    exact (Real.le_sqrt (by norm_num) (by linarith only [hInv])).2 (by linarith only [hInv])
  intro t ht
  have h := score_small_ball_finite hd hdL v hV.2.1 hEnergy B hB hMax t ht
  exact h.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 1/2) hσ).trans_eq (by ring))

end Window.Location
