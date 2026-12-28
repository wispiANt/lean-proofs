module

public import Joined.Location.EndRankMean
public import Joined.Location.ExtremeCell
public import Joined.Location.PrefixNormal

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- A prefix count has the stated centered sixth-moment bound on a
finite slice. Small end cells have uniformly bounded sixth moments. -/
theorem prefix_rank_sixth_moment {L d B : ℕ} (hL : 0 < L) (hd : d ≤ L)
    (hB : B ≤ L) :
    let p := (d:ℝ)/L
    let μ := p*B
    let V := μ*(1-(B:ℝ)/L)
    smean (univ : Row L) d (fun X => |(prefixCount B X:ℝ)-μ|^(6:ℝ)) ≤
      momC 6 * (V^3+V) := by
  intro p μ V
  let v := prefixCoeff L B
  have hv : ∑ x ∈ (univ : Row L), v x = 0 := prefix_coeff_centered hL hB
  have hd' : d ≤ (univ : Row L).card := by simpa using hd
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hBL : (B:ℝ)/L ≤ 1 := (div_le_one hL').2 (by exact_mod_cast hB)
  have hMax (x : Fin L) (_ : x ∈ (univ : Row L)) : |v x| ≤ 1 := by
    have he : (0:ℝ) ≤ (B:ℝ)/L := by positivity
    unfold v prefixCoeff
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  have hV : (d:ℝ)/(univ : Row L).card*(∑ x ∈ (univ : Row L), v x^2) = V := by
    rw [card_univ,Fintype.card_fin,prefix_coeff_second_moment hL hB]
    unfold V μ p
    ring
  have hScore (X : Row L) (_ : X ⊆ univ) (hX : X.card = d) :
      (∑ x ∈ X, v x) = (prefixCount B X:ℝ)-μ := by
    have he := score_prefix_coeff (m := B) (mem_slice.mpr hX)
    change (∑ x ∈ X,v x) = _ at he
    rw [he]
    unfold μ p
    ring
  have h := smean_abs_rpow hd' hv zero_le_one hMax (by norm_num : (2:ℝ) ≤ 6)
  rw [hV,smean_congr (fun X hX hX' => congrArg (fun z : ℝ => |z|^(6:ℝ)) (hScore X hX hX'))] at h
  have hV₀ : 0 ≤ V := by rw [← hV]; positivity
  convert h using 2
  norm_num [Real.rpow_natCast]
  rw [show (√V)^6 = ((√V)^2)^3 by ring, Real.sq_sqrt hV₀]

theorem prefix_rank_mean {L d B : ℕ} (hL : 0 < L) (hd : d ≤ L) (hB : B ≤ L) :
    smean (univ : Row L) d (fun X => (prefixCount B X:ℝ)) = (d:ℝ)/L*B := by
  let v := prefixCoeff L B
  let μ := (d:ℝ)/L*B
  have hv : ∑ x ∈ (univ : Row L), v x = 0 := prefix_coeff_centered hL hB
  have hd' : d ≤ (univ : Row L).card := by simpa using hd
  have hScore (X : Row L) (_ : X ⊆ univ) (hX : X.card = d) :
      (∑ x ∈ X, v x) = (prefixCount B X:ℝ)-μ := by
    have he := score_prefix_coeff (m := B) (mem_slice.mpr hX)
    change (∑ x ∈ X,v x) = _ at he
    rw [he]
    unfold μ
    ring
  have h := smean_linear hd' v
  rw [hv,mul_zero,smean_congr hScore,smean_sub,smean_const hd'] at h
  linarith only [h]

set_option maxHeartbeats 700000 in
/-- The empty rank atom is large when the mean count is small. -/
theorem prefix_rank_zero_mass {L d B : ℕ} (hL : 0 < L) (hd : d ≤ L) (hB : B ≤ L) :
    1-(d:ℝ)/L*B ≤ naturalRankWeight L d B 0 := by
  let a (j : ℕ) : ℝ := if j = 0 then 1 else 0
  have he : smean (univ : Row L) d (fun X => a (prefixCount B X)) = naturalRankWeight L d B 0 := by
    have h : expectation (slice L d) (fun X => a (prefixCount B X)) =
        naturalRankWeight L d B 0 := by
      rw [natural_rank_weighted_mean hB a]
      exact (sum_eq_single 0 (fun j _ hj => by simp [a,hj])
        (fun hj => False.elim (hj (mem_range.mpr (Nat.succ_pos d))))).trans (by simp [a])
    simpa only [smean_eq,expectation,slice,card_powersetCard] using h
  rw [← he]
  have hd' : d ≤ (univ : Row L).card := by simpa using hd
  have hpt (X : Row L) : 1-(prefixCount B X:ℝ) ≤ a (prefixCount B X) := by
    by_cases hX : prefixCount B X = 0
    · simp [a,hX]
    · have hpos : (1:ℝ) ≤ prefixCount B X := by exact_mod_cast Nat.pos_of_ne_zero hX
      simpa only [a,ite_eq_right hX] using sub_nonpos.mpr hpos
  have hh := smean_mono (M := (univ : Row L)) (k := d) (fun X _ _ => hpt X)
  rwa [smean_sub,smean_const hd',prefix_rank_mean hL hd hB] at hh

end Window.Location
