module

public import Joined.Location.PrefixExtremeMoment
public import Joined.Location.RightRankCovariance

@[expose] public section

namespace Window.Location

open Finset LastTools

theorem prefix_suffix_centered_rank {L d b : ℕ} (hL : 0 < L) (hb : b ≤ L)
    (X : Row L) (hX : X.card = d) :
    ((d-prefixCount b X:ℕ):ℝ)-(d:ℝ)/L*(L-b:ℕ) =
      -((prefixCount b X:ℝ)-(d:ℝ)/L*b) := by
  have hp : prefixCount b X ≤ d := by
    rw [← hX]
    exact card_le_card inter_subset_left
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [Nat.cast_sub hp,Nat.cast_sub hb]
  field_simp
  <;> ring

theorem suffix_rank_sixth_moment {L d b : ℕ} (hL : 0 < L) (hd : d ≤ L) (hb : b ≤ L) :
    let μ := (d:ℝ)/L*(L-b:ℕ)
    let V := μ*(1-((L-b:ℕ):ℝ)/L)
    smean (univ : Row L) d (fun X => |((d-prefixCount b X:ℕ):ℝ)-μ|^(6:ℝ)) ≤
      momC 6 * (V^3+V) := by
  intro μ V
  have h := prefix_rank_sixth_moment hL hd hb
  rw [smean_congr (fun X _ hX => by rw [show _ = _ from prefix_suffix_centered_rank hL hb X hX,abs_neg])]
  refine h.trans_eq ?_
  have hVar : (d:ℝ)/L*b*(1-(b:ℝ)/L) = V := by
    have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    unfold V μ
    rw [Nat.cast_sub hb]
    field_simp
    <;> ring
  simp only [hVar]

theorem suffix_rank_mean {L d b : ℕ} (hL : 0 < L) (hd : d ≤ L) (hb : b ≤ L) :
    smean (univ : Row L) d (fun X => ((d-prefixCount b X:ℕ):ℝ)) =
      (d:ℝ)/L*(L-b:ℕ) := by
  let μ := (d:ℝ)/L*(L-b:ℕ)
  have hd' : d ≤ (univ : Row L).card := by simpa using hd
  have hh := smean_congr (M := (univ : Row L)) (k := d)
    (fun X _ hX => prefix_suffix_centered_rank hL hb X hX)
  simp only [neg_sub] at hh
  rw [smean_sub,smean_const hd',smean_sub,smean_const hd',
    prefix_rank_mean hL hd hb,sub_self] at hh
  linarith only [hh]

theorem suffix_rank_zero_mass {L d b : ℕ} (hL : 0 < L) (hd : d ≤ L) (hb : b ≤ L) :
    1-(d:ℝ)/L*(L-b:ℕ) ≤ naturalRankWeight L d b d := by
  let a (j : ℕ) : ℝ := if j = 0 then 1 else 0
  have he : smean (univ : Row L) d (fun X => a (d-prefixCount b X)) =
      naturalRankWeight L d b d := by
    have h : expectation (slice L d) (fun X => a (d-prefixCount b X)) =
        naturalRankWeight L d b d := by
      rw [suffix_rank_weighted_mean hb a]
      exact (sum_eq_single 0 (fun j _ hj => by simp [a,hj])
        (fun hj => False.elim (hj (mem_range.mpr (Nat.succ_pos d))))).trans (by simp [a])
    simpa only [smean_eq,expectation,slice,card_powersetCard] using h
  rw [← he]
  have hd' : d ≤ (univ : Row L).card := by simpa using hd
  have hpt (X : Row L) : 1-((d-prefixCount b X:ℕ):ℝ) ≤ a (d-prefixCount b X) := by
    by_cases hX : d-prefixCount b X = 0
    · simp [a,hX]
    · have hpos : (1:ℝ) ≤ (d-prefixCount b X:ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hX
      simpa only [a,ite_eq_right hX] using sub_nonpos.mpr hpos
  have hh := smean_mono (M := (univ : Row L)) (k := d) (fun X _ _ => hpt X)
  rwa [smean_sub,smean_const hd',suffix_rank_mean hL hd hb] at hh

end Window.Location
