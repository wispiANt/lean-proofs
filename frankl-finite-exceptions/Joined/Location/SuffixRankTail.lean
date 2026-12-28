module

public import Joined.Location.RankTail
public import Joined.Location.RegressionFinite
public import Joined.Location.RightExtremeRegression
public import Joined.Location.SuffixExtremeMoment

@[expose] public section

namespace Window.Location

open Finset LastTools

theorem reflected_end_interval {L b : ℕ} (hb : b ≤ L) :
    (initialSegment L (L-b)).map (Fin.revPerm (n := L)).toEmbedding =
      (initialSegment L b)ᶜ := by
  ext x
  simp only [mem_map_equiv,Fin.revPerm_symm,Fin.revPerm_apply,mem_initialSegment,
    mem_compl,not_lt,Fin.val_rev]
  have h := x.isLt
  omega

/-- Reflection carries the suffix rank law to the prefix rank law of
the same width, so its Bernstein parameter uses the short part. -/
theorem suffix_rank_bernstein {L d b : ℕ} (hd : 0 < d) (hdL : d ≤ L)
    (hb : 0 < b) (hbL : b < L) (z : ℝ) (hz : 0 ≤ z) :
    let μ := (d:ℝ)*(L-b:ℕ)/L
    sprob (univ : Row L) d (fun X => z ≤ |((d-prefixCount b X:ℕ):ℝ)-μ|) ≤
      2*Real.exp (-(1/4:ℝ)*min (z^2/μ) z) := by
  intro μ
  let π := Fin.revPerm (n := L)
  let J (X : Row L) := prefixCount (L-b) X
  let g (X : Row L) : ℝ := if z ≤ |(J X:ℝ)-μ| then 1 else 0
  have hP (X : Row L) (hX : X.card = d) : J (X.map π.toEmbedding) = d-prefixCount b X := by
    unfold J prefixCount
    have hA : (initialSegment L b)ᶜ.map π.toEmbedding = initialSegment L (L-b) := by
      rw [← reflected_end_interval hbL.le,map_map]
      have he : π.toEmbedding.trans π.toEmbedding = Function.Embedding.refl _ := by
        ext x
        simp [π]
      rw [he,map_refl]
    rw [← hA,← map_inter,card_map]
    exact suffix_count_inter_compl X hX
  have h := _root_.Location.smean_map_permutation (univ : Row L) d π (by simp) g
  have hEq : smean (univ : Row L) d (fun X => g (X.map π.toEmbedding)) =
      sprob (univ : Row L) d (fun X => z ≤ |((d-prefixCount b X:ℕ):ℝ)-μ|) := by
    unfold sprob
    exact smean_congr fun X _ hX => by unfold g; rw [hP X hX]
  rw [hEq] at h
  exact h.trans_le (prefix_rank_bernstein hd hdL (Nat.sub_pos_of_lt hbL)
    (Nat.sub_lt (hb.trans hbL) hb) z hz)

end Window.Location

namespace Window.Location

open Finset LastTools

/-- The reflected suffix rank has the same weighted moments as the
prefix of equal size. -/
theorem suffix_prefix_rank_moment {L d b : ℕ} (hb : b ≤ L) (a : ℕ → ℝ) :
    smean (univ : Row L) d (fun X => a (d-prefixCount b X)) =
      smean (univ : Row L) d (fun X => a (prefixCount (L-b) X)) := by
  let π := Fin.revPerm (n := L)
  let g (X : Row L) := a (prefixCount (L-b) X)
  have h := _root_.Location.smean_map_permutation (univ : Row L) d π (by simp) g
  refine (smean_congr fun X _ hX => ?_).trans h
  unfold g prefixCount
  have hA : ((initialSegment L b)ᶜ).map π.toEmbedding = initialSegment L (L-b) := by
    rw [← reflected_end_interval hb,map_map]
    have he : π.toEmbedding.trans π.toEmbedding = Function.Embedding.refl _ := by ext x; simp [π]
    rw [he,map_refl]
  rw [← hA,← map_inter,card_map]
  congr 1
  exact (suffix_count_inter_compl X hX).symm

end Window.Location
