/-
Volume argument adapted from Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace,
Copyright (c) 2021 Sébastien Gouëzel, Apache 2.0.
-/
module
public import Valtr
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace Valtr
open MeasureTheory Metric Finset
open scoped ENNReal Function

abbrev E := EuclideanSpace ℝ (Fin 2)
def vec (p : Pt) : E := !₂[p.1,p.2]

lemma euclid (p q : Pt) : dist (vec p) (vec q) = gap p q := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, vec, gap, length2]

lemma packing {S : Finset Pt} {p : Pt} {R : ℝ} (hr : 1 ≤ R)
    (hs : ∀ q ∈ S, gap p q ≤ R)
    (sep : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → 1 ≤ gap q r) :
    (S.card:ℝ) ≤ 9 * R^2 := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1/2
  have hd : 0 < δ := by norm_num [δ]
  have hp : 0 < δ+R := by linarith
  have D : Set.Pairwise (S : Set Pt) (Disjoint on fun q => ball (vec q) δ) := by
    intro q hq r hr' ne
    apply ball_disjoint_ball
    rw [euclid, show δ + δ = 1 by norm_num [δ]]
    exact sep q hq r hr' ne
  have sub : (⋃ q ∈ S, ball (vec q) δ) ⊆ ball (vec p) (δ+R) := by
    refine Set.iUnion₂_subset fun q hq => ball_subset_ball' ?_
    rw [dist_comm,euclid]
    exact add_le_add le_rfl (hs q hq)
  have h := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset D fun _ _ => measurableSet_ball] at h
  simp only [μ.addHaar_ball_of_pos _ hd, μ.addHaar_ball_of_pos _ hp,
    finrank_euclideanSpace_fin, sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have k := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ (0:E) zero_lt_one).ne' measure_ball_lt_top.ne).mp h
  have g := ENNReal.toReal_le_of_le_ofReal (by positivity) k
  simp [δ] at g
  nlinarith

/-- Delete a farthest point. With k points left including this one, packing gives
√k ≤ 3r. Its cost is at most 6(√k − √(k−1)), even in a tie. -/
lemma reciprocal {S : Finset Pt} {p : Pt}
    (hs : ∀ q ∈ S, 1 ≤ gap p q)
    (sep : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → 1 ≤ gap q r) :
    ∑ q ∈ S, 1 / gap p q ≤ 6 * Real.sqrt S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | he
    · simp
    obtain ⟨q,hq,hmax⟩ := S.exists_max_image (gap p) he
    have sub := erase_subset q S
    have step := ih _ (erase_ssubset hq) (fun r hr => hs r (sub hr))
      (fun a ha b hb => sep a (sub ha) b (sub hb))
    have hg := hs q hq
    have pos : 0 < gap p q := by linarith
    have bound := packing hg hmax sep
    have hr : Real.sqrt S.card ≤ 3 * gap p q := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by linarith⟩
    have hc : ((S.erase q).card:ℝ) + 1 = S.card := by
      exact_mod_cast card_erase_add_one hq
    have he' := Real.sqrt_le_sqrt (show ((S.erase q).card:ℝ) ≤ S.card by linarith)
    have key : 1 / gap p q ≤ 6 * Real.sqrt S.card - 6 * Real.sqrt (S.erase q).card := by
      rw [div_le_iff₀ pos]
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S.card),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (S.erase q).card), hc,
        mul_le_mul_of_nonneg_left (show Real.sqrt S.card + Real.sqrt (S.erase q).card ≤
          6 * gap p q by linarith) (sub_nonneg.mpr he')]
    rw [← sum_erase_add _ _ hq]
    linarith

/-- Work in original units. A normalized radius R corresponds to radius Rt here. -/
lemma local_cost {S : Finset Pt} {p : Pt} {R t H : ℝ}
    (hr : 0 ≤ R) (ht : 0 < t) (hh : 0 < H)
    (hs : ∀ q ∈ S, 1 ≤ gap p q ∧ gap p q ≤ R*t)
    (sep : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → 1 ≤ gap q r) :
    ∑ q ∈ S, (1 + 8*H*t * (1 / gap p q)) ≤ (9*R^2+288*H*R)*t^2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨q,hq⟩
  · rw [sum_empty]; positivity
  have k := packing ((hs q hq).1.trans (hs q hq).2) (fun z hz => (hs z hz).2) sep
  have a := reciprocal (fun z hz => (hs z hz).1) sep
  have b : Real.sqrt S.card ≤ 3*(R*t) := Real.sqrt_le_iff.mpr ⟨by positivity,by linarith⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (show ∑ z ∈ S, 1 / gap p z ≤ 36*(R*t) by linarith [mul_nonneg hr ht.le])
    (show 0 ≤ 8*H*t by positivity)
  linarith

end Valtr
