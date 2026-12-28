module

public import Joined.PrivateCutoffRankSum
public import Joined.Tree.CurvatureActualSingleTerm
public import Joined.Tree.CurvatureAmbientPairReads

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

/-- The first marginal term of the ordinary trial expansion is
the actual disjoint pair with offsets i and 0. -/
theorem curvature_ambient_single_read {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (i : ℤ) (hi : |i| ≤ (M : ℤ)) (c : Fin a.n → ℝ) (P : ℝ) (h : ℝ → ℝ) :
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    let Z (U : Row b.m) (V : Row b.N) := score c (rankPairRow b hm (U,V))/P
    (𝔼 o : ChainOrders b, curvatureAmbientFirst f hm o i*h (score c (curvatureAmbientAggregate hm o i)/P)) =
      disjointRankMean k l b.K b.g (fun U V X Y => curvatureTrialMeanProfile f i (rankPairRow b hm (U,V))*
        h (Z U V+Z X Y)) := by
  intro k l Z
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  have hI : k+b.K ≤ b.m := by dsimp only [k]; omega
  have hO : l+b.g ≤ b.N := by dsimp only [l]; omega
  have hh := curvature_actual_disjoint_split_law hm hI hO
    (fun A B => curvatureTrialMeanProfile f i A*h (score c A/P+score c B/P))
  refine (expect_congr rfl (fun o _ => ?_)).trans hh
  have he := curvature_ordinary_aggregate_read hm o i 0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  simp only [add_zero] at he
  rw [he,add_div]
  simp only [curvatureAmbientFirst,curvatureAmbientRow,Int.add_zero,Int.sub_zero,Int.toNat_natCast,k,l]

theorem curvature_trial_mean_on_chain {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (o : ChainOrders b) :
    (∑ i ∈ Ioc (-(M : ℤ)) (M : ℤ), curvatureTrialMeanProfile f i ((chainOfOrders o).row i)) =
      ∑ u, f.weight u*(f.cutoff o u : ℝ) := by
  let J := Ioc (-(M : ℤ)) (M : ℤ)
  have hPoint (u : Fin f.count) :
      (∑ i ∈ J, curvatureTrialProfile f u i ((chainOfOrders o).row i)) = (f.cutoff o u : ℝ) := by
    obtain ⟨ht₁,ht₂⟩ := clippedCutoff_bounds (-(M : ℤ)) L (hf.2.2 u).2.2.2.2.2.2.1
      (fun i => f.test u i ((chainOfOrders o).row i) = true)
    let T := f.cutoff o u
    change -(M : ℤ) ≤ T at ht₁
    change T ≤ L at ht₂
    have hHi : L ≤ (M : ℤ) := (hf.2.2 u).2.2.2.2.2.2.2.1
    have h (i : ℤ) (hi : i ∈ J) :
        curvatureTrialProfile f u i ((chainOfOrders o).row i) =
          (if i ≤ T then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0) := by
      have hi₁ := (mem_Ioc.mp hi).1
      unfold curvatureTrialProfile
      rw [if_neg (not_le.mpr hi₁)]
      by_cases hL : L < i
      · rw [if_pos hL,if_neg (not_le.mpr (ht₂.trans_lt hL))]
      · simp only [hL,ite_false,← clipped_chain_survival f hf o u i hi₁,T]
    rw [sum_congr rfl h]
    -- The reference rank zero has signed count zero.
    have count (j : ℤ) (hj₁ : -(M : ℤ) ≤ j) (hj₂ : j ≤ (M : ℤ)) :
        (∑ i ∈ J, if i ≤ j then (1 : ℝ) else 0) = (j : ℝ)+M := by
      classical
      rw [← sum_filter]
      have he : J.filter (· ≤ j) = Ioc (-(M : ℤ)) j := by
        ext i
        simp only [J,mem_filter,mem_Ioc]
        omega
      rw [he,sum_const,nsmul_eq_mul,mul_one,Int.card_Ioc]
      norm_cast
      omega
    rw [sum_sub_distrib,count T ht₁ (ht₂.trans hHi),count 0 (by omega) (by omega)]
    push_cast
    ring
  change (∑ i ∈ J, ∑ u, f.weight u*curvatureTrialProfile f u i ((chainOfOrders o).row i)) = _
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by rw [← mul_sum,hPoint]

/-- First single sum compared to the true private cutoff with its
central two-row weight. -/
theorem curvature_actual_first_single_sum :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
      (P : ℝ) (hP : 0 < P) (hMP : (M : ℝ) ≤ P) (h : ℝ → ℝ)
      (hd : ContDiff ℝ 4 (fun x => (h x : ℂ))) (hs : HasCompactSupport (fun x => (h x : ℂ))),
    let J := Ioc (-(M : ℤ)) (M : ℤ)
    let v (p : ChainOrders b) := score c ((chainOfOrders p).row 0)/P
    let H : ℝ → ℂ := fun x => h x
    |(∑ i ∈ J, 𝔼 o : ChainOrders b, curvatureAmbientFirst f hm o i*
        h (score c (curvatureAmbientAggregate hm o i)/P))-
      (𝔼 o ∈ centralDisjointOrders b, (∑ u, f.weight u*(f.cutoff o.1 u : ℝ))*h (v o.1+v o.2))| ≤
      C*(M : ℝ)^2/(min b.K b.g : ℕ)*(∫ t, (1+t^2)*‖𝓕 H t‖) := by
  obtain ⟨K₀,C,hC,H⟩ := curvature_actual_single_trial_term
  refine ⟨K₀,2*C,by positivity,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀' m c hc P hP hMP h hd hs J v h'
  let K := ((min b.K b.g : ℕ) : ℝ)
  let W := ∫ t, (1+t^2)*‖𝓕 h' t‖
  let A (i : ℤ) := 𝔼 o : ChainOrders b, curvatureAmbientFirst f hm o i*
    h (score c (curvatureAmbientAggregate hm o i)/P)
  let B (i : ℤ) := 𝔼 o ∈ centralDisjointOrders b, curvatureTrialMeanProfile f i ((chainOfOrders o.1).row i)*
    h (v o.1+v o.2)
  have hB : (𝔼 o ∈ centralDisjointOrders b, (∑ u, f.weight u*(f.cutoff o.1 u : ℝ))*h (v o.1+v o.2)) =
      ∑ i ∈ J,B i := by
    change _ = ∑ i ∈ J, 𝔼 o ∈ centralDisjointOrders b,
      curvatureTrialMeanProfile f i ((chainOfOrders o.1).row i)*h (v o.1+v o.2)
    rw [← expect_sum_comm]
    exact expect_congr rfl fun o _ => by
      rw [← sum_mul,curvature_trial_mean_on_chain f hf o.1]
  rw [hB,← sum_sub_distrib]
  have he (i : ℤ) (hi : i ∈ J) : |A i-B i| ≤ C*(M : ℝ)/K*W := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have hR := abs_le.mpr ⟨h₁.le,h₂⟩
    have hc₁ := H f hf hm hKM hgM hKi hgi hK₀' m c hc P hP hMP
      (curvatureTrialMeanProfile f i) (curvature_trial_mean_profile_abs f hf i) i hR h hd hs
    dsimp only [A]
    rw [curvature_ambient_single_read f hm hKM hgM hKi hgi i hR c P h]
    exact hc₁
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum he).trans_eq ?_)
  have hcard : J.card = 2*M := by dsimp only [J]; rw [Int.card_Ioc]; omega
  simp only [sum_const,hcard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,K,W]
  ring

end WindowTree
