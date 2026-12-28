module

public import Joined.Tree.CurvatureAggregateActualBudget
public import Joined.Tree.CurvatureCutoffMass
public import Joined.Tree.CurvatureTrialRankSum
public import Joined.Tree.CurvatureTrialSecondSingle

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

/-- Assemble the actual second weighted residual estimate from
the rankwise adjacent-split bound. The two single sums and the
movement of the aggregate weight use their actual cutoff laws. -/
theorem curvature_second_weight_from_adjacent :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (hSize : b.K+b.g = a.d) (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
      (m : ℝ) (c : Fin a.n → ℝ) (hc : f.Projected m c)
      (P B : ℝ) (hP : 0 < P) (hMP : (M : ℝ) ≤ P) (hB : 0 ≤ B) (h h' : ℝ → ℝ)
      (hLip : ∀ x, |h' x| ≤ B)
      (hTaylor : ∀ x y, |h (x+y)-h x-h' x*y| ≤ B*y^2)
      (hd : ContDiff ℝ 4 (fun x => (h x : ℂ))) (hs : HasCompactSupport (fun x => (h x : ℂ)))
      (D : ℝ),
    let J := Ioc (-(M : ℤ)) (M : ℤ)
    let K := ((min b.K b.g : ℕ) : ℝ)
    let E : ℝ → ℂ := fun x => h x
    let v (o : ChainOrders b) := score c ((chainOfOrders o).row 0)/P
    let F := curvatureAmbientFirst f hm
    let G := curvatureAmbientSecond f hm
    let A := curvatureAmbientAggregate hm
    (∀ i ∈ J, ∀ j ∈ J,
      |(𝔼 o : ChainOrders b, F o i*G o i j*h (score c (A o (i+j))/P))-
        (𝔼 o : ChainOrders b, F o i*G o (i-1) j*h (score c (A o (i+j-1))/P))| ≤ D/K) →
    |centralPairMean f (fun o u t =>
      ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o)*h (v o.1+v o.2))| ≤
      ((112*B+C*(∫ x, (1+x^2)*‖𝓕 E x‖)+4*D)*(M : ℝ)^2)/K := by
  obtain ⟨K₀,C,hC,H⟩ := curvature_actual_first_single_sum
  refine ⟨K₀,2*C,by positivity,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀' hSize hLo hHi m c hc P B hP hMP hB h h'
    hLip hTaylor hd hs D J K E v F G A hDouble
  let R (o : ChainOrders b × ChainOrders b) := (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0
  let p (i : ℤ) := 𝔼 o : ChainOrders b, F o i*h (score c (A o i)/P)
  let q (i : ℤ) := 𝔼 o : ChainOrders b, G o 0 i*h (score c (A o i)/P)
  let d (i j : ℤ) :=
    (𝔼 o : ChainOrders b, F o i*G o i j*h (score c (A o (i+j))/P))-
      (𝔼 o : ChainOrders b, F o i*G o (i-1) j*h (score c (A o (i+j-1))/P))
  let T := 𝔼 o ∈ centralDisjointOrders b, (∑ u, f.weight u*(f.cutoff o.1 u : ℝ))*h (v o.1+v o.2)
  let B₀ := 𝔼 o ∈ centralDisjointOrders b, h (score c (R o)/P)*centralAggregateMean f o
  let B₁ := ∑ z ∈ Ioc (-2*(M : ℤ)) (2*(M : ℤ)), 𝔼 X ∈ aggregateRank b z, aggregateTerm f z X*h (score c X/P)
  let W := ∫ x, (1+x^2)*‖𝓕 E x‖
  have hT := H f hf hm hKM hgM hKi hgi hK₀' m c hc P hP hMP h hd hs
  have hB₀ := curvature_actual_aggregate_budget f hf hm hKM hgM hKi hgi hSize hLo hHi m c hc
    P B hP hMP hB h h' hLip hTaylor
  have hSwap : (∑ j ∈ J,q j) = ∑ i ∈ J,p i :=
    sum_congr rfl fun j hj => curvature_ambient_single_swap f hm hKM hgM hKi hgi j
      (abs_le.mpr ⟨(mem_Ioc.mp hj).1.le,(mem_Ioc.mp hj).2⟩) c P h
  have hB₁ : B₁ = (∑ i ∈ J,p i)+(∑ j ∈ J,q j)+∑ i ∈ J, ∑ j ∈ J, d i j :=
    curvature_actual_trial_rank_sum f hf hm hKM hgM hKi hgi hSize hLo hHi (fun X => h (score c X/P))
  rw [hSwap] at hB₁
  have hD : |∑ i ∈ J, ∑ j ∈ J, d i j| ≤ 4*(M : ℝ)^2*(D/K) := by
    have hcard : J.card = 2*M := by dsimp only [J]; rw [Int.card_Ioc]; omega
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => ∑ _ ∈ J,D/K) fun i hi => ?_).trans_eq ?_)
    · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (hDouble i hi))
    · simp only [sum_const,hcard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring
  have hR :
      centralPairMean f (fun o u t =>
        ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o)*h (v o.1+v o.2)) = 2*T-B₀ := by
    have hLocal (o : ChainOrders b × ChainOrders b) (ho : o ∈ centralDisjointOrders b) :
        (∑ u, ∑ t, f.weight u*f.weight t*
          (((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o)*h (v o.1+v o.2))) =
          (∑ u, f.weight u*(f.cutoff o.1 u : ℝ))*h (v o.1+v o.2)+
          (∑ t, f.weight t*(f.cutoff o.2 t : ℝ))*h (v o.1+v o.2)-
          h (score c (R o)/P)*centralAggregateMean f o := by
      have hdis := (mem_filter.mp ho).2
      have hScore : score c (R o)/P = v o.1+v o.2 := by
        dsimp only [R,v,score]
        rw [sum_union hdis,add_div]
      rw [hScore]
      have hSum (x y : Fin f.count → ℝ) (a : ℝ) :
          (∑ u, ∑ t, f.weight u*f.weight t*(x u+y t-a)) =
            (∑ u, f.weight u*x u)+(∑ t, f.weight t*y t)-a := by
        simp only [mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
        have h₁ : (∑ u, ∑ t, f.weight u*f.weight t*x u) = ∑ u,f.weight u*x u := by
          simp only [mul_right_comm (f.weight _) (f.weight _) (x _),← mul_sum,hf.2.1,mul_one]
        have h₂ : (∑ u, ∑ t, f.weight u*f.weight t*y t) = ∑ t,f.weight t*y t := by
          simp only [mul_assoc,← mul_sum,← sum_mul,hf.2.1,one_mul]
        have h₃ : (∑ u, ∑ t, f.weight u*f.weight t*a) = a := by
          simp only [mul_assoc,← mul_sum,← sum_mul,hf.2.1,one_mul]
        rw [h₁,h₂,h₃]
      simp only [← mul_assoc,← sum_mul,hSum]
      ring
    unfold centralPairMean
    simp only [Last.Lev.realExpect]
    rw [expect_congr rfl hLocal,expect_sub_distrib,expect_add_distrib]
    have hSw := central_pair_swap_mean (b := b) (fun p q =>
      (∑ u, f.weight u*(f.cutoff p u : ℝ))*h (v p+v q))
    change T = (𝔼 o ∈ centralDisjointOrders b, (∑ u, f.weight u*(f.cutoff o.2 u : ℝ))*h (v o.2+v o.1)) at hSw
    have hT₂ : (𝔼 o ∈ centralDisjointOrders b, (∑ u, f.weight u*(f.cutoff o.2 u : ℝ))*h (v o.1+v o.2)) = T :=
      (expect_congr rfl (fun o _ => by rw [add_comm (v o.1)])).trans hSw.symm
    rw [hT₂]
    change T+T-B₀ = _
    ring
  rw [hR]
  have he : 2*T-B₀ = 2*(T-∑ i ∈ J,p i)+(B₁-B₀)-(∑ i ∈ J, ∑ j ∈ J,d i j) := by rw [hB₁]; ring
  rw [he]
  have hp : |T-∑ i ∈ J,p i| ≤ C*(M : ℝ)^2/K*W := by rw [abs_sub_comm]; exact hT
  have hb : |B₁-B₀| ≤ 112*B*(M : ℝ)^2/K := by rw [abs_sub_comm]; exact hB₀
  have hp' : |2*(T-∑ i ∈ J,p i)| ≤ 2*(C*(M : ℝ)^2/K*W) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  calc
    _ ≤ 2*(C*(M : ℝ)^2/K*W)+112*B*(M : ℝ)^2/K+4*(M : ℝ)^2*(D/K) :=
      (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hp' hb)) hD)
    _ = _ := by dsimp only [W]; ring

end WindowTree
