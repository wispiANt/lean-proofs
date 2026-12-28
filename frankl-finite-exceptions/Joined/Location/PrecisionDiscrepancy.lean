module

public import Joined.Location.NaturalRankLaw
public import Joined.Location.PrecisionBernstein
public import Joined.Location.PrecisionRankSign
public import Joined.Location.RankDiscrepancySum
public import Joined.Location.RankScoreDecomposition

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The conditional discrepancy estimate in §20.1 at a rank separated
from the intercept. The part variance bound may include a positive
regularization, so a zero part variance causes no singularity. -/
theorem precision_conditional_discrepancy {m N k l : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hk : k ≤ m) (hl : l ≤ N)
    (v : Fin (m+N) → ℝ) (hv : ∑ x, v x = 0)
    (P D B V h₀ : ℝ) (hP : 0 < P) (hD : 0 < D) (hB : 0 < B) (hV : 0 < V)
    (K : ℕ)
    (hMean : ((k:ℝ)+l)/((m+N:ℕ):ℝ)*m = (K:ℝ)+h₀)
    (hc : D/P ≤ partMean (univ : Row N) (fun y => v (y.natAdd m))-
      partMean (univ : Row m) (fun x => v (x.castAdd N)))
    (hU : ∀ x : Fin m, |v (x.castAdd N)-partMean (univ : Row m) (fun y => v (y.castAdd N))| ≤ B/P)
    (hW : ∀ x : Fin N, |v (x.natAdd m)-partMean (univ : Row N) (fun y => v (y.natAdd m))| ≤ B/P)
    (hVarU : (k:ℝ)/m*(∑ x : Fin m, (v (x.castAdd N)-partMean (univ : Row m)
      (fun y => v (y.castAdd N)))^2) ≤ V)
    (hVarW : (l:ℝ)/N*(∑ x : Fin N, (v (x.natAdd m)-partMean (univ : Row N)
      (fun y => v (y.natAdd m)))^2) ≤ V)
    (hJ : 0 < |(k:ℝ)-K|) (hsep : 2*|h₀| ≤ |(k:ℝ)-K|) :
    let j : ℤ := (k:ℤ)-K
    let c := min (D^2/64) (D/(16*B))
    expectation (naturalRank (m+N) (k+l) m k)
      (fun X => |(if 0 ≤ score v X then (1:ℝ) else 0)-(if j ≤ 0 then 1 else 0)|) ≤
      4*Real.exp (-c*min ((|(j:ℝ)|)^2/(P^2*V)) |(j:ℝ)|) := by
  intro j c
  let U := (univ : Row m)
  let W := (univ : Row N)
  let a := partMean U (fun x => v (x.castAdd N))
  let b := partMean W (fun x => v (x.natAdd m))
  let u (x : Fin m) := v (x.castAdd N)-a
  let w (x : Fin N) := v (x.natAdd m)-b
  let μ := (b-a)*(h₀-(j:ℝ))
  let t := D*|(j:ℝ)|/(2*P)
  have hj : (j:ℝ) = (k:ℝ)-K := by unfold j; push_cast; rfl
  have hJ' : 0 < |(j:ℝ)| := by rwa [hj]
  have hSep : 2*|h₀| ≤ |(j:ℝ)| := by rwa [hj]
  have hb : 0 < b-a := (div_pos hD hP).trans_le hc
  have ht : 0 < t := by unfold t; positivity
  have hMeanNeg : j ≤ 0 → 0 ≤ μ := by
    intro h
    have hh : (j:ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos hh] at hSep
    exact mul_nonneg hb.le (by linarith only [(abs_le.mp (le_refl |h₀|)).1,hSep,hh,abs_nonneg h₀])
  have hMeanPos : 0 < j → μ ≤ 0 := by
    intro h
    have hh : 0 < (j:ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg hh.le] at hSep
    exact mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith only [le_abs_self h₀,hSep,hh,abs_nonneg h₀])
  have hAbs : t ≤ |μ| := by
    have hGap : |(j:ℝ)|/2 ≤ |h₀-(j:ℝ)| := by
      have h := abs_sub_le (j:ℝ) h₀ 0
      rw [sub_zero,sub_zero,abs_sub_comm (j:ℝ) h₀,add_comm] at h
      linarith only [h,hSep]
    unfold t μ
    rw [abs_mul,abs_of_pos hb,show D*|(j:ℝ)|/(2*P) = D/P*(|(j:ℝ)|/2) by ring]
    exact mul_le_mul hc hGap (by positivity) hb.le
  have hUk : k ≤ U.card := by simpa [U] using hk
  have hWl : l ≤ W.card := by simpa [W] using hl
  have hu : ∑ x ∈ U,u x = 0 := by unfold u a; rw [sum_sub_distrib,sum_partMean,sub_self]
  have hw : ∑ x ∈ W,w x = 0 := by unfold w b; rw [sum_sub_distrib,sum_partMean,sub_self]
  have hSub (X : Row m) (Y : Row N) (hX : X.card = k) (hY : Y.card = l) :
      score v (joinParts X Y) = μ+((∑ x ∈ X,u x)+(∑ y ∈ Y,w y)) := by
    have h := centered_rank_score_decomposition hm hN v hv X Y
    dsimp only at h
    rw [hX,hY,Nat.cast_add,hMean] at h
    rw [h]
    unfold μ u w a b U W
    rw [hj]
    ring
  let E := 2*Real.exp (-(1/4:ℝ)*min ((t/2)^2/V) ((t/2)/(B/P)))
  let P₁ (X : Row m) : ℝ := if t/2 ≤ |∑ x ∈ X,u x| then 1 else 0
  let P₂ (Y : Row N) : ℝ := if t/2 ≤ |∑ y ∈ Y,w y| then 1 else 0
  have hB₁ : smean U k P₁ ≤ E :=
    score_bernstein_upper_scales U k hUk u hu (B/P) V (t/2) (by positivity) hV (by positivity)
      (fun x _ => hU x) (by simpa only [U,card_univ,Fintype.card_fin] using hVarU)
  have hB₂ : smean W l P₂ ≤ E :=
    score_bernstein_upper_scales W l hWl w hw (B/P) V (t/2) (by positivity) hV (by positivity)
      (fun x _ => hW x) (by simpa only [W,card_univ,Fintype.card_fin] using hVarW)
  unfold naturalRank
  rw [local_rank_mean]
  have hUnion : smean U k (fun X => smean W l (fun Y =>
      |(if 0 ≤ score v (joinParts X Y) then (1:ℝ) else 0)-(if j ≤ 0 then 1 else 0)|)) ≤
      smean U k P₁+smean W l P₂ := by
    have h₁ : smean U k (fun X => smean W l (fun Y => P₁ X+P₂ Y)) =
        smean U k P₁+smean W l P₂ := by simp only [smean_add,smean_const hWl,smean_const hUk]
    rw [← h₁]
    apply smean_mono
    intro X _ hX
    apply smean_mono
    intro Y _ hY
    rw [hSub X Y hX hY]
    refine (_root_.Location.rank_sign_requires_deviation j μ _ t ht.le hAbs hMeanNeg hMeanPos).trans ?_
    unfold P₁ P₂
    by_cases hu' : t/2 ≤ |∑ x ∈ X,u x| <;> by_cases hw' : t/2 ≤ |∑ y ∈ Y,w y|
    · simp only [hu',hw',ite_true]; split <;> norm_num
    · simp only [hu',hw',ite_true,ite_false]; split <;> norm_num
    · simp only [hu',hw',ite_true,ite_false]; split <;> norm_num
    · have he := abs_add_le (∑ x ∈ X,u x) (∑ y ∈ Y,w y)
      have hlt : ¬ t ≤ |(∑ x ∈ X,u x)+(∑ y ∈ Y,w y)| := by
        linarith only [lt_of_not_ge hu',lt_of_not_ge hw',he]
      simp [hu',hw',hlt]
  refine hUnion.trans ((add_le_add hB₁ hB₂).trans ?_)
  have hQ : (t/2)^2/V/4 = (D^2/64)*((|(j:ℝ)|)^2/(P^2*V)) := by unfold t; field_simp; ring
  have hR : (t/2)/(B/P)/4 = (D/(16*B))*|(j:ℝ)| := by unfold t; field_simp; norm_num
  have hC₀ : 0 ≤ c := le_min (by positivity) (by positivity)
  have hFactor : c*min ((|(j:ℝ)|)^2/(P^2*V)) |(j:ℝ)| ≤
      min ((t/2)^2/V) ((t/2)/(B/P))/4 := by
    rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 4),hQ,hR]
    apply le_min
    · exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
        (le_min (by positivity) (abs_nonneg _)) (by positivity)
    · exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (le_min (by positivity) (abs_nonneg _)) (by positivity)
  have hExp := Real.exp_le_exp.mpr (show -(1/4:ℝ)*min ((t/2)^2/V) ((t/2)/(B/P)) ≤
    -c*min ((|(j:ℝ)|)^2/(P^2*V)) |(j:ℝ)| by linarith only [hFactor])
  unfold E
  linarith only [hExp]

end Window.Location
