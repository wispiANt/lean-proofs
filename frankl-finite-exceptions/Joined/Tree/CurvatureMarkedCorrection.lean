module

public import Joined.Tree.CurvatureMarkedMeans
public import Joined.Tree.CurvatureOverlapCorrection
public import Joined.Tree.CurvatureSharedScoreFourier

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators Pointwise FourierTransform

namespace WindowTree

/-- Bound both signed first-order terms and the quadratic remainder
of the adjacent split on the actual marked product law. -/
theorem curvature_marked_score_correction {n N k l a b : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hI : k+l ≤ n) (hO : a+b < N)
    (hRoom : 2*l+(k-1) ≤ n) (hHalf : 2*(k-1) ≤ n)
    (c : Fin n → ℝ) (d : Fin N → ℝ) (hc : ∑ x,c x = 0) (hd : ∑ y,d y = 0)
    (F G X Y : Row n → Row N → ℝ)
    (hF : ∀ U V, |F U V| ≤ 1) (hG : ∀ U V, |G U V| ≤ 1)
    (h h' : ℝ → ℝ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hLip : ∀ x, |h' x| ≤ B)
    (hTaylor : ∀ x y, |h (x+y)-h x-h' x*y| ≤ C*y^2)
    (hDiff : ContDiff ℝ 2 (fun x => (h' x : ℂ)))
    (hSupport : HasCompactSupport (fun x => (h' x : ℂ))) :
    let Ω := Row n × Fin n × Row n
    let Ξ := Row N × Row N × Fin N
    let w (p : Ω × Ξ) := curvatureInsideMarkedMass k l p.1*curvatureOutsideMarkedMass a b p.2
    let T (p : Ω × Ξ) := F p.1.1 p.2.1*G (insert p.1.2.1 p.1.2.2) p.2.2.1
    let A (p : Ω × Ξ) := X p.1.1 p.2.1+Y (insert p.1.2.1 p.1.2.2) p.2.2.1
    let S := (∑ x,(c x)^2)/(n : ℝ)
    let V := (∑ y,(d y)^2)/(N : ℝ)
    let H : ℝ → ℂ := fun x => h' x
    |∑ p : Ω × Ξ, w p*T p*(h (A p+(d p.2.2.2-c p.1.2.1))-h (A p))| ≤
      B*Real.sqrt (V/(N-(a+b) : ℕ))+
        4*(4*Real.sqrt S/Real.sqrt l+Real.sqrt (S/k))*(∫ x, ‖𝓕 H x‖)+2*C*(V+S) := by
  intro Ω Ξ w T A S V H
  let u (p : Ω) := curvatureInsideMarkedMass k l p
  let v (p : Ξ) := curvatureOutsideMarkedMass a b p
  have hu (p : Ω) : 0 ≤ u p := curvature_inside_marked_mass_nonneg p
  have hv (p : Ξ) : 0 ≤ v p := curvature_outside_marked_mass_nonneg p
  have hU : ∑ p,u p = 1 := curvature_inside_marked_mass_total hk hI
  have hV : ∑ p,v p = 1 := curvature_outside_marked_mass_total hO
  have hBound (p : Ω × Ξ) : |T p| ≤ 1 := by
    dsimp only [T]
    rw [abs_mul]
    exact mul_le_one₀ (hF _ _) (abs_nonneg _) (hG _ _)
  have hGap : |∑ p : Ω × Ξ, w p*T p*(h' (A p)*d p.2.2.2)| ≤
      B*Real.sqrt (V/(N-(a+b) : ℕ)) := by
    let E := B*Real.sqrt (V/(N-(a+b) : ℕ))
    have hOuter (p : Ω) :
        |∑ q : Ξ, v q*(T (p,q)*(h' (A (p,q))*d q.2.2))| ≤ E := by
      let W (U V : Row N) :=
        F p.1 U*G (insert p.2.1 p.2.2) V*h' (X p.1 U+Y (insert p.2.1 p.2.2) V)
      have hW (U V : Row N) : |W U V| ≤ B := by
        dsimp only [W]
        rw [abs_mul,abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hF _ _) (abs_nonneg _) (hG _ _))
          |>.trans (hLip _)
      have he : (∑ q : Ξ, v q*(T (p,q)*(h' (A (p,q))*d q.2.2))) =
          ∑ q : Ξ, v q*(W q.1 q.2.1*d q.2.2) :=
        sum_congr rfl fun _ _ => by dsimp only [W,T,A]; ring
      rw [he,curvature_outside_marked_mass_law a b (fun q => W q.1 q.2.1*d q.2.2)]
      exact (curvature_gapped_score_budget hO d hd W B hB hW).1
    have he : (∑ p : Ω × Ξ, w p*T p*(h' (A p)*d p.2.2.2)) =
        ∑ p : Ω, u p*(∑ q : Ξ, v q*(T (p,q)*(h' (A (p,q))*d q.2.2))) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by dsimp only [w,u,v]; ring
    rw [he]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun p => u p*E) fun p _ => ?_).trans_eq ?_)
    · rw [abs_mul,abs_of_nonneg (hu p)]
      exact mul_le_mul_of_nonneg_left (hOuter p) (hu p)
    · rw [← sum_mul,hU,one_mul]
  have hShared : |∑ p : Ω × Ξ, w p*T p*(h' (A p)*c p.1.2.1)| ≤
      4*(4*Real.sqrt S/Real.sqrt l+Real.sqrt (S/k))*(∫ x, ‖𝓕 H x‖) := by
    let E := 4*(4*Real.sqrt S/Real.sqrt l+Real.sqrt (S/k))*(∫ x, ‖𝓕 H x‖)
    have hOuter (q : Ξ) :
        |∑ p : Ω, u p*(T (p,q)*(h' (A (p,q))*c p.2.1))| ≤ E := by
      have he : (∑ p : Ω, u p*(T (p,q)*(h' (A (p,q))*c p.2.1))) =
          ∑ p : Ω, u p*(c p.2.1*F p.1 q.1*G (insert p.2.1 p.2.2) q.2.1*
            h' (X p.1 q.1+Y (insert p.2.1 p.2.2) q.2.1)) :=
        sum_congr rfl fun _ _ => by dsimp only [T,A]; ring
      rw [he,curvature_inside_marked_mass_law k l (fun p => c p.2.1*F p.1 q.1*G (insert p.2.1 p.2.2) q.2.1*
        h' (X p.1 q.1+Y (insert p.2.1 p.2.2) q.2.1))]
      exact curvature_shared_score_fourier hk hl (by omega) hRoom hHalf c hc
        (fun P => F P q.1) (fun Q => G Q q.2.1) (fun P => X P q.1) (fun Q => Y Q q.2.1)
        (fun _ => hF _ _) (fun _ => hG _ _) h' hDiff hSupport
    have he : (∑ p : Ω × Ξ, w p*T p*(h' (A p)*c p.1.2.1)) =
        ∑ q : Ξ, v q*(∑ p : Ω, u p*(T (p,q)*(h' (A (p,q))*c p.2.1))) := by
      rw [Fintype.sum_prod_type,sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by dsimp only [w,u,v]; ring
    rw [he]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun q => v q*E) fun q _ => ?_).trans_eq ?_)
    · rw [abs_mul,abs_of_nonneg (hv q)]
      exact mul_le_mul_of_nonneg_left (hOuter q) (hv q)
    · rw [← sum_mul,hV,one_mul]
  have hGap₂ : (∑ p : Ω × Ξ,w p*(d p.2.2.2)^2) = V := by
    rw [Fintype.sum_prod_type]
    have he (p : Ω) : (∑ q : Ξ,w (p,q)*(d q.2.2)^2) = u p*(∑ q,v q*(d q.2.2)^2) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by dsimp only [w,u,v]; ring
    simp only [he]
    rw [curvature_marked_outside_label_square hO d hd,← sum_mul,hU,one_mul]
  have hShared₂ : (∑ p : Ω × Ξ,w p*(c p.1.2.1)^2) = S := by
    rw [Fintype.sum_prod_type,sum_comm]
    have he (q : Ξ) : (∑ p : Ω,w (p,q)*(c p.2.1)^2) = v q*(∑ p,u p*(c p.2.1)^2) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by dsimp only [w,u,v]; ring
    simp only [he]
    rw [curvature_marked_inside_label_square hk hI c hc,← sum_mul,hV,one_mul]
  exact curvature_overlap_score_correction univ w T A (fun p => d p.2.2.2) (fun p => c p.1.2.1)
    h h' C _ _ V S hC (fun p _ => mul_nonneg (hu p.1) (hv p.2)) (fun p _ => hBound p) hTaylor
    hGap hShared hGap₂.le hShared₂.le

end WindowTree
