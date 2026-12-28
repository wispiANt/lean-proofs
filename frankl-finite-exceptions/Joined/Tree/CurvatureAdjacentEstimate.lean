module

public import Joined.Tree.CurvatureAmbientPairReads
public import Joined.Tree.CurvatureMarkedOverlapComparison

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators Pointwise FourierTransform

namespace WindowTree

set_option maxHeartbeats 900000 in
/-- The bound on a single pair of ranks compares the uncorrected
overlap law first, then accounts for the labels missing and shared
in the actual score of the adjacent aggregate. -/
theorem curvature_adjacent_marked_estimate {n N k l a b : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hI : k+l ≤ n) (hO : a+b < N)
    (hsize : (k : ℝ)+l ≤ (4/5 : ℝ)*n)
    (hcomp₁ : (k : ℝ) ≤ 6*l) (hcomp₂ : (l : ℝ) ≤ 6*k)
    (hRoom : 2*l+(k-1) ≤ n) (hHalf : 2*(k-1) ≤ n)
    (c : Fin n → ℝ) (d : Fin N → ℝ) (hc : ∑ x,c x = 0) (hd : ∑ y,d y = 0)
    (F G X Y : Row n → Row N → ℝ) (hF : ∀ U V, |F U V| ≤ 1) (hG : ∀ U V, |G U V| ≤ 1)
    (h h' : ℝ → ℝ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hLip : ∀ x, |h' x| ≤ B) (hTaylor : ∀ x y, |h (x+y)-h x-h' x*y| ≤ C*y^2)
    (hDiff : ContDiff ℝ 2 (fun x => (h x : ℂ))) (hSupport : HasCompactSupport (fun x => (h x : ℂ)))
    (hDiff' : ContDiff ℝ 2 (fun x => (h' x : ℂ))) (hSupport' : HasCompactSupport (fun x => (h' x : ℂ))) :
    let Ω := Row n × Fin n × Row n
    let Ξ := Row N × Row N × Fin N
    let w (p : Ω × Ξ) := curvatureInsideMarkedMass k l p.1*curvatureOutsideMarkedMass a b p.2
    let T (p : Ω × Ξ) := F p.1.1 p.2.1*G (insert p.1.2.1 p.1.2.2) p.2.2.1
    let A (p : Ω × Ξ) := X p.1.1 p.2.1+Y (insert p.1.2.1 p.1.2.2) p.2.2.1
    let S := (∑ x,(c x)^2)/(n : ℝ)
    let V := (∑ y,(d y)^2)/(N : ℝ)
    let H : ℝ → ℂ := fun x => h x
    let H' : ℝ → ℂ := fun x => h' x
    |(disjointRankMean k a l b (fun U V X' Y' => F U V*G X' Y'*h (X U V+Y X' Y')))-
      (∑ p : Ω × Ξ, w p*T p*h (A p+(d p.2.2.2-c p.1.2.1)))| ≤
      (800/((k : ℝ)+l))*(∫ t, ‖𝓕 H t‖)+
      (B*Real.sqrt (V/(N-(a+b) : ℕ))+
        4*(4*Real.sqrt S/Real.sqrt l+Real.sqrt (S/k))*(∫ x, ‖𝓕 H' x‖)+2*C*(V+S)) := by
  intro Ω Ξ w T A S V H H'
  let E := disjointRankMean k a l b (fun U V X' Y' => F U V*G X' Y'*h (X U V+Y X' Y'))
  let P := ∑ p : Ω × Ξ,w p*T p*h (A p)
  let Q := ∑ p : Ω × Ξ,w p*T p*h (A p+(d p.2.2.2-c p.1.2.1))
  change |E-Q| ≤ _
  refine (abs_sub_le E P Q).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    have hU := curvature_marked_uncorrected_overlap hk hl hO hsize hcomp₁ hcomp₂ F G X Y hF hG h hDiff hSupport
    have he : P = ∑ p : Ω × Ξ, w p*
        (F p.1.1 p.2.1*G (insert p.1.2.1 p.1.2.2) p.2.2.1*
          h (X p.1.1 p.2.1+Y (insert p.1.2.1 p.1.2.2) p.2.2.1)) :=
      sum_congr rfl fun _ _ => by dsimp only [T,A]; ring
    rw [he]
    exact hU
  · rw [abs_sub_comm]
    have hEq : Q-P = ∑ p : Ω × Ξ,w p*T p*(h (A p+(d p.2.2.2-c p.1.2.1))-h (A p)) := by
      simp only [Q,P,mul_sub,sum_sub_distrib]
    rw [hEq]
    exact curvature_marked_score_correction hk hl hI hO hRoom hHalf c d hc hd F G X Y hF hG
      h h' B C hB hC hLip hTaylor hDiff' hSupport'

end WindowTree
