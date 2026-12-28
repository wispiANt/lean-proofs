module

public import Joined.CentralPairMoments
public import Joined.Tree.CurvatureActualFieldBoundary
public import Joined.Tree.CurvaturePrivateStopped

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

private theorem private_average_abs_le {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (F : ChainOrders b → Fin f.count → ℝ) :
    |f.average F| ≤ f.average (fun o u => |F o u|) := by
  unfold PrivateRankTests.average Window.expectation
  rw [abs_div]
  have hd : |((univ : Finset (ChainOrders b)).card : ℝ)| = ((univ : Finset (ChainOrders b)).card : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [hd]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun o _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [abs_mul,abs_of_nonneg (hf.1 u)]

private theorem private_average_domination {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (F G : ChainOrders b → Fin f.count → ℝ)
    (h : ∀ o u, F o u ≤ G o u) :
    f.average F ≤ f.average G := by
  unfold PrivateRankTests.average Window.expectation
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun o _ => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h o u) (hf.1 u)) (by positivity)

private theorem private_average_scale {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (s : ℝ) (G : ChainOrders b → Fin f.count → ℝ) :
    f.average (fun o u => s*G o u) = s*f.average G := by
  unfold PrivateRankTests.average Window.expectation
  simp only [mul_left_comm (f.weight _) s,← mul_sum,mul_div_assoc]

private theorem central_pair_add {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (F G : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) :
    centralPairMean f (fun o u v => F o u v+G o u v) = centralPairMean f F+centralPairMean f G := by
  unfold centralPairMean
  simp only [mul_add,sum_add_distrib,Last.Lev.realExpect,expect_add_distrib]

private theorem aggregate_mean_in_coordinates {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n) (o : ChainOrders b × ChainOrders b) :
    centralAggregateMean f o = centralAggregateCoordinates f hm
      (orderedPrefix o.1.1 b.K) (orderedPrefix o.1.2 b.g) (orderedPrefix o.2.1 b.K) (orderedPrefix o.2.2 b.g) := by
  have hRow (p : ChainOrders b) : (chainOfOrders p).row 0 =
      rankPairRow b hm (orderedPrefix p.1 b.K,orderedPrefix p.2 b.g) := by
    rw [chain_row_as_rank_pair hm]
    simp
  have hUnion (U X : Row b.m) (V Y : Row b.N) :
      rankPairRow b hm (U,V) ∪ rankPairRow b hm (X,Y) = rankPairRow b hm (U∪X,V∪Y) := by
    simp only [rankPairRow,Prod.fst,Prod.snd,map_union]
    ac_rfl
  unfold centralAggregateMean centralAggregateCoordinates
  rw [hRow,hRow,hUnion]
  simp only [Window.expectation,Last.Lev.realExpect,expect_eq_sum_div_card]

private theorem first_weight_term_accounting (X Y B w₀ w₁ F₀ F₁ : ℝ) :
    w₀*(X+Y-B) = X*(w₀-w₁)+(w₁*F₁-w₀*F₀)+w₁*(X-F₁)+w₀*(F₀+Y-B) := by
  ring

set_option maxHeartbeats 850000 in
set_option linter.unusedVariables false in
/-- The first weighted residual under the actual disjoint central
law. The score and product drift costs are separate from the
conditional resize comparison and the stopped-field approximation. -/
theorem curvature_actual_first_weight :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
      (hK₀ : K₀ ≤ min b.K b.g) (hSize : b.K+b.g = a.d)
      (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
      (w : Row a.n → ℝ) (W D E : ℝ) (hW : 0 ≤ W) (hD : 0 ≤ D) (hE : 0 ≤ E)
      (hw : ∀ X, |w X| ≤ W)
      (hB : ∀ i ∈ Ioc (-(M : ℤ)) (M : ℤ),
        (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
          (fun p : ChainOrders b => w ((chainOfOrders p).row (i-1))-w ((chainOfOrders p).row i))
          (backwardChainHistory i) o|) ≤ D)
      (hF : ∀ i ∈ Ico (-(M : ℤ)) (M : ℤ),
        (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
          (fun p : ChainOrders b => w ((chainOfOrders p).row (i+1))-w ((chainOfOrders p).row i))
          (forwardChainHistory i) o|) ≤ D)
      (hP : ∀ i ∈ Ioc (-(M : ℤ)) (M : ℤ),
        let P (X : Row a.n) := w X*pairProjectionFieldValue f X
        (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
          (fun p : ChainOrders b => P ((chainOfOrders p).row (i-1))-P ((chainOfOrders p).row i))
          (backwardChainHistory i) o|) ≤ E),
    |centralPairMean f (fun o u v => w ((chainOfOrders o.1).row 0)*
      ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)-centralAggregateMean f o))| ≤
      4*(M : ℝ)^2*D + 2*(M : ℝ)*E + W*(4*mergerGain f+32*(M : ℝ)^2/b.K) +
        W*C*(M : ℝ)^2/min b.K b.g := by
  obtain ⟨K₀,C,hC,h⟩ := curvature_actual_central_pair_boundary
  refine ⟨K₀,C,hC,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀' hSize hLo hHi w W D E hW hD hE hw hB hF hP
  let X (o : ChainOrders b) (u : Fin f.count) := (f.cutoff o u : ℝ)
  let R (o : ChainOrders b) (i : ℤ) := (chainOfOrders o).row i
  let F (Y : Row a.n) := pairProjectionFieldValue f Y
  let A (o : ChainOrders b) (u : Fin f.count) := X o u*(w (R o 0)-w (R o (f.cutoff o u)))
  let B (o : ChainOrders b) (u : Fin f.count) :=
    (w (R o (f.cutoff o u))*F (R o (f.cutoff o u)) - w (R o 0)*F (R o 0))
  let G (o : ChainOrders b) (u : Fin f.count) :=
    w (R o (f.cutoff o u))*(X o u-F (R o (f.cutoff o u)))
  let H (o : ChainOrders b × ChainOrders b) (v : Fin f.count) :=
    w (R o.1 0)*(F (R o.1 0)+X o.2 v-centralAggregateMean f o)
  have hA₀ := private_cutoff_stopped_field_drift f hf hm ⟨by omega,by omega⟩ w D hD hB hF
  have hA : |f.average A| ≤ 4*(M : ℝ)^2*D := by
    let J (o : ChainOrders b) (u : Fin f.count) := X o u*(w (R o (f.cutoff o u))-w (R o 0))
    have he : A = fun o u => (-1 : ℝ)*J o u := by
      funext o u
      dsimp only [A,J]
      rw [neg_one_mul,← mul_neg,neg_sub]
    rw [he,private_average_scale,neg_one_mul,abs_neg]
    exact hA₀
  have hB' : |f.average B| ≤ 2*(M : ℝ)*E :=
    curvature_private_stopped_potential f hf hm ⟨by omega,by omega⟩
      (fun Y => w Y*pairProjectionFieldValue f Y) E hE hP
  have hG : |f.average G| ≤ W*(4*mergerGain f+32*(M : ℝ)^2/b.K) := by
    let Gap (o : ChainOrders b) (u : Fin f.count) := |X o u-F (R o (f.cutoff o u))|
    calc
      _ ≤ f.average (fun o u => |G o u|) := private_average_abs_le f hf G
      _ ≤ f.average (fun o u => W*Gap o u) := private_average_domination f hf _ _ (fun o u => by
        dsimp only [G,Gap]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _))
      _ = W*f.average Gap := private_average_scale f W Gap
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pair_first_stop_approximation f hf hm hLo hHi hKM hgM hKi hgi hSize) hW
  have hH : |centralPairMean f (fun o _ v => H o v)| ≤ W*C*(M : ℝ)^2/min b.K b.g := by
    have he : (fun (o : ChainOrders b × ChainOrders b) (_ v : Fin f.count) => H o v) =
        fun o _ v => w (R o.1 0)*(F (R o.1 0)+X o.2 v-
          centralAggregateCoordinates f hm (orderedPrefix o.1.1 b.K) (orderedPrefix o.1.2 b.g)
            (orderedPrefix o.2.1 b.K) (orderedPrefix o.2.2 b.g)) := by
      funext o u v
      exact congrArg (fun t => w (R o.1 0)*(F (R o.1 0)+X o.2 v-t)) (aggregate_mean_in_coordinates f hm o)
    rw [he]
    exact h f hf hm hKM hgM hKi hgi hK₀' hSize hHi w W hW (fun U _ V _ => hw _)
  have hsplit : (centralPairMean f (fun o u v => w (R o.1 0)*
      (X o.1 u+X o.2 v-centralAggregateMean f o))) =
        f.average A+f.average B+f.average G+centralPairMean f (fun o _ v => H o v) := by
    let C (D : ChainOrders b → Fin f.count → ℝ) := centralPairMean f (fun o u _ => D o.1 u)
    have hleft (D : ChainOrders b → Fin f.count → ℝ) : C D = f.average D :=
      central_pair_mean_first f hf hm (by omega) (by omega) D
    have he (o : ChainOrders b × ChainOrders b) (u v : Fin f.count) :
        w (R o.1 0)*(X o.1 u+X o.2 v-centralAggregateMean f o) =
          A o.1 u+B o.1 u+G o.1 u+H o v := by
      exact first_weight_term_accounting (X o.1 u) (X o.2 v) (centralAggregateMean f o)
        (w (R o.1 0)) (w (R o.1 (f.cutoff o.1 u))) (F (R o.1 0)) (F (R o.1 (f.cutoff o.1 u)))
    rw [show (fun (o : ChainOrders b × ChainOrders b) (u v : Fin f.count) =>
        w (R o.1 0)*(X o.1 u+X o.2 v-centralAggregateMean f o)) =
        (fun o u v => A o.1 u+B o.1 u+G o.1 u+H o v) from
      funext fun o => funext fun u => funext fun v => he o u v]
    simp only [central_pair_add]
    change C A+C B+C G+centralPairMean f (fun o _ v => H o v) = _
    rw [hleft A,hleft B,hleft G]
  rw [hsplit]
  have hAB := (abs_add_le (f.average A) (f.average B)).trans (add_le_add hA hB')
  have hABG := (abs_add_le (f.average A+f.average B) (f.average G)).trans (add_le_add hAB hG)
  exact (abs_add_le (f.average A+f.average B+f.average G)
    (centralPairMean f (fun o _ v => H o v))).trans (add_le_add hABG hH)

end WindowTree
