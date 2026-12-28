module

public import Joined.ChainInsertion
public import Joined.Tree.CurvatureActualFirstWeight
public import Joined.Tree.CurvatureActualPairProjection
public import Joined.Tree.CurvatureCutoffMass
public import Joined.Tree.CurvatureProjection

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

private theorem curvature_sum_weighted_cauchy {Ω : Type*}
    (S : Finset Ω) (w R H : Ω → ℝ) (VR VH : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hR : (∑ x ∈ S, w x*(R x)^2) ≤ VR)
    (hH : (∑ x ∈ S, w x*(H x)^2) ≤ VH) :
    |∑ x ∈ S, w x*R x*H x| ≤ Real.sqrt VR*Real.sqrt VH := by
  have h := curvature_projected_approximation S w R (fun _ => 0) H (fun _ => 0)
    (fun _ => 0) VR VH 0 0 hw hR
  simpa only [zero_sub,neg_sq,sub_zero,mul_zero,Finset.sum_const_zero,abs_zero,Real.sqrt_zero,add_zero,zero_add] using
    h (by simpa only [zero_sub,neg_sq] using hH) (by simp) (by simp)

set_option maxHeartbeats 450000 in
/-- Center the exact union bracket and disintegrate its two row
terms. Both weighted error estimates are invariant under the
common shift applied to the row test and its aggregate weight. -/
theorem curvature_actual_bracket {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (m d P : ℝ) (c : Fin b.m → ℝ) (e : Fin b.N → ℝ) (g h : ℝ → ℝ)
    (E₁ E₂ V₁ V₂ : ℝ) :
    let U (o : ChainOrders b) := orderedPrefix o.1 b.K
    let V (o : ChainOrders b) := orderedPrefix o.2 b.g
    let z (X : Row b.m) (Y : Row b.N) := score c X+score e Y
    let v (o : ChainOrders b) := z (U o) (V o)/P
    let R (o : ChainOrders b × ChainOrders b) (u t : Fin f.count) :=
      (f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-centralAggregateMean f o
    let J := curvatureActualHalfUnion (K := b.K) (g := b.g) (fun X Y => g (z X Y/P))
    let H (o : ChainOrders b × ChainOrders b) :=
      J (U o.1∪U o.2) (V o.1∪V o.2)
    let F (X : Row b.m) (Y : Row b.N) :=
      g (z X Y/P)+Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
        Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => g (z X' Y'/P)))
    let G (X : Row b.m) (Y : Row b.N) :=
      Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
        Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' => J (X∪X') (Y∪Y')))
    |centralPairMean f (fun o u t => R o u t*(g (v o.1)-d))| ≤ E₁ →
    |centralPairMean f (fun o u t => R o u t*(h (v o.1+v o.2)-2*d))| ≤ E₂ →
    pairAggregateError f ≤ V₁ →
    centralPairMean f (fun o _ _ => (h (v o.1+v o.2)-H o)^2) ≤ V₂ →
    |f.average (fun o u => ((f.cutoff o u : ℝ)-m-z (U o) (V o))*
      (F (U o) (V o)-G (U o) (V o)))| ≤
      (2*E₁+E₂+Real.sqrt V₁*Real.sqrt V₂)/2 := by
  intro U V z v R J H F G h₁ h₂ hV₁ hV₂
  let Pairs := (ChainOrders b × ChainOrders b) × Fin f.count × Fin f.count
  have hadd (A B : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) :
      centralPairMean f (fun o u t => A o u t+B o u t) = centralPairMean f A+centralPairMean f B := by
    unfold centralPairMean Last.Lev.realExpect
    simp only [mul_add,sum_add_distrib,expect_add_distrib]
  have hsub (A B : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) :
      centralPairMean f (fun o u t => A o u t-B o u t) = centralPairMean f A-centralPairMean f B := by
    unfold centralPairMean Last.Lev.realExpect
    simp only [mul_sub,sum_sub_distrib,expect_sub_distrib]
  have hq (p : Pairs) : 0 ≤ curvatureCutoffPairMass f p :=
    (curvature_cutoff_pair_mass_normalized f hf hm hI hO).1 p
  have hcs := curvature_sum_weighted_cauchy (univ : Finset Pairs) (curvatureCutoffPairMass f)
    (fun p => R p.1 p.2.1 p.2.2) (fun p => h (v p.1.1+v p.1.2)-H p.1) V₁ V₂
    (fun p _ => hq p) ((curvature_cutoff_pair_residual_energy f).trans hV₁)
    ((curvature_cutoff_pair_mass_law f (fun o _ _ => (h (v o.1+v o.2)-H o)^2)).trans_le hV₂)
  simp only [mul_assoc] at hcs
  rw [curvature_cutoff_pair_mass_law f (fun o u t => R o u t*(h (v o.1+v o.2)-H o))] at hcs
  have hSwap : centralPairMean f (fun o u t => R o u t*(g (v o.2)-d)) =
      centralPairMean f (fun o u t => R o u t*(g (v o.1)-d)) := by
    rw [central_pair_mean_swap f (fun o u t => R o u t*(g (v o.2)-d))]
    apply congrArg (centralPairMean f)
    funext o u t
    simp only [R,Prod.fst_swap,Prod.snd_swap,central_aggregate_mean_swap,add_comm (f.cutoff o.2 t : ℝ)]
  have hcomb (o : ChainOrders b × ChainOrders b) (u t : Fin f.count) :
      R o u t*(g (v o.1)+g (v o.2)-H o) =
        (R o u t*(g (v o.1)-d)+R o u t*(g (v o.2)-d))-
          R o u t*(h (v o.1+v o.2)-2*d) + R o u t*(h (v o.1+v o.2)-H o) := by ring
  have hsum : |centralPairMean f (fun o u t => R o u t*(g (v o.1)+g (v o.2)-H o))| ≤
      2*E₁+E₂+Real.sqrt V₁*Real.sqrt V₂ := by
    simp only [hcomb,hadd,hsub,hSwap]
    exact (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans
      ((add_le_add (abs_add_le ..) le_rfl).trans (by linarith only [h₁,h₂]))) hcs)
  let B (X : Row b.m) (Y : Row b.N) :=
    ∑ j ∈ Ioc (-((M+M : ℕ) : ℤ)) (max 0 (L+L)),
      Window.expectation (aggregateExtensions b (rankPairRow b hm (X,Y)) j) (aggregateTerm f j)
  have hB (o : ChainOrders b × ChainOrders b) :
      centralAggregateMean f o = B (U o.1∪U o.2) (V o.1∪V o.2) := by
    have hRow (p : ChainOrders b) : (chainOfOrders p).row 0 = rankPairRow b hm (U p,V p) := by
      rw [chain_row_as_rank_pair hm]
      simp [U,V]
    have hUnion :
        (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0 =
          rankPairRow b hm (U o.1∪U o.2,V o.1∪V o.2) := by
      rw [hRow o.1,hRow o.2]
      simp only [rankPairRow,Prod.fst,Prod.snd,map_union]
      ac_rfl
    simp only [centralAggregateMean,B,hUnion]
  have hp := curvature_actual_cutoff_projection f hf hm hI hO (fun X Y => g (z X Y/P)) c e m B
  dsimp only at hp
  change centralPairMean f (fun o u t =>
    ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 t : ℝ)-B (U o.1∪U o.2) (V o.1∪V o.2))*
      (g (v o.1)+g (v o.2)-H o)) = _ at hp
  simp only [← hB] at hp
  have hsplit (X : Row b.m) (Y : Row b.N) (hX : X.card = b.K) (hY : Y.card = b.g) :
      Last.Lev.realExpect (Xᶜ.powersetCard b.K) (fun X' =>
        Last.Lev.realExpect (Yᶜ.powersetCard b.g) (fun Y' =>
          g (z X Y/P)+g (z X' Y'/P)-J (X∪X') (Y∪Y'))) = F X Y-G X Y := by
    have hX' : (Xᶜ.powersetCard b.K).Nonempty := powersetCard_nonempty.mpr (by rw [card_compl,hX]; simp; omega)
    have hY' : (Yᶜ.powersetCard b.g).Nonempty := powersetCard_nonempty.mpr (by rw [card_compl,hY]; simp; omega)
    simp only [F,G,Last.Lev.realExpect,expect_add_distrib,expect_sub_distrib,expect_const hX',expect_const hY']
  have hh := (congrArg abs hp).symm.le.trans hsum
  rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hh
  refine (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr ?_
  have hCard {n k : ℕ} (hk : k ≤ n) (o : Equiv.Perm (Fin n)) :
      (orderedPrefix o k).card = k := by
    have hE : orderedPrefix o k = (initialSegment n k).map o.toEmbedding := by
      ext x
      simp [orderedPrefix,initialSegment,mem_map_equiv]
    rw [hE,card_map]
    exact Last.card_inside hk
  have hc₀ (o : ChainOrders b) : (U o).card = b.K := hCard (by omega) o.1
  have hc₁ (o : ChainOrders b) : (V o).card = b.g := hCard (by omega) o.2
  have he :
      f.average (fun o u => ((f.cutoff o u : ℝ)-m-z (U o) (V o))*(F (U o) (V o)-G (U o) (V o))) =
      f.average (fun o u => ((f.cutoff o u : ℝ)-m-z (U o) (V o))*
        Last.Lev.realExpect ((U o)ᶜ.powersetCard b.K) (fun X' =>
          Last.Lev.realExpect ((V o)ᶜ.powersetCard b.g) (fun Y' =>
            g (z (U o) (V o)/P)+g (z X' Y'/P)-J (U o∪X') (V o∪Y')))) := by
    exact congrArg f.average (by funext o u; rw [hsplit _ _ (hc₀ o) (hc₁ o)])
  rw [he,mul_comm]
  exact hh

end WindowTree
