module

public import Joined.CentralPairCorrelationFactor
public import Joined.CentralPairMoments
public import Joined.ChainFirstStopTransition
public import Joined.Tree.CurvatureUnionProjectionActual

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Pair a first-row functional with a test of the two central
rows, on their exact disjoint and privately completed law. -/
theorem curvature_pair_left_condition {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (F : ChainOrders b → Fin f.count → ℝ)
    (H : Row b.m → Row b.N → Row b.m → Row b.N → ℝ) :
    let R (o : ChainOrders b) := (orderedPrefix o.1 b.K, orderedPrefix o.2 b.g)
    let J (U : Row b.m) (V : Row b.N) :=
      Last.Lev.realExpect (Uᶜ.powersetCard b.K) (fun X =>
        Last.Lev.realExpect (Vᶜ.powersetCard b.g) (fun Y => H U V X Y))
    centralPairMean f (fun o u _ => F o.1 u*H (R o.1).1 (R o.1).2 (R o.2).1 (R o.2).2) =
      f.average (fun o u => F o u*J (R o).1 (R o).2) := by
  intro R J
  have hFactor := central_pair_first_correlation_factor f hf hm hI hO F (fun _ _ => 0) H
  simp [mul_zero,sum_const_zero] at hFactor
  rw [hFactor]
  unfold PrivateRankTests.average Window.expectation
  rw [← expect_eq_sum_div_card,central_row_conditioned_mean (by omega) (by omega)]
  refine expect_congr rfl fun U _ => expect_congr rfl fun V _ => ?_
  have he (p : ChainOrders b) (hp : p ∈ centralOrderFiber b U V) :
      (∑ u, f.weight u*(F p u*J (R p).1 (R p).2)) = (∑ u, f.weight u*F p u)*J U V := by
    obtain ⟨hU,hV⟩ := (mem_filter.mp hp).2
    simp only [R,hU,hV]
    rw [sum_mul]
    exact sum_congr rfl fun u _ => by ring
  change _ = 𝔼 p ∈ centralOrderFiber b U V, ∑ u, f.weight u*(F p u*J (R p).1 (R p).2)
  rw [expect_congr rfl he,← expect_mul]

private theorem curvature_central_pair_linear_add {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L)
    (F G : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) :
    centralPairMean f (fun o u v => F o u v+G o u v) =
      centralPairMean f F+centralPairMean f G := by
  unfold centralPairMean
  simp only [mul_add,sum_add_distrib,Last.Lev.realExpect,expect_add_distrib]

/-- With a centered union bracket, the aggregate contribution
and the union score vanish. The two remaining cutoff terms
are equal and can be disintegrated at the first central row. -/
theorem curvature_actual_cutoff_projection {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (w : Row b.m → Row b.N → ℝ) (c : Fin b.m → ℝ) (d : Fin b.N → ℝ) (m : ℝ)
    (B : Row b.m → Row b.N → ℝ) :
    let R (o : ChainOrders b) := (orderedPrefix o.1 b.K, orderedPrefix o.2 b.g)
    let Z (U : Row b.m) (V : Row b.N) := (∑ x ∈ U,c x)+(∑ y ∈ V,d y)
    let H (U : Row b.m) (V : Row b.N) (X : Row b.m) (Y : Row b.N) :=
      w U V+w X Y-curvatureActualHalfUnion (K := b.K) (g := b.g) w (U∪X) (V∪Y)
    let J (U : Row b.m) (V : Row b.N) :=
      Last.Lev.realExpect (Uᶜ.powersetCard b.K) (fun X =>
        Last.Lev.realExpect (Vᶜ.powersetCard b.g) (fun Y => H U V X Y))
    centralPairMean f (fun o u v =>
      ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)-B ((R o.1).1∪(R o.2).1) ((R o.1).2∪(R o.2).2))*
        H (R o.1).1 (R o.1).2 (R o.2).1 (R o.2).2) =
      2*f.average (fun o u => ((f.cutoff o u : ℝ)-m-Z (R o).1 (R o).2)*J (R o).1 (R o).2) := by
  intro R Z H J
  let D (o : ChainOrders b) (u : Fin f.count) := (f.cutoff o u : ℝ)-m-Z (R o).1 (R o).2
  let H' (o : ChainOrders b × ChainOrders b) := H (R o.1).1 (R o.1).2 (R o.2).1 (R o.2).2
  let G (U : Row b.m) (V : Row b.N) := 2*m+Z U V-B U V
  have hZero := curvature_actual_union_zero f hf hm hI hO w G
  change (centralPairMean f (fun o _ _ => G ((R o.1).1∪(R o.2).1) ((R o.1).2∪(R o.2).2)*H' o)) = 0 at hZero
  let S := centralDisjointOrders b
  have hdis (o : ChainOrders b × ChainOrders b) (ho : o ∈ S) :
      Disjoint (R o.1).1 (R o.2).1 ∧ Disjoint (R o.1).2 (R o.2).2 := by
    have hRow (p : ChainOrders b) : (chainOfOrders p).row 0 = rankPairRow b hm (R p) := by
      rw [chain_row_as_rank_pair hm]
      simp [R]
    have hh := (mem_filter.mp ho).2
    rw [hRow,hRow,rankPairRow_disjoint_iff b hm] at hh
    exact hh
  have hSum (o : ChainOrders b × ChainOrders b) (ho : o ∈ S) (u v : Fin f.count) :
      ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)-B ((R o.1).1∪(R o.2).1) ((R o.1).2∪(R o.2).2))*H' o =
        (D o.1 u*H' o+D o.2 v*H' o)+G ((R o.1).1∪(R o.2).1) ((R o.1).2∪(R o.2).2)*H' o := by
    obtain ⟨hi,ho'⟩ := hdis o ho
    dsimp only [D,G,Z]
    rw [sum_union hi,sum_union ho']
    ring
  have hSwap : centralPairMean f (fun o _ v => D o.2 v*H' o) =
      centralPairMean f (fun o u _ => D o.1 u*H' o) := by
    rw [central_pair_mean_swap f (fun o _ v => D o.2 v*H' o)]
    exact congrArg (centralPairMean f) (by
      funext o u v
      simp only [H',H,Prod.fst_swap,Prod.snd_swap,union_comm (R o.2).1,union_comm (R o.2).2,
        add_comm (w (R o.2).1 (R o.2).2)])
  have hStep :
      (centralPairMean f (fun o u v =>
        ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)-B ((R o.1).1∪(R o.2).1) ((R o.1).2∪(R o.2).2))*H' o)) =
      centralPairMean f (fun o u v => (D o.1 u*H' o+D o.2 v*H' o)+
        G ((R o.1).1∪(R o.2).1) ((R o.1).2∪(R o.2).2)*H' o) := by
    unfold centralPairMean
    exact expect_congr rfl fun o ho => sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
      congrArg (fun x : ℝ => f.weight u*f.weight v*x) (hSum o ho u v)
  change _ = 2*f.average (fun o u => D o u*J (R o).1 (R o).2)
  rw [hStep,curvature_central_pair_linear_add,curvature_central_pair_linear_add,hZero,hSwap,add_zero]
  rw [show (centralPairMean f (fun o u _ => D o.1 u*H' o)) =
    f.average (fun o u => D o u*J (R o).1 (R o).2) from curvature_pair_left_condition f hf hm hI hO D H]
  ring

end WindowTree
