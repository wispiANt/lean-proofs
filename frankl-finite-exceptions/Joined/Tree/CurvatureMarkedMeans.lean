module

public import Joined.Tree.CurvatureActualCellBudgets
public import Joined.Tree.CurvatureGapLaw
public import Joined.Tree.CurvatureGapScore
public import Joined.Tree.CurvatureRankFourier
public import Joined.Tree.CurvatureSharedPositionLaw

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- Counting mass of the two inside rows and their common label. -/
noncomputable def curvatureInsideMarkedMass {n : ℕ} (k l : ℕ) (p : Row n × Fin n × Row n) : ℝ :=
  finiteCountingMass (slice n k) p.1*finiteCountingMass p.1 p.2.1*
    finiteCountingMass (p.1ᶜ.powersetCard (l-1)) p.2.2

/-- Counting mass of the two outside rows and their unused label. -/
noncomputable def curvatureOutsideMarkedMass {n : ℕ} (k l : ℕ) (p : Row n × Row n × Fin n) : ℝ :=
  finiteCountingMass (slice n k) p.1*finiteCountingMass (p.1ᶜ.powersetCard l) p.2.1*
    finiteCountingMass (p.1∪p.2.1)ᶜ p.2.2

theorem curvature_inside_marked_mass_law {n : ℕ} (k l : ℕ) (G : Row n × Fin n × Row n → ℝ) :
    (∑ p, curvatureInsideMarkedMass k l p*G p) =
      𝔼 X ∈ slice n k, 𝔼 y ∈ X, 𝔼 T ∈ Xᶜ.powersetCard (l-1), G (X,y,T) := by
  simp only [curvatureInsideMarkedMass,Fintype.sum_prod_type]
  simp_rw [mul_assoc,← mul_sum,finite_counting_mass_sum]

theorem curvature_outside_marked_mass_law {n : ℕ} (k l : ℕ) (G : Row n × Row n × Fin n → ℝ) :
    (∑ p, curvatureOutsideMarkedMass k l p*G p) =
      𝔼 X ∈ slice n k, 𝔼 Y ∈ Xᶜ.powersetCard l, 𝔼 t ∈ (X∪Y)ᶜ, G (X,Y,t) := by
  simp only [curvatureOutsideMarkedMass,Fintype.sum_prod_type]
  simp_rw [mul_assoc,← mul_sum,finite_counting_mass_sum]

theorem curvature_inside_marked_mass_nonneg {n k l : ℕ} (p : Row n × Fin n × Row n) :
    0 ≤ curvatureInsideMarkedMass k l p := by
  unfold curvatureInsideMarkedMass finiteCountingMass
  split_ifs <;> positivity

theorem curvature_outside_marked_mass_nonneg {n k l : ℕ} (p : Row n × Row n × Fin n) :
    0 ≤ curvatureOutsideMarkedMass k l p := by
  unfold curvatureOutsideMarkedMass finiteCountingMass
  split_ifs <;> positivity

private theorem curvature_inside_marked_mass_label {n k l : ℕ} (hk : 0 < k) (h : k+l ≤ n)
    (c : Fin n → ℝ) (hc : ∑ x,c x = 0) :
    (∑ p : Row n × Fin n × Row n, curvatureInsideMarkedMass k l p*(c p.2.1)^2) =
      (∑ x,(c x)^2)/(n : ℝ) := by
  rw [curvature_inside_marked_mass_law k l (fun p => (c p.2.1)^2)]
  refine (expect_congr rfl fun X hX => ?_).trans (curvature_cell_mean_budget hk (by omega) c hc).1
  have hN : (Xᶜ.powersetCard (l-1)).Nonempty := by
    rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hX).2]
    omega
  refine expect_congr rfl fun y _ => ?_
  change (𝔼 _ ∈ Xᶜ.powersetCard (l-1), (c y)^2) = (c y)^2
  exact expect_const hN _

theorem curvature_inside_marked_mass_total {n k l : ℕ} (hk : 0 < k) (h : k+l ≤ n) :
    (∑ p : Row n × Fin n × Row n, curvatureInsideMarkedMass k l p) = 1 := by
  have hN : (slice n k).Nonempty := powersetCard_nonempty.mpr (by simpa using (show k ≤ n by omega))
  calc
    _ = 𝔼 X ∈ slice n k, 𝔼 y ∈ X, 𝔼 T ∈ Xᶜ.powersetCard (l-1), (1 : ℝ) := by
      simpa only [mul_one] using curvature_inside_marked_mass_law (n := n) k l (fun _ => 1)
    _ = 𝔼 X ∈ slice n k, (1 : ℝ) := by
      refine expect_congr rfl fun X hX => ?_
      have hT : (Xᶜ.powersetCard (l-1)).Nonempty := by
        rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hX).2]
        omega
      have hX' : X.Nonempty := card_pos.mp ((mem_powersetCard.mp hX).2.symm ▸ hk)
      rw [expect_congr rfl (fun _ _ => expect_const hT (1 : ℝ)),expect_const hX']
    _ = _ := expect_const hN _

theorem curvature_outside_marked_mass_total {n k l : ℕ} (h : k+l < n) :
    (∑ p : Row n × Row n × Fin n, curvatureOutsideMarkedMass k l p) = 1 := by
  have hN : (slice n k).Nonempty := powersetCard_nonempty.mpr (by simpa using (show k ≤ n by omega))
  calc
    _ = 𝔼 X ∈ slice n k, 𝔼 Y ∈ Xᶜ.powersetCard l, 𝔼 t ∈ (X∪Y)ᶜ, (1 : ℝ) := by
      simpa only [mul_one] using curvature_outside_marked_mass_law (n := n) k l (fun _ => 1)
    _ = 𝔼 X ∈ slice n k, (1 : ℝ) := by
      refine expect_congr rfl fun X hX => ?_
      have hT : (Xᶜ.powersetCard l).Nonempty := by
        rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hX).2]
        omega
      rw [expect_congr rfl (g := fun _ => (1 : ℝ)) (fun Y hY => ?_),expect_const hT]
      have hd : Disjoint X Y := by
        rw [disjoint_comm,← subset_compl_iff_disjoint_right]
        exact (mem_powersetCard.mp hY).1
      have hU : (X ∪ Y)ᶜ.Nonempty := by
        rw [← card_pos,card_compl,Fintype.card_fin,card_union_of_disjoint hd,
          (mem_powersetCard.mp hX).2,(mem_powersetCard.mp hY).2]
        omega
      exact expect_const hU _
    _ = _ := expect_const hN _

theorem curvature_marked_inside_label_square {n k l : ℕ} (hk : 0 < k) (h : k+l ≤ n)
    (c : Fin n → ℝ) (hc : ∑ x,c x = 0) :
    (∑ p : Row n × Fin n × Row n, curvatureInsideMarkedMass k l p*(c p.2.1)^2) =
      (∑ x,(c x)^2)/(n : ℝ) :=
  curvature_inside_marked_mass_label hk h c hc

theorem curvature_marked_outside_label_square {n k l : ℕ} (h : k+l < n)
    (c : Fin n → ℝ) (hc : ∑ x,c x = 0) :
    (∑ p : Row n × Row n × Fin n, curvatureOutsideMarkedMass k l p*(c p.2.2)^2) =
      (∑ x,(c x)^2)/(n : ℝ) := by
  rw [curvature_outside_marked_mass_law k l (fun p => (c p.2.2)^2)]
  exact (curvature_gapped_score_budget h c hc (fun _ _ => 0) 0 le_rfl (fun _ _ => by simp)).2

end WindowTree
