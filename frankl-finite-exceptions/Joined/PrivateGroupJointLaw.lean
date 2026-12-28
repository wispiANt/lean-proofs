module

public import Joined.MergerOrderLaw
public import Joined.PairProjectionFields
public import Joined.PrivateGroupGreedyLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem ordered_segment_map_coordinates {n m : ℕ} (e : Fin n ↪ Fin m)
    (π : Equiv.Perm (Fin n)) (s k : ℕ) :
    orderedSegment e π s k = (orderedSegment (Function.Embedding.refl _) π s k).map e := by
  simp only [orderedSegment,map_map,Function.Embedding.trans_refl]

/-- On any rank in the private clip, one-group passing is exactly the
private test bit, including at the artificial bottom. -/
theorem private_group_pass_iff_test {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (u : Fin f.count) (i : ℤ)
    (hi : i ∈ Icc (-(M : ℤ)) (M : ℤ)) (X : Row a.n) :
    (privateGroupTests f).pass u i X ↔ f.test u i X = true := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  simp only [GroupRankTests.pass,GroupRankTests.low,GroupRankTests.high,Nat.one_mul,privateGroupTests,h₂,true_and]
  constructor
  · rintro (hb | hp)
    · have he : i = -(M : ℤ) := le_antisymm hb h₁
      rw [he]
      have H := (hf.2.2 u).2.2.2.2.2.2.2.2.2.1 X
      dsimp only at H
      by_contra hn
      rw [if_neg hn] at H
      norm_num at H
    · exact hp
  · exact Or.inr

/-- Both ranks of the disjoint greedy joint law are sampled from
uniform disjoint slices of the respective sizes in each part. -/
theorem private_group_joint_disjoint_rank_law {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (i j : ℤ)
    (hi : i ∈ Icc (-(M : ℤ)) (M : ℤ)) (hj : j ∈ Icc (-(M : ℤ)) (M : ℤ))
    (hI : ((b.K : ℤ)+i).toNat+((b.K : ℤ)+j).toNat ≤ b.m)
    (hO : ((b.g : ℤ)-i).toNat+((b.g : ℤ)-j).toNat ≤ b.N) :
    let D := privateGroupTests f
    let k (i : ℤ) := ((b.K : ℤ)+i).toNat
    let l (i : ℤ) := ((b.g : ℤ)-i).toNat
    groupJoint D D false i j =
      𝔼 P ∈ (slice b.m (k i) ×ˢ slice b.m (k j)).filter (fun P => (P.1 ∩ P.2).card = 0),
        𝔼 Q ∈ (slice b.N (l i) ×ˢ slice b.N (l j)).filter (fun Q => (Q.1 ∩ Q.2).card = 0),
          private_rank_mean f i (rankPairRow b hm (P.1,Q.1))*
          private_rank_mean f j (rankPairRow b hm (P.2,Q.2)) := by
  classical
  intro D k l
  let E := fullPartOrdersEquiv b hm
  let G (P : Row b.m × Row b.m) (Q : Row b.N × Row b.N) :=
    private_rank_mean f i (rankPairRow b hm (P.1,Q.1)) *
      private_rank_mean f j (rankPairRow b hm (P.2,Q.2))
  let W (π : ChainOrders b) :=
    G (orderedSegment (Function.Embedding.refl _) π.1 0 (k i),
        orderedSegment (Function.Embedding.refl _) π.1 (k i) (k j))
      (orderedSegment (Function.Embedding.refl _) π.2 0 (l i),
        orderedSegment (Function.Embedding.refl _) π.2 (l i) (l j))
  have hFactor (X Y : Row a.n) :
      (∑ u, ∑ v, f.weight u*f.weight v*
        (if D.pass u i X ∧ D.pass v j Y then (1 : ℝ) else 0)) =
      private_rank_mean f i X*private_rank_mean f j Y := by
    unfold private_rank_mean
    rw [sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    dsimp only [D]
    simp only [
      private_group_pass_iff_test f hf u i hi X,private_group_pass_iff_test f hf v j hj Y]
    by_cases hu : f.test u i X = true <;> by_cases hv : f.test v j Y = true <;>
      simp [hu,hv,mul_assoc,mul_left_comm]
  have hRow (o : FullPartOrders b) (s t : ℕ) (q : ℤ) :
      D.row o s t q = rankPairRow b hm
        (orderedSegment (Function.Embedding.refl _) (E o).1 s (k q),
          orderedSegment (Function.Embedding.refl _) (E o).2 t (l q)) := by
    change (privateGroupTests f).row o s t q = _
    rw [private_group_row_eq f hm,ordered_segment_map_coordinates (rankPairInside b hm),
      ordered_segment_map_coordinates (rankPairOutside b hm)]
    rfl
  have hJoint : groupJoint D D false i j = 𝔼 o : FullPartOrders b, W (E o) := by
    unfold groupJoint Window.expectation
    rw [← expect_eq_sum_div_card]
    apply expect_congr rfl
    intro o _
    simp only [Bool.false_and,ite_false,startInside,startOutside,Nat.one_mul]
    change (∑ u, ∑ v, f.weight u*f.weight v*
      (if D.pass u i (D.row o 0 0 i) ∧ D.pass v j (D.row o (k i) (l i) j) then 1 else 0)) = _
    rw [hFactor,hRow,hRow]
  rw [hJoint]
  exact (expect_equiv E (by simp) (fun _ _ => rfl)).trans
    (ordered_exact_start_product_law hI hO G)

end WindowRanks
