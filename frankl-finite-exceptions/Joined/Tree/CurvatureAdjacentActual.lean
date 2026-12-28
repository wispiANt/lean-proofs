module

public import Joined.Tree.CurvatureActualScoreBudget
public import Joined.Tree.CurvatureAdjacentEstimate

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators FourierTransform Pointwise

namespace WindowTree

private theorem curvature_marked_product_mass {n N k l a b : ℕ}
    (J : (Row n × Fin n × Row n) → (Row N × Row N × Fin N) → ℝ) :
    (∑ p : (Row n × Fin n × Row n) × (Row N × Row N × Fin N),
      curvatureInsideMarkedMass k l p.1*curvatureOutsideMarkedMass a b p.2*J p.1 p.2) =
      𝔼 A ∈ slice n k, 𝔼 s ∈ A, 𝔼 C ∈ Aᶜ.powersetCard (l-1),
        𝔼 B ∈ slice N a, 𝔼 D ∈ Bᶜ.powersetCard b, 𝔼 t ∈ (B∪D)ᶜ, J (A,s,C) (B,D,t) := by
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,← mul_sum]
  simp_rw [curvature_outside_marked_mass_law a b]
  exact curvature_inside_marked_mass_law k l _

set_option maxHeartbeats 900000 in
/-- Evaluate the two actual summed-score terms at their ordinary
and adjacent split laws, with the signed label correction. -/
theorem curvature_actual_adjacent_evaluation {p : Parameters} {b : Split p} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ p.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
    (i j : ℤ) (hi : |i| ≤ (M : ℤ)) (hj : |j| ≤ (M : ℤ)) (c : Fin p.n → ℝ) (h : ℝ → ℝ) :
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.K : ℤ)+j).toNat
    let a := ((b.g : ℤ)-i).toNat
    let b' := ((b.g : ℤ)-j).toNat
    let V (U : Row b.m) (W : Row b.N) := score c (rankPairRow b hm (U,W))
    let F (U : Row b.m) (W : Row b.N) := curvatureTrialMeanProfile f i (rankPairRow b hm (U,W))
    let G (U : Row b.m) (W : Row b.N) := curvatureTrialMeanProfile f j (rankPairRow b hm (U,W))
    let Ω := Row b.m × Fin b.m × Row b.m
    let Ξ := Row b.N × Row b.N × Fin b.N
    let w (u : Ω × Ξ) := curvatureInsideMarkedMass k l u.1*curvatureOutsideMarkedMass a b' u.2
    let cI (x : Fin b.m) := c (rankPairInside b hm x)
    let cO (x : Fin b.N) := c (rankPairOutside b hm x)
    (𝔼 o : ChainOrders b, curvatureAmbientFirst f hm o i*curvatureAmbientSecond f hm o i j*
      h (score c (curvatureAmbientAggregate hm o (i+j)))) =
        disjointRankMean k a l b' (fun U W X Y => F U W*G X Y*h (V U W+V X Y)) ∧
    (𝔼 o : ChainOrders b, curvatureAmbientFirst f hm o i*curvatureAmbientSecond f hm o (i-1) j*
      h (score c (curvatureAmbientAggregate hm o (i+j-1)))) =
      ∑ u : Ω × Ξ, w u*(F u.1.1 u.2.1*G (insert u.1.2.1 u.1.2.2) u.2.2.1)*
        h (V u.1.1 u.2.1+V (insert u.1.2.1 u.1.2.2) u.2.2.1+(cO u.2.2.2-cI u.1.2.1)) := by
  intro k l a b' V F G Ω Ξ w cI cO
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  have hki : 0 < (b.K : ℤ)+i := by omega
  have hkj : 0 < (b.K : ℤ)+j := by omega
  have hai : 0 ≤ (b.g : ℤ)-i := by omega
  have haj : 0 ≤ (b.g : ℤ)-j := by omega
  have hk : 0 < k := by dsimp only [k]; omega
  have hl : 0 < l := by dsimp only [l]; omega
  have hiI : k+l ≤ b.m := by dsimp only [k,l]; omega
  have hiO : a+b' < b.N := by dsimp only [a,b']; omega
  have hiI' : k-1+l ≤ b.m := by omega
  have hiO' : a+1+b' ≤ b.N := by omega
  let J (U W : Row p.n) := curvatureTrialMeanProfile f i U*curvatureTrialMeanProfile f j W*
    h (score c U+score c W)
  let J' (U W : Row p.n) (s t : Fin p.n) :=
    curvatureTrialMeanProfile f i U*curvatureTrialMeanProfile f j W*
      h (score c U+score c W+(c t-c s))
  constructor
  · have h := curvature_actual_disjoint_split_law hm hiI hiO.le J
    refine (expect_congr rfl fun o _ => ?_).trans h
    have he := curvature_ordinary_aggregate_read hm o i j hki.le hkj.le hai haj (by omega) (by omega) c
    simp only [he,J,curvatureAmbientFirst,curvatureAmbientSecond,curvatureAmbientRow,k,l,a,b']
  · have he (u : Ω × Ξ) :
        w u*(F u.1.1 u.2.1*G (insert u.1.2.1 u.1.2.2) u.2.2.1)*
          h (V u.1.1 u.2.1+V (insert u.1.2.1 u.1.2.2) u.2.2.1+(cO u.2.2.2-cI u.1.2.1)) =
        curvatureInsideMarkedMass k l u.1*curvatureOutsideMarkedMass a b' u.2*
          (F u.1.1 u.2.1*(G (insert u.1.2.1 u.1.2.2) u.2.2.1*
            h (V u.1.1 u.2.1+V (insert u.1.2.1 u.1.2.2) u.2.2.1+(cO u.2.2.2-cI u.1.2.1)))) := by
      dsimp only [w]
      ring
    rw [sum_congr rfl (fun u _ => he u),curvature_marked_product_mass (k := k) (l := l) (a := a) (b := b')
      (fun u v => F u.1 v.1*(G (insert u.2.1 u.2.2) v.2.1*
        h (V u.1 v.1+V (insert u.2.1 u.2.2) v.2.1+(cO v.2.2-cI u.2.1))))]
    have hh := curvature_actual_adjacent_split_law hm hk hl hiI' hiO' J'
    dsimp only [J',F,G,V,cO,cI] at hh
    simp only [F,G,V,cO,cI,Prod.fst,Prod.snd,← mul_assoc]
    rw [← hh]
    refine expect_congr rfl fun o _ => ?_
    have he := curvature_adjacent_aggregate_read hm o i j hki hkj hai haj (by omega) (by omega) c
    have hi₃ : ((b.K : ℤ)+(i-1)).toNat = k-1 := by dsimp only [k]; omega
    have hi₄ : ((b.g : ℤ)-(i-1)).toNat = a+1 := by dsimp only [a]; omega
    simp only [he,J',curvatureAmbientFirst,curvatureAmbientSecond,curvatureAmbientRow,hi₃,hi₄,k,l,a,b',mul_assoc]

end WindowTree
