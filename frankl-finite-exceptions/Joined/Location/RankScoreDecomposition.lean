module

public import Joined.Location.LocalRankLaw
public import Joined.Location.PartVariance

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- A sum over a joined row is exactly the sum of its local scores. -/
theorem score_join_parts {m N : ℕ} (v : Fin (m+N) → ℝ) (X : Row m) (Y : Row N) :
    score v (joinParts X Y) =
      score (fun x => v (x.castAdd N)) X+score (fun y => v (y.natAdd m)) Y := by
  unfold score joinParts
  rw [sum_union, sum_map, sum_map]
  · rfl
  · refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨u,_,hu⟩ := mem_map.mp hx
    obtain ⟨w,_,hw⟩ := mem_map.mp hy
    have h := congrArg Fin.val (hu.trans hw.symm)
    change u.val = m+w.val at h
    have := u.isLt
    omega

/-- The conditional mean of a centered score is the mean gap times
the signed difference between the population and row ranks. -/
theorem centered_rank_score_decomposition {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (v : Fin (m+N) → ℝ) (hv : ∑ x, v x = 0) (X : Row m) (Y : Row N) :
    let u := partMean (univ : Row m) (fun x => v (x.castAdd N))
    let w := partMean (univ : Row N) (fun y => v (y.natAdd m))
    let d := X.card+Y.card
    score v (joinParts X Y) =
      (w-u)*((d:ℝ)/(m+N:ℕ)*m-X.card)+
      (∑ x ∈ X, (v (x.castAdd N)-u))+
      (∑ y ∈ Y, (v (y.natAdd m)-w)) := by
  intro u w d
  have hU : (∑ x : Fin m, v (x.castAdd N)) = (m:ℝ)*u := by
    rw [← sum_partMean (univ : Row m),sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hW : (∑ y : Fin N, v (y.natAdd m)) = (N:ℝ)*w := by
    rw [← sum_partMean (univ : Row N),sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hSum : (m:ℝ)*u+N*w = 0 := by
    rw [Fin.sum_univ_add,hU,hW] at hv
    exact hv
  have hSize : ((m+N:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.add_pos_left hm N).ne'
  rw [score_join_parts,score,score,sum_sub_distrib,sum_sub_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  dsimp [d]
  push_cast
  field_simp
  linear_combination ((X.card:ℝ)+Y.card)*hSum

end Window.Location
