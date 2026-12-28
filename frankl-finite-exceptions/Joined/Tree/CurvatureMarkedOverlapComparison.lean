module

public import Joined.Tree.CurvatureMarkedCorrection
public import Joined.Tree.CurvatureOverlapLawFourier
public import Joined.Tree.CurvatureTrialSplitLaws

@[expose] public section

open Finset Window WindowRanks MeasureTheory
open scoped BigOperators Pointwise FourierTransform

namespace WindowTree

/-- Forget the marked common label after applying the one-overlap
conditional distribution. -/
theorem curvature_overlap_unmarked {n k : ℕ} (X : Row n) (hk : 0 < k) (F : Row n → ℝ) :
    (𝔼 y ∈ X, 𝔼 T ∈ Xᶜ.powersetCard (k-1), F (insert y T)) =
      𝔼 Y ∈ overlapSlice X k 1, F Y := by
  rw [← curvature_overlap_one_label X hk (fun Y _ => F Y)]
  refine expect_congr rfl fun Y hY => ?_
  have h := (mem_filter.mp hY).2
  rw [sum_const,h,nsmul_eq_mul,Nat.cast_one,one_mul]

/-- Integrate the uncorrected inside overlap comparison against
the common outside law. The unused outside label is forgotten. -/
theorem curvature_marked_uncorrected_overlap {n N k l a b : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hO : a+b < N)
    (hsize : (k : ℝ)+l ≤ (4/5 : ℝ)*n)
    (hcomp₁ : (k : ℝ) ≤ 6*l) (hcomp₂ : (l : ℝ) ≤ 6*k)
    (F G X Y : Row n → Row N → ℝ)
    (hF : ∀ U V, |F U V| ≤ 1) (hG : ∀ U V, |G U V| ≤ 1)
    (h : ℝ → ℝ) (hd : ContDiff ℝ 2 (fun x => (h x : ℂ)))
    (hs : HasCompactSupport (fun x => (h x : ℂ))) :
    let Ω := Row n × Fin n × Row n
    let Ξ := Row N × Row N × Fin N
    let w (p : Ω × Ξ) := curvatureInsideMarkedMass k l p.1*curvatureOutsideMarkedMass a b p.2
    let T (A C : Row n) (B D : Row N) := F A B*G C D*h (X A B+Y C D)
    let H : ℝ → ℂ := fun x => h x
    |(∑ p : Ω × Ξ, w p*T p.1.1 (insert p.1.2.1 p.1.2.2) p.2.1 p.2.2.1)-
      disjointRankMean k a l b (fun A B C D => T A C B D)| ≤
      (800/((k : ℝ)+l))*(∫ x, ‖𝓕 H x‖) := by
  intro Ω Ξ w T H
  let u (p : Ω) := curvatureInsideMarkedMass k l p
  let v (p : Ξ) := curvatureOutsideMarkedMass a b p
  have hv (p : Ξ) : 0 ≤ v p := curvature_outside_marked_mass_nonneg p
  have hV : ∑ p,v p = 1 := curvature_outside_marked_mass_total hO
  let L := (800/((k : ℝ)+l))*(∫ x, ‖𝓕 H x‖)
  have hI (B D : Row N) :
      |(∑ p : Ω, u p*T p.1 (insert p.2.1 p.2.2) B D)-
        (𝔼 A ∈ slice n k, 𝔼 C ∈ Aᶜ.powersetCard l, T A C B D)| ≤ L := by
    rw [curvature_inside_marked_mass_law k l (fun p => T p.1 (insert p.2.1 p.2.2) B D)]
    rw [expect_congr rfl (fun A _ => curvature_overlap_unmarked A hl (fun C => T A C B D))]
    exact curvature_inside_overlap_smooth hk hl hsize hcomp₁ hcomp₂ (fun A => F A B)
      (fun C => G C D) (fun A => X A B) (fun C => Y C D) (fun _ => hF _ _) (fun _ => hG _ _) h hd hs
  have hM : (∑ p : Ω × Ξ, w p*T p.1.1 (insert p.1.2.1 p.1.2.2) p.2.1 p.2.2.1) =
      ∑ q : Ξ, v q*(∑ p : Ω, u p*T p.1 (insert p.2.1 p.2.2) q.1 q.2.1) := by
    rw [Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by dsimp only [w,u,v]; ring
  have hD (B : Row N) (hB : B ∈ slice N a) (D : Row N) (hD : D ∈ Bᶜ.powersetCard b) :
      ((B∪D)ᶜ).Nonempty := by
    have hd : Disjoint B D := by
      rw [disjoint_comm,← subset_compl_iff_disjoint_right]
      exact (mem_powersetCard.mp hD).1
    rw [← card_pos,card_compl,Fintype.card_fin,card_union_of_disjoint hd,
      (mem_powersetCard.mp hB).2,(mem_powersetCard.mp hD).2]
    omega
  have hL : (∑ q : Ξ, v q*(𝔼 A ∈ slice n k, 𝔼 C ∈ Aᶜ.powersetCard l, T A C q.1 q.2.1)) =
      disjointRankMean k a l b (fun A B C D => T A C B D) := by
    rw [curvature_outside_marked_mass_law a b (fun q => 𝔼 A ∈ slice n k, 𝔼 C ∈ Aᶜ.powersetCard l, T A C q.1 q.2.1)]
    calc
      _ = 𝔼 B ∈ slice N a, 𝔼 D ∈ Bᶜ.powersetCard b, 𝔼 A ∈ slice n k, 𝔼 C ∈ Aᶜ.powersetCard l, T A C B D :=
        expect_congr rfl fun B hB => expect_congr rfl fun D hD' => expect_const (hD B hB D hD') _
      _ = _ := by
        unfold disjointRankMean
        simp only [Last.Lev.realExpect]
        rw [expect_congr rfl (fun B _ => expect_comm _ _ (fun D A => 𝔼 C ∈ Aᶜ.powersetCard l, T A C B D)),
          expect_comm (slice N a) (slice n k)]
        exact expect_congr rfl (fun A _ => expect_congr rfl (fun B _ => expect_comm _ _ _))
  rw [hM,← hL,← sum_sub_distrib]
  simp only [← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun q => v q*L) fun q _ => ?_).trans_eq ?_)
  · rw [abs_mul,abs_of_nonneg (hv q)]
    exact mul_le_mul_of_nonneg_left (hI q.1 q.2.1) (hv q)
  · rw [← sum_mul,hV,one_mul]

end WindowTree
