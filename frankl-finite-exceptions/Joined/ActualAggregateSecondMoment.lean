module

public import Joined.AggregateExtensionMarginal
public import Joined.AggregatePrivateSecondMoment
public import Joined.FrozenRankTestNest

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The second moment of the independent aggregate extensions is
bounded by the square moment of the actual greedy two-row cutoff. -/
theorem actual_aggregate_second_moment_bound {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hM : 2*(b.K+M) ≤ b.m) (hN : 2*(b.g+M) ≤ b.N)
    (hWidths : M ≤ b.K ∧ M ≤ b.g ∧ b.K+b.g = a.d ∧ -(M : ℤ) ≤ L ∧ L ≤ M)
    (hExt : ∀ o ∈ centralDisjointOrders b, ∀ z ∈ Ioc (-2*(M : ℤ)) (max 0 (L+L)),
      (aggregateExtensions b ((chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0) z).Nonempty) :
    let J := Ioc (-2*(M : ℤ)) (max 0 (L+L))
    let F (z : ℤ) (A : Row a.n) := aggregateTrialPass f z A-(if z ≤ 0 then 1 else 0)
    let S (o : ChainOrders b × ChainOrders b) := (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0
    let μ (o : ChainOrders b × ChainOrders b) (z : ℤ) := 𝔼 A ∈ aggregateExtensions b (S o) z, F z A
    let G (π : ChainOrders b) (u v : Fin f.count) :=
      greedyOrderCutoffSum
        (π.1.toEmbedding.trans (rankPairInside b hm))
        (π.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g M L
        (fun j X => j = -(M : ℤ) ∨ f.test u j X = true)
        (fun j X => f.test v j X = true)
    (𝔼 o ∈ centralDisjointOrders b, ((∑ z ∈ J, μ o z)^2+
      ∑ z ∈ J, 𝔼 A ∈ aggregateExtensions b (S o) z, (F z A-μ o z)^2)) ≤
    ∑ u, ∑ v, f.weight u*f.weight v*(𝔼 π : ChainOrders b, (G π u v : ℝ)^2) := by
  classical
  intro J F S μ G
  let lo := -2*(M : ℤ)
  let hi := max 0 (L+L)
  let w (z : ℤ) := 2*(z : ℝ)-1
  obtain ⟨hK,hg,hSize,hLo,hL⟩ := hWidths
  have hLo' : lo ≤ 0 := by dsimp [lo]; omega
  have hHi' : 0 ≤ hi := le_max_left _ _
  have hCond (o : ChainOrders b × ChainOrders b) (ho : o ∈ centralDisjointOrders b) :
      ((∑ z ∈ J, μ o z)^2+∑ z ∈ J, 𝔼 A ∈ aggregateExtensions b (S o) z, (F z A-μ o z)^2) ≤
      ∑ z ∈ J, w z*μ o z :=
    aggregate_private_second_moment_bound f hf (S o) lo hi hLo' hHi' (hExt o ho)
  refine (expect_le_expect hCond).trans ?_
  have hMarginal (z : ℤ) (hz : z ∈ J) :
      (𝔼 o ∈ centralDisjointOrders b, μ o z) = 𝔼 A ∈ aggregateRank b z, F z A := by
    let k := (2*(b.K : ℤ)+z).toNat
    let l := (2*(b.g : ℤ)-z).toNat
    obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
    have hZ : z ≤ 2*(M : ℤ) := by omega
    have hk : (k : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg (by omega)
    have hl : (l : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg (by omega)
    have hkl : k+l = a.d+a.d := by exact_mod_cast (show (k : ℤ)+l = (a.d : ℤ)+a.d by omega)
    have hFit : if 0 ≤ z then b.K+b.K ≤ k ∧ l ≤ b.g+b.g else k ≤ b.K+b.K ∧ b.g+b.g ≤ l := by
      split_ifs <;> omega
    exact central_aggregate_extension_marginal hm (by omega) (by omega) k l z hkl hk hFit (F z)
  have hGreedyBounds (π : ChainOrders b) (u v : Fin f.count) :
      G π u v ∈ Icc lo (L+L) := by
    let e := π.1.toEmbedding.trans (rankPairInside b hm)
    let p := π.2.toEmbedding.trans (rankPairOutside b hm)
    let s := clippedCutoff (-(M : ℤ)) L (fun i =>
      i = -(M : ℤ) ∨ f.test u i
        (orderedSegment e (Equiv.refl _) 0 ((b.K : ℤ)+i).toNat ∪
          orderedSegment p (Equiv.refl _) 0 ((b.g : ℤ)-i).toNat) = true)
    let t := clippedCutoff (-(M : ℤ)) L (fun j =>
      f.test v j
        (orderedSegment e (Equiv.refl _) ((b.K : ℤ)+s).toNat ((b.K : ℤ)+j).toNat ∪
          orderedSegment p (Equiv.refl _) ((b.g : ℤ)-s).toNat ((b.g : ℤ)-j).toNat) = true)
    change s+t ∈ Icc lo (L+L)
    have h₁ : -(M : ℤ) ≤ s ∧ s ≤ L := clippedCutoff_bounds _ _ hLo _
    have h₂ : -(M : ℤ) ≤ t ∧ t ≤ L := clippedCutoff_bounds _ _ hLo _
    exact mem_Icc.mpr ⟨by dsimp [lo]; omega,by omega⟩
  have hSq (π : ChainOrders b) (u v : Fin f.count) :
      (G π u v : ℝ)^2 =
      ∑ z ∈ J, w z*((if z ≤ G π u v then (1 : ℝ) else 0)-(if z ≤ 0 then 1 else 0)) := by
    have hG := mem_Icc.mp (hGreedyBounds π u v)
    have E := cutoff_times_field_telescope lo hi (G π u v) hG.1 (hG.2.trans (le_max_right _ _))
      hLo' hHi' (fun j => (j : ℝ))
    have hStep (z : ℤ) : (z : ℝ)*(z : ℝ)-((z-1 : ℤ) : ℝ)*((z-1 : ℤ) : ℝ) = w z := by
      dsimp only [w]
      push_cast
      ring
    simpa only [hStep,mul_comm (w _),pow_two] using E
  have hTail (z : ℤ) (hz : z ∈ J) :
      (𝔼 A ∈ aggregateRank b z, F z A) =
      ∑ u, ∑ v, f.weight u*f.weight v*
        (𝔼 π : ChainOrders b, (if z ≤ G π u v then (1 : ℝ) else 0)-(if z ≤ 0 then 1 else 0)) := by
    obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
    have hZ : z ≤ 2*(M : ℤ) := by omega
    let k := (2*(b.K : ℤ)+z).toNat
    let l := (2*(b.g : ℤ)-z).toNat
    have hk : (k : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg (by omega)
    have hl : (l : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg (by omega)
    have hkl : k+l = a.d+a.d := by exact_mod_cast (show (k : ℤ)+l = (a.d : ℤ)+a.d by omega)
    have ha : (aggregateRank b z).Nonempty := by
      let X : Row b.m := initialSegment b.m k
      let Y : Row b.N := initialSegment b.N l
      have hX : X.card = k := Last.card_inside (by omega)
      have hY : Y.card = l := Last.card_inside (by omega)
      exact ⟨rankPairRow b hm (X,Y),
        (rank_pair_aggregate_membership b hm k l z hkl hk (X,Y)).mp
          (mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hX⟩,
            mem_powersetCard.mpr ⟨subset_univ _,hY⟩⟩)⟩
    simp only [F,expect_sub_distrib,expect_const ha,expect_const (univ_nonempty : (univ : Finset (ChainOrders b)).Nonempty),mul_sub,
      sum_sub_distrib,← sum_mul]
    simp only [← mul_sum,hf.2.1,mul_one,sum_const,nsmul_eq_mul,card_univ]
    by_cases hTop : z ≤ L+L
    · have H := aggregate_trial_greedy_survival f hf hm hM hN z hz₁.le (by omega) hkl
      simpa only [G,one_mul] using congrArg (fun x : ℝ => x-(if z ≤ 0 then 1 else 0)) H
    · have hZero (u v : Fin f.count) :
        (𝔼 π : ChainOrders b, if z ≤ G π u v then (1 : ℝ) else 0) = 0 :=
        expect_eq_zero fun π _ => if_neg (fun h => hTop (h.trans (mem_Icc.mp (hGreedyBounds π u v)).2))
      simp [aggregate_trial_above_clip f z (by omega) ,hZero]
  simp only [expect_sum_comm,← mul_expect,hSq]
  rw [sum_congr rfl (fun z hz => congrArg (fun a : ℝ => w z*a) ((hMarginal z hz).trans (hTail z hz)))]
  simp only [mul_sum,sum_comm (s := J)]
  simp only [mul_left_comm,expect_sub_distrib,
    expect_const (univ_nonempty : (univ : Finset (ChainOrders b)).Nonempty)]
  exact le_rfl

end WindowRanks
