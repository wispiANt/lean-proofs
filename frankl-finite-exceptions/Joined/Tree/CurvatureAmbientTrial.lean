module

public import Joined.Tree.CurvatureAggregateRankMove
public import Joined.Tree.CurvatureAmbientTrialGeometry

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- A row of a prescribed offset in the two ambient positional
intervals, beginning at the given inside and outside positions. -/
noncomputable def curvatureAmbientRow {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (o : ChainOrders b) (i : ℤ) (s t : ℕ) : Row a.n :=
  rankPairRow b hm (o.1 • curvatureAmbientInterval b.m s ((b.K : ℤ)+i).toNat,
    o.2 • curvatureAmbientInterval b.N t ((b.g : ℤ)-i).toNat)

noncomputable def curvatureAmbientAggregate {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (o : ChainOrders b) (z : ℤ) : Row a.n :=
  let A := curvatureAggregatePositions b.m b.N b.K b.g z
  rankPairRow b hm (o.1 • A.1,o.2 • A.2)

noncomputable def curvatureAmbientFirst {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n) (o : ChainOrders b) (i : ℤ) : ℝ :=
  curvatureTrialMeanProfile f i (curvatureAmbientRow hm o i 0 0)

noncomputable def curvatureAmbientSecond {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n) (o : ChainOrders b) (i j : ℤ) : ℝ :=
  curvatureTrialMeanProfile f j
    (curvatureAmbientRow hm o j ((b.K : ℤ)+i).toNat ((b.g : ℤ)-i).toNat)

theorem curvature_trial_mean_zero_outside {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hHi : L ≤ (M : ℤ)) (i : ℤ) (X : Row a.n)
    (hi : i ∉ Ioc (-(M : ℤ)) (M : ℤ)) : curvatureTrialMeanProfile f i X = 0 := by
  simp only [curvatureTrialMeanProfile,curvature_trial_profile_zero f hHi _ i X hi,mul_zero,sum_const_zero]

/-- At each tested aggregate rank the full averaged trial identity
can be evaluated using ambient positions. Inactive ranks contribute
zero even if their requested rows would exceed the frozen prefix. -/
theorem curvature_ambient_trial_expansion {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hSize : b.K+b.g = a.d)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ (M : ℤ))
    (z : ℤ) (hz : |z| ≤ 2*M) (w : Row a.n → ℝ) :
    let J := Ioc (-(M : ℤ)) (M : ℤ)
    let F := curvatureAmbientFirst f hm
    let G := curvatureAmbientSecond f hm
    (𝔼 A ∈ aggregateRank b z, aggregateTerm f z A*w A) =
      𝔼 o : ChainOrders b,
        (G o 0 z+F o z+
          ∑ i ∈ J, F o i*(G o i (z-i)-G o (i-1) (z-i+1)))*w (curvatureAmbientAggregate hm o z) := by
  intro J F G
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  let k := (2*(b.K : ℤ)+z).toNat
  let l := (2*(b.g : ℤ)-z).toNat
  have hke : (k : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg (by omega)
  have hle : (l : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg (by omega)
  have hk : k ≤ b.m := by omega
  have hl : l ≤ b.N := by omega
  have hkl : k+l = a.d+a.d := by omega
  have hK (i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) L) : ((b.K : ℤ)+i).toNat ≤ k := by
    have := mem_Icc.mp hi
    omega
  have hL (i : ℤ) (hi : i ∈ Icc (-(M : ℤ)) L) : ((b.g : ℤ)-i).toNat ≤ l := by
    have := mem_Icc.mp hi
    omega
  rw [curvature_trial_integrated_expansion f hf hm hLo hHi hk hl z hz₁ hkl hke hK hL w]
  refine expect_congr rfl fun o _ => ?_
  let e := ((Fin.castLEEmb hk).trans o.1.toEmbedding).trans (rankPairInside b hm)
  let d := ((Fin.castLEEmb hl).trans o.2.toEmbedding).trans (rankPairOutside b hm)
  have hAgg : univ.map e ∪ univ.map d = curvatureAmbientAggregate hm o z := by
    change univ.map (((Fin.castLEEmb hk).trans o.1.toEmbedding).trans (rankPairInside b hm)) ∪
      univ.map (((Fin.castLEEmb hl).trans o.2.toEmbedding).trans (rankPairOutside b hm)) = _
    rw [curvature_ambient_prefix_map,curvature_ambient_prefix_map]
    rfl
  have hF (i : ℤ) : (curvatureTrialProfilesAt f e d i (z-i)).1 = F o i := by
    by_cases hi : i ∈ J
    · have := mem_Ioc.mp hi
      have hi₁ : 0+((b.K : ℤ)+i).toNat ≤ k := by omega
      have hi₂ : 0+((b.g : ℤ)-i).toNat ≤ l := by omega
      simp only [F,curvatureTrialProfilesAt,curvatureAmbientFirst,curvatureAmbientRow,curvatureTrialRow,rankPairRow]
      rw [curvature_read_ambient_interval (rankPairInside b hm) o.1 hk hi₁,
        curvature_read_ambient_interval (rankPairOutside b hm) o.2 hl hi₂]
    · simp only [F,curvatureTrialProfilesAt,curvatureAmbientFirst,curvature_trial_mean_zero_outside f hHi i _ hi]
  have hG (i j : ℤ) (hij : i+j = z) (hi : -(M : ℤ)-1 ≤ i) (hi' : i ≤ M) :
      (curvatureTrialProfilesAt f e d i j).2 = G o i j := by
    by_cases hj : j ∈ J
    · have := mem_Ioc.mp hj
      have hfit₁ : ((b.K : ℤ)+i).toNat+((b.K : ℤ)+j).toNat ≤ k := by omega
      have hfit₂ : ((b.g : ℤ)-i).toNat+((b.g : ℤ)-j).toNat ≤ l := by omega
      simp only [G,curvatureTrialProfilesAt,curvatureAmbientSecond,curvatureAmbientRow,curvatureTrialRow,rankPairRow]
      rw [curvature_read_ambient_interval (rankPairInside b hm) o.1 hk hfit₁,
        curvature_read_ambient_interval (rankPairOutside b hm) o.2 hl hfit₂]
    · simp only [G,curvatureTrialProfilesAt,curvatureAmbientSecond,curvature_trial_mean_zero_outside f hHi j _ hj]
  change (((curvatureTrialProfilesAt f e d 0 (z-0)).2+(curvatureTrialProfilesAt f e d z (z-z)).1+
      ∑ i ∈ J, (curvatureTrialProfilesAt f e d i (z-i)).1*
        ((curvatureTrialProfilesAt f e d i (z-i)).2-(curvatureTrialProfilesAt f e d (i-1) (z-(i-1))).2))*
    w (univ.map e ∪ univ.map d)) = _
  rw [hAgg,sub_zero,hG 0 z (by omega) (by omega) (by omega),hF]
  congr 2
  exact sum_congr rfl fun i hi => by
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
    rw [hF,hG i (z-i) (by omega) (by omega) hi₂,hG (i-1) (z-(i-1)) (by omega) (by omega) (by omega),
      show z-(i-1) = z-i+1 by ring]

end WindowTree
