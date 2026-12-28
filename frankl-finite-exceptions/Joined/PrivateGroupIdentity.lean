module

public import Joined.GroupOrderStationarity
public import Joined.PairGreedySecondMoment
public import Joined.PrivateGroupCutoff

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The delayed group pass tests obtained from a private cutoff
remain nested throughout the full width of the group experiment. -/
theorem private_group_pass_nested {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (o : FullPartOrders b) (u : Fin f.count) (s t : ℕ)
    (hI : s+(b.K+M) ≤ b.m) (hO : t+(b.g+M) ≤ b.N)
    (i j : ℤ) (hi : -(M : ℤ) ≤ i) (hij : i ≤ j) (hj : j ≤ M)
    (h : (privateGroupTests f).pass u j ((privateGroupTests f).row o s t j)) :
    (privateGroupTests f).pass u i ((privateGroupTests f).row o s t i) := by
  let D := privateGroupTests f
  by_cases hlo : i ≤ -(M : ℤ)
  · exact Or.inl (by simpa only [GroupRankTests.low,Nat.one_mul] using hlo)
  have h' : j ≤ -(M : ℤ) ∨ j ≤ M ∧ f.test u j (D.row o s t j) = true := by
    simpa only [GroupRankTests.pass,GroupRankTests.low,GroupRankTests.high,privateGroupTests,Nat.one_mul,D] using h
  rcases h' with hjlo | ⟨_,hp⟩
  · omega
  have hjL : j ≤ L := by
    by_contra! hn
    have H := (hf.2.2 u).2.2.2.2.2.2.2.2.2.2.1 j hn (D.row o s t j)
    dsimp only at H
    rw [hp,if_pos rfl] at H
    norm_num at H
  let π := fullPartOrdersEquiv b hm o
  obtain ⟨E,hE⟩ := order_shift_segment (rankPairInside b hm) s (by omega)
  obtain ⟨G,hG⟩ := order_shift_segment (rankPairOutside b hm) t (by omega)
  have hRow (q : ℤ) (hq₀ : -(M : ℤ) ≤ q) (hq₁ : q ≤ M) :
      D.row o s t q = (chainOfOrders (E π.1,G π.2)).row q := by
    rw [show D.row o s t q = (privateGroupTests f).row o s t q from rfl,private_group_row_eq f hm]
    rw [hE π.1 _ (by omega),hG π.2 _ (by omega),private_ordered_prefix_row b hm (E π.1,G π.2)]
  rw [hRow j (by omega) hj] at hp
  have hp' := private_rank_test_nest f hf u (E π.1,G π.2) i j hi hij hjL hp
  rw [← hRow i hi (hij.trans hj)] at hp'
  exact Or.inr ⟨by simpa only [GroupRankTests.high,Nat.one_mul] using hij.trans hj,hp'⟩

/-- The signed merger identity applies to two arbitrary private
choices of the rank test with the stated room in both parts. -/
theorem private_group_merger_identity {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hM : 2*(b.K+M) ≤ b.m) (hN : 2*(b.g+M) ≤ b.N)
    (φ : ℤ → ℝ) :
    let D := privateGroupTests f
    let Q := Icc D.low D.high ×ˢ Icc D.low D.high
    let Δ (x : ℤ) := φ x-φ (x-1)
    mergedMean D D φ - independentGroupMean D D φ =
      (∑ z ∈ Q, (Δ (z.1+z.2)-Δ (z.1+z.2-1))*
        (groupJoint D D false z.1 z.2-groupSurvival D z.1*groupSurvival D z.2)) +
      ∑ z ∈ Q, Δ (z.1+z.2-1)*(groupJoint D D false z.1 z.2-groupJoint D D true z.1 z.2) := by
  intro D Q Δ
  have hLo : D.low = -(M : ℤ) := by simp [GroupRankTests.low]
  have hHi : D.high = (M : ℤ) := by simp [GroupRankTests.high]
  have hI : ((univ : Row a.n) ∩ initialSegment a.n b.m).card = b.m := by
    rw [univ_inter,card_initialSegment hm]
  have hO : ((univ : Row a.n) \ initialSegment a.n b.m).card = b.N := by
    rw [← compl_eq_univ_sdiff,card_compl,Fintype.card_fin,card_initialSegment hm]
    rfl
  have hRoom (z : ℤ) (hz : z ∈ Icc D.low D.high) :
      startInside b 1 z+(b.K+M) ≤ b.m ∧ startOutside b 1 z+(b.g+M) ≤ b.N := by
    rw [hLo,hHi] at hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
    simp only [startInside,startOutside,Nat.one_mul]
    omega
  apply group_merger_identity D D hf.2.1 hf.2.1 _ _ _ φ
  · intro o u i j hi hij hj hp
    exact private_group_pass_nested f hf hm o u 0 0 (by omega) (by omega)
      i j (hLo ▸ hi) hij (hHi ▸ hj) hp
  · intro o u z i j hz hi hij hj hp
    have H := hRoom z hz
    exact private_group_pass_nested f hf hm o u _ _ H.1 H.2 i j
      (hLo ▸ hi) hij (hHi ▸ hj) hp
  · intro ψ
    have hRoom₀ := hRoom D.low (mem_Icc.mpr ⟨le_rfl,by rw [hLo,hHi]; omega⟩)
    apply group_cutoff_stationary D _ _ (hI.symm ▸ (by omega)) (hO.symm ▸ (by omega)) _ ψ
    intro j hj
    rw [hI,hO]
    rw [hLo,hHi] at hj
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
    simp only [Nat.one_mul]
    exact ⟨by omega,by omega⟩

end WindowRanks
