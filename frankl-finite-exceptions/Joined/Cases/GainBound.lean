module

public import Joined.Cases.GainCompare
public import Joined.Tree.FrozenOrderUniform

@[expose] public section

/-! The comparison of the gains of two clips. -/

open Finset Window WindowRanks WindowShort WindowTree
open scoped BigOperators

namespace WindowCases

attribute [local instance] Classical.propDecidable

theorem frozen_probability_unit {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (K g M L : ℕ) (test : Row n → Prop) (z : ℤ) (U : Row m) (V : Row N) :
    0 ≤ frozenPairProbability σ τ K g M L test z U V ∧
      frozenPairProbability σ τ K g M L test z U V ≤ 1 := by
  unfold frozenPairProbability
  exact ⟨expect_nonneg (fun _ _ => by split <;> norm_num),
    (expect_le_expect (g := fun _ => (1 : ℝ)) (fun _ _ => by split <;> norm_num)).trans_eq
      (Fintype.expect_const _)⟩

theorem indicator_diff (p q : Prop) :
    |(if p then (1 : ℝ) else 0) - if q then 1 else 0| ≤ if (p ↔ q) then 0 else 1 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem frozen_probability_diff {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (K g M L M' L' : ℕ) (test test' : Row n → Prop) (z : ℤ) (U : Row m) (V : Row N) (k l : ℕ)
    (hU : U.card = k) (hV : V.card = l) :
    |frozenPairProbability σ τ K g M L test z U V -
        frozenPairProbability σ τ K g M' L' test' z U V| ≤
      𝔼 π : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
        if (frozenPairTrial ((π.1.toEmbedding.trans (U.orderEmbOfFin hU).toEmbedding).trans σ)
            ((π.2.toEmbedding.trans (V.orderEmbOfFin hV).toEmbedding).trans τ) K g M L test z ↔
          frozenPairTrial ((π.1.toEmbedding.trans (U.orderEmbOfFin hU).toEmbedding).trans σ)
            ((π.2.toEmbedding.trans (V.orderEmbOfFin hV).toEmbedding).trans τ) K g M' L' test' z)
        then (0 : ℝ) else 1 := by
  subst hU
  subst hV
  unfold frozenPairProbability
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect fun π _ => ?_)
  simp only [Function.Embedding.trans_assoc]
  exact indicator_diff _ _

theorem variance_diff {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    x*(1-x) ≤ y*(1-y) + |x-y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hx.1, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy.2),
      mul_nonneg (sub_nonneg.mpr h) hy.1, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2)]
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hx.1, mul_nonneg (sub_nonneg.mpr h) hy.1]

variable {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) {D : Family a.n} {M L M' L' : ℕ}

include hm in
/-- The probability that the two greedy cutoffs of the two clips differ. -/
theorem pairCut_differ (hK : b.K ≤ a.d) (hD : Admissible a D) (hs : Shifted D)
    (hM : M < M') (hL : L < L') (hLM : L ≤ M) (hR : Room b M' L') :
    (𝔼 o : OrderPair b.m b.N, if pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L =
        pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M' L' then (0 : ℝ) else 1) ≤
      ((M : ℝ)+L+2) * (b.p D (L+1 : ℕ) + (1 - b.p D (-(M : ℤ)))) := by
  have hr := hR
  obtain ⟨hLM', h₁, h₂, h₃, h₄⟩ := hR
  have hR₁ : Room b (M+1) (L+1) := ⟨by omega, by omega, by omega, h₃, h₄⟩
  let δ := b.p D (L+1 : ℕ) + (1 - b.p D (-(M : ℤ)))
  let Q (k u : ℕ) (o : OrderPair b.m b.N) : ℝ := if Leaves b hm D M L o k u then 1 else 0
  have hpt (o : OrderPair b.m b.N) :
      (if pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L =
        pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M' L' then (0 : ℝ) else 1) ≤
      Q 0 0 o + ∑ k ∈ Icc (-(M : ℤ)) (L : ℤ), Q ((b.K : ℤ)+k).toNat ((b.g : ℤ)-k).toNat o := by
    have hQ (k u : ℕ) : 0 ≤ Q k u o := by dsimp only [Q]; split_ifs <;> norm_num
    have hS : 0 ≤ ∑ k ∈ Icc (-(M : ℤ)) (L : ℤ), Q ((b.K : ℤ)+k).toNat ((b.g : ℤ)-k).toNat o :=
      sum_nonneg fun k _ => hQ _ _
    split_ifs with h
    · exact add_nonneg (hQ _ _) hS
    · by_cases h₀ : Leaves b hm D M L o 0 0
      · have : Q 0 0 o = 1 := if_pos h₀
        linarith
      · have : ∃ k ∈ Icc (-(M : ℤ)) (L : ℤ),
            Leaves b hm D M L o ((b.K : ℤ)+k).toNat ((b.g : ℤ)-k).toNat := by
          by_contra hc
          push Not at hc
          exact h (pairCut_eq b hm hK hD hs hM hL hr o h₀ hc)
        obtain ⟨k, hk, hl⟩ := this
        have h₁ : Q ((b.K : ℤ)+k).toNat ((b.g : ℤ)-k).toNat o = 1 := if_pos hl
        have h₂ := single_le_sum (f := fun k : ℤ => Q ((b.K : ℤ)+k).toNat ((b.g : ℤ)-k).toNat o)
          (fun k _ => hQ _ _) hk
        rw [h₁] at h₂
        linarith [hQ 0 0]
  refine (expect_le_expect fun o _ => hpt o).trans ?_
  rw [expect_add_distrib, expect_sum_comm]
  have h₀ := leaves_prob b hm (D := D) (M := M) (L := L) hK hR₁ 0 0 (by omega) (by omega)
  have h₁ : ∑ k ∈ Icc (-(M : ℤ)) (L : ℤ),
      (𝔼 o : OrderPair b.m b.N, Q ((b.K : ℤ)+k).toNat ((b.g : ℤ)-k).toNat o) ≤
        ∑ _k ∈ Icc (-(M : ℤ)) (L : ℤ), δ := sum_le_sum fun k hk => by
    have := mem_Icc.mp hk
    exact leaves_prob b hm (D := D) (M := M) (L := L) hK hR₁ _ _ (by omega) (by omega)
  rw [sum_const, nsmul_eq_mul, Int.card_Icc] at h₁
  have e : (((L : ℤ)+1 - -(M : ℤ)).toNat : ℝ) = (M : ℝ)+L+1 := by
    have : ((L : ℤ)+1 - -(M : ℤ)).toNat = M+L+1 := by omega
    rw [this]; push_cast; ring
  rw [e] at h₁
  refine (add_le_add h₀ h₁).trans (le_of_eq ?_)
  ring

/-- **Comparison of gains.** -/
theorem gain_compare (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hD : Admissible a D) (hs : Shifted D)
    (hM : M < M') (hL : L < L') (hLM : L ≤ M) (hR : Room b M' L') :
    mergerGain (familyTests b D M L) ≤ mergerGain (familyTests b D M' L') +
      2*((M : ℝ)+L) * (((M : ℝ)+L+2) * (b.p D (L+1 : ℕ) + (1 - b.p D (-(M : ℤ))))) := by
  have hr := hR
  obtain ⟨hLM', h₁, h₂, h₃, h₄⟩ := hR
  have hRs : Room b M L := ⟨hLM, by omega, by omega, h₃, h₄⟩
  rw [mergerGain_eq_pairGain b hm hK hD 0 0 (by omega) (by omega),
    mergerGain_eq_pairGain b hm hK hD 0 0 (by omega) (by omega)]
  unfold CompletedOrderData.pairGain
  simp only [clippedOrderData]
  let I := univ.map (rankPairInside b hm)
  let H (M L : ℕ) (z : ℤ) U V := frozenPairProbability (rankPairInside b hm) (rankPairOutside b hm)
    b.K b.g M L (clippedPartition D I 1 (b.K+b.g) (b.K-M) (b.K+L)) z U V
  let f (M L : ℕ) (z : ℤ) : ℝ := 𝔼 U ∈ slice b.m (2*(b.K : ℤ)+z).toNat,
    𝔼 V ∈ slice b.N (2*(b.g : ℤ)-z).toNat, H M L z U V * (1 - H M L z U V)
  let Δ := ((M : ℝ)+L+2) * (b.p D (L+1 : ℕ) + (1 - b.p D (-(M : ℤ))))
  have hf₀ (z : ℤ) : 0 ≤ f M' L' z := expect_nonneg fun U _ => expect_nonneg fun V _ => by
    have h := frozen_probability_unit (rankPairInside b hm) (rankPairOutside b hm) b.K b.g M' L'
      (clippedPartition D I 1 (b.K+b.g) (b.K-M') (b.K+L')) z U V
    exact mul_nonneg h.1 (sub_nonneg.mpr h.2)
  have hstep (z : ℤ) (hz : z ∈ Ioc (-(M : ℤ)-M) ((L : ℤ)+L)) : f M L z ≤ f M' L' z + Δ := by
    have hz₁ := mem_Ioc.mp hz
    have hI : ((2*(b.K : ℤ)+z).toNat) ≤ b.m := by omega
    have hO : ((2*(b.g : ℤ)-z).toNat) ≤ b.N := by omega
    let test (M L : ℕ) := clippedPartition D I 1 (b.K+b.g) (b.K-M) (b.K+L)
    let F (σ : Fin (2*(b.K : ℤ)+z).toNat ↪ Fin b.m) (τ : Fin (2*(b.g : ℤ)-z).toNat ↪ Fin b.N) : ℝ :=
      if (frozenPairTrial (σ.trans (rankPairInside b hm)) (τ.trans (rankPairOutside b hm))
          b.K b.g M L (test M L) z ↔
        frozenPairTrial (σ.trans (rankPairInside b hm)) (τ.trans (rankPairOutside b hm))
          b.K b.g M' L' (test M' L') z) then 0 else 1
    have hu := WindowTree.frozen_two_order_uniform (Fin.castLEEmb hI) (Fin.castLEEmb hO) F
    have hd : (𝔼 π : Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N),
        F ((Fin.castLEEmb hI).trans π.1.toEmbedding) ((Fin.castLEEmb hO).trans π.2.toEmbedding)) ≤
        Δ := by
      refine (expect_le_expect fun o _ => ?_).trans
        (pairCut_differ b hm hK hD hs hM hL hLM hr)
      have t₁ := trial_iff_pairCut b hm hK hD hs hRs o z
        (mem_Icc.mpr ⟨by omega, by omega⟩) hI hO
      have t₂ := trial_iff_pairCut b hm hK hD hs hr o z
        (mem_Icc.mpr ⟨by omega, by omega⟩) hI hO
      by_cases h : pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L =
        pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M' L'
      · rw [if_pos h]
        rw [h] at t₁
        exact (if_pos (t₁.trans t₂.symm)).le
      · rw [if_neg h]
        dsimp only [F]
        split_ifs <;> norm_num
    rw [hu] at hd
    refine le_trans ?_ (add_le_add le_rfl hd)
    dsimp only [f]
    rw [← expect_add_distrib]
    refine expect_le_expect fun U hU => ?_
    rw [← expect_add_distrib]
    refine expect_le_expect fun V hV => ?_
    have hU' := (mem_powersetCard.mp hU).2
    have hV' := (mem_powersetCard.mp hV).2
    rw [dif_pos (And.intro hU' hV')]
    exact (variance_diff (frozen_probability_unit _ _ _ _ _ _ _ _ _ _)
      (frozen_probability_unit _ _ _ _ _ _ _ _ _ _)).trans
        (add_le_add le_rfl (frozen_probability_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU' hV'))
  change ∑ z ∈ Ioc (-(M : ℤ)-M) ((L : ℤ)+L), f M L z ≤
    (∑ z ∈ Ioc (-(M' : ℤ)-M') ((L' : ℤ)+L'), f M' L' z) + 2*((M : ℝ)+L)*Δ
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Int.card_Ioc]
  have e : (((L : ℤ)+L - (-(M : ℤ)-M)).toNat : ℝ) = 2*((M : ℝ)+L) := by
    have : ((L : ℤ)+L - (-(M : ℤ)-M)).toNat = 2*(M+L) := by omega
    rw [this]; push_cast; ring
  rw [e]
  refine add_le_add ?_ le_rfl
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (by omega) (by omega)) fun z _ _ => hf₀ z

end WindowCases
