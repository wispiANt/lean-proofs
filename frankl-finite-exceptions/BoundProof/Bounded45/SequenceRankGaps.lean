module

public import BoundProof.Bounded45.SequenceBenchmark
public import BoundProof.Bounded45.RankGaps
public import BoundProof.Bounded45.Rounding

@[expose] public section

/-! The hypotheses of localisation and recovery at retained ranks in §6. -/

namespace Bounded45

open Filter Finset
open scoped Topology

private theorem feasible_of_fraction {s : FamilySequence} {K : ℕ} {p : ℝ}
    (hn : Tendsto s.n atTop atTop) (hp : p < 1)
    (hm : Tendsto (fun i => (s.blockSize K i : ℝ) / s.n i) atTop (𝓝 p)) :
    ∀ᶠ i in atTop, s.blockSize K i < s.n i := by
  filter_upwards [hm.eventually_lt_const hp, tendsto_atTop.1 hn 1] with i hmi hni
  have hn₀ : (0 : ℝ) < s.n i := by exact_mod_cast (show 0 < s.n i by omega)
  exact_mod_cast (div_lt_one hn₀).mp hmi

theorem fixedRankGaps {s : FamilySequence} {θ T c L : ℝ} {d K : ℕ}
    (hc₁ : 1 ≤ c) (hL : 0 < L) (hK : c * (K + L) < d)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hd : ∀ᶠ i in atTop, s.d i = d) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 4 ∧
      ∀ᶠ i in atTop, RankGap γ (s.r i) (s.t i) (s.n i - s.t i) (s.d i) K ∧
        (s.d i : ℝ) - K ≤ 3 / 5 * ((s.n i : ℝ) - (s.blockSize K i : ℝ)) := by
  have hKd := fixedCandidate_lt hc₁ hL hK.le
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn := population_tendsto hr hdata
  have hdp : ∀ᶠ i in atTop, 0 < s.d i := hd.mono fun i hi => by omega
  have hinv : Tendsto (fun i => (1 : ℝ) / s.d i) atTop (𝓝 (1 / (d : ℝ))) :=
    tendsto_const_nhds.congr' (hd.mono fun i hi => by simp only [hi])
  have hq : Tendsto (fun i => (K : ℝ) / s.d i) atTop (𝓝 ((K : ℝ) / d)) :=
    tendsto_const_nhds.congr' (hd.mono fun i hi => by simp only [hi])
  let p : ℝ := c * (K + L) / d
  have hp : p < 1 := (div_lt_one hdpos).mpr hK
  have hmp : Tendsto (fun i => (s.blockSize K i : ℝ) / s.n i) atTop (𝓝 p) := by
    convert blockFraction_tendsto hr hlambda hc hinv hdp using 2
    dsimp [p]
    ring
  have hpos : ∀ᶠ i in atTop, 0 < s.n i ∧ 0 < s.d i := (tendsto_atTop.1 hn 1).and hdp
  have hexp := exteriorExpansion_tendsto hp hc hmp hq hpos
  have hlimit : 1 < c * (1 - (K : ℝ) / d) / (1 - p) := by
    have hcap : 0 < (d : ℝ) - c * (K + L) := sub_pos.mpr hK
    convert fixedDeficit_gap hc₁ hdpos.le hL hcap using 1
    dsimp [p]
    have hP : 1 - c * (K + L) / (d : ℝ) ≠ 0 := (sub_pos.mpr hp).ne'
    field_simp [hdpos.ne', hcap.ne', hP]
  have hfeas : ∀ᶠ i in atTop, K < s.d i ∧ s.t i + s.r i * K < s.n i :=
    (hd.mono fun i hi => by omega).and (feasible_of_fraction hn hp hmp)
  simpa only [FamilySequence.blockSize, Nat.cast_add, Nat.cast_mul] using
    rankGaps_of_tendsto hL hlimit hr hlambda
      (by simpa only [FamilySequence.blockSize, Nat.cast_add, Nat.cast_mul] using hexp) hfeas

theorem divergingRankGaps {s : FamilySequence} {θ T c L : ℝ} {K : ℕ}
    (hθ : 0 < θ) (hL : 0 < L)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hd : Tendsto s.d atTop atTop) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c)) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 4 ∧
      ∀ᶠ i in atTop, RankGap γ (s.r i) (s.t i) (s.n i - s.t i) (s.d i) K ∧
        (s.d i : ℝ) - K ≤ 3 / 5 * ((s.n i : ℝ) - (s.blockSize K i : ℝ)) := by
  have hc₁ := divergingPopulationRatio_ge hr hlambda hd hdata hc
  have hc' : 1 < c := by linarith
  have hn := population_tendsto hr hdata
  obtain ⟨_, _, hmp, _⟩ := divergingRankParameters hr hlambda hd hdata hc K
  have hq : Tendsto (fun i => (K : ℝ) / s.d i) atTop (𝓝 0) := by
    rw [show (fun i => (K : ℝ) / s.d i) = fun i => (K : ℝ) * (s.d i : ℝ)⁻¹ from
      funext fun _ => div_eq_mul_inv _ _]
    have hdR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hd
    simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hdR).const_mul (K : ℝ)
  have hpos : ∀ᶠ i in atTop, 0 < s.n i ∧ 0 < s.d i :=
    (tendsto_atTop.1 hn 1).and (tendsto_atTop.1 hd 1)
  have hexp := exteriorExpansion_tendsto zero_lt_one hc hmp hq hpos
  simp only [sub_zero, mul_one, div_one] at hexp
  have hfeas : ∀ᶠ i in atTop, K < s.d i ∧ s.t i + s.r i * K < s.n i :=
    (tendsto_atTop.1 hd (K + 1)).and (feasible_of_fraction hn zero_lt_one hmp)
  simpa only [FamilySequence.blockSize, Nat.cast_add, Nat.cast_mul] using
    rankGaps_of_tendsto hL hc' hr hlambda
      (by simpa only [FamilySequence.blockSize, Nat.cast_add, Nat.cast_mul] using hexp) hfeas

private theorem RankGap.of_le {r t N d j : ℕ} {a b : ℝ} (hab : a ≤ b)
    (h : RankGap b r t N d j) : RankGap a r t N d j := by
  refine ⟨h.rank_lt, h.rank_le, h.exterior, h.left.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact (mul_le_mul_of_nonneg_right
      (show 1 + 2 * a ≤ 1 + 2 * b by linarith) (by
        have hP : (r : ℝ) * j ≤ N := by exact_mod_cast h.rank_lt.le
        linarith)).trans h.right

/-- Finitely many retained ranks share a single positive gap parameter. -/
theorem common_rankGap {ι : Type*} {l : Filter ι} {r t N d : ι → ℕ}
    (J : Finset ℕ) (hJ : ∀ j ∈ J, ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 4 ∧
      ∀ᶠ i in l, RankGap γ (r i) (t i) (N i) (d i) j) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 4 ∧
      ∀ᶠ i in l, ∀ j ∈ J, RankGap γ (r i) (t i) (N i) (d i) j := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      exact ⟨1 / 4, by norm_num, le_rfl, Eventually.of_forall (by simp)⟩
  | @insert j J hj ih =>
      obtain ⟨a, ha, ha₄, haJ⟩ := ih fun k hk => hJ k (mem_insert_of_mem hk)
      obtain ⟨b, hb, _, hbJ⟩ := hJ j (mem_insert_self _ _)
      refine ⟨min a b, lt_min ha hb, (min_le_left _ _).trans ha₄, ?_⟩
      filter_upwards [haJ, hbJ] with i hai hbi k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact RankGap.of_le (min_le_right _ _) hbi
      · exact RankGap.of_le (min_le_left _ _) (hai _ hk)

end Bounded45
