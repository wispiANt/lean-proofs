module

public import BoundProof.First45.Errors

@[expose] public section

/-! Bounded-rank localisation in §6. The exceptional ranks are accounted for
separately from members of the retained ranks that have large error. -/

open Filter Finset First45
open scoped Topology

namespace Bounded45

/-- The numerical hypotheses of the rare-error estimate for a retained rank. -/
structure RankGap (γ : ℝ) (r t N d j : ℕ) : Prop where
  rank_lt : r * j < N
  rank_le : j ≤ d
  exterior : d - j ≤ N - r * j
  left : (r : ℝ) * j ≤ (1 - 2 * γ) * (t + r * j)
  right : (1 + 2 * γ) * (N - r * j) ≤ r * ((d : ℝ) - j)

/-- Given a bound on the number of retained ranks, discard the members with
large error at a cost of at most `ε` times the size of the uniform layer,
in addition to the given exceptional subfamily. -/
theorem boundedRanks_goodSubfamily (γ ε : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (hε : 0 < ε) (M : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ r t n N d : ℕ, 0 < r → N + t = n → 0 < t →
      ∀ (J : Finset ℕ) (D E : Finset (Finset ℕ)), J.card ≤ M →
      (∀ j ∈ J, RankGap γ r t N d j) →
      D ⊆ E ∪ J.biUnion (fun j => rk n d (N - r * j) j) →
      ∃ G ⊆ D,
        (∀ X ∈ G, ∃ j ∈ J, X ∈ rk n d (N - r * j) j ∧ GoodG γ r n N (N - r * j) H X) ∧
        ((D \ G).card : ℝ) ≤ (E.card : ℝ) + ε * (n.choose d : ℝ) := by
  classical
  obtain ⟨K₀, hK₀, hrare⟩ := rareG hγ hγ'
  have hc : -(γ / 6) < 0 := by linarith
  have hlim : Tendsto (fun H : ℝ => K₀ * Real.exp (-(γ / 6) * H)) atTop (𝓝 0) := by
    have harg : Tendsto (fun H : ℝ => -(γ / 6) * H) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg hc
    simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp harg).const_mul K₀
  have hsmall : 0 < ε / ((M : ℝ) + 1) := by positivity
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hlim.eventually_le_const hsmall)
  let H := max A 1
  have hscale : K₀ * Real.exp (-(γ * H / 6)) ≤ ε / ((M : ℝ) + 1) := by
    rw [show -(γ * H / 6) = -(γ / 6) * H by ring]
    exact hA H (le_max_left _ _)
  refine ⟨H, (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_right _ _), ?_⟩
  intro r t n N d hr hn ht J D E hJ hgap hD
  let Bad (j : ℕ) := (rk n d (N - r * j) j).filter fun X => ¬ GoodG γ r n N (N - r * j) H X
  let G := D.filter fun X =>
    ∃ j ∈ J, X ∈ rk n d (N - r * j) j ∧ GoodG γ r n N (N - r * j) H X
  refine ⟨G, filter_subset _ _, fun X hX => (mem_filter.mp hX).2, ?_⟩
  have hcover : D \ G ⊆ E ∪ J.biUnion Bad := by
    intro X hX
    obtain ⟨hXD, hXG⟩ := mem_sdiff.mp hX
    rcases mem_union.mp (hD hXD) with hE | hj
    · exact mem_union_left _ hE
    · obtain ⟨j, hj, hXj⟩ := mem_biUnion.mp hj
      have hb : ¬ GoodG γ r n N (N - r * j) H X :=
        fun hg => hXG (mem_filter.mpr ⟨hXD, j, hj, hXj, hg⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hXj, hb⟩⟩)
  have hBad (j : ℕ) (hj : j ∈ J) :
      ((Bad j).card : ℝ) ≤ ε / ((M : ℝ) + 1) * (n.choose d : ℝ) := by
    have g := hgap j hj
    have hrk : ((rk n d (N - r * j) j).card : ℝ) ≤ n.choose d := by
      exact_mod_cast (show (rk n d (N - r * j) j).card ≤ n.choose d by
        unfold rk
        exact (card_filter_le _ _).trans (by simp))
    exact (hrare r t n N d j hr hn ht g.rank_lt g.rank_le g.exterior g.left g.right H).trans
      (mul_le_mul hscale hrk (Nat.cast_nonneg _) hsmall.le)
  have hsum : ((J.biUnion Bad).card : ℝ) ≤ ∑ j ∈ J, ((Bad j).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := J) (t := Bad))
  have htotal : ((J.biUnion Bad).card : ℝ) ≤ ε * (n.choose d : ℝ) := by
    refine hsum.trans ((sum_le_sum hBad).trans ?_)
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hJ' : (J.card : ℝ) ≤ M := by exact_mod_cast hJ
    nlinarith [mul_le_mul_of_nonneg_right hJ' hε.le]
  have hc' : ((D \ G).card : ℝ) ≤ (E.card : ℝ) + (J.biUnion Bad).card := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
  linarith

end Bounded45
