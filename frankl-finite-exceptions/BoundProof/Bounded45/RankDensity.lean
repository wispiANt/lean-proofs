module

public import BoundProof.Bounded45.PoissonRank
public import Chord.Defs
public import BoundProof.First45.Fam

@[expose] public section

/-! Convert the sampling limits in §6 into densities of uniform-layer models. -/

namespace Bounded45

open Filter Finset First45
open scoped Topology BigOperators

theorem rank_card {n d m j : ℕ} (hm : m ≤ n) (hj : j ≤ d) :
    (rk n d (n - m) j).card = m.choose j * (n - m).choose (d - j) := by
  have hd : d = j + (d - j) := by omega
  conv_lhs => rw [hd, card_rk (Nat.sub_le _ _), Nat.sub_sub_self hm]

private theorem rankUnion (n d P K : ℕ) :
    model n d P K = (range (K + 1)).biUnion (fun j => rk n d P j) := by
  classical
  ext X
  simp only [mem_model, mem_biUnion, mem_rk, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hs, hd, hK⟩
    exact ⟨_, hK, hs, hd, rfl⟩
  · rintro ⟨j, hj, hs, hd, rfl⟩
    exact ⟨hs, hd, hj⟩

theorem modelDensity_eq_sum {n d m K : ℕ} (hm : m ≤ n) (hK : K ≤ d) :
    ((model n d (n - m) K).card : ℝ) / n.choose d =
      ∑ j ∈ range (K + 1), (m.choose j : ℝ) * (n - m).choose (d - j) / n.choose d := by
  classical
  have hdisj : (↑(range (K + 1)) : Set ℕ).PairwiseDisjoint (fun j => rk n d (n - m) j) := by
    intro j _ h _ hjh
    exact disjoint_left.mpr fun X hXj hXh =>
      hjh ((mem_rk.mp hXj).2.2.symm.trans (mem_rk.mp hXh).2.2)
  rw [rankUnion, card_biUnion hdisj, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro j hj
  rw [rank_card hm ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hK), Nat.cast_mul]

theorem fixedModel_tendsto {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {p : ℝ}
    (hm : Tendsto m l atTop) (hm' : Tendsto (fun i => n i - m i) l atTop)
    (hn : Tendsto n l atTop) (hle : ∀ᶠ i in l, m i ≤ n i)
    (hp : Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 p)) (d K : ℕ) (hK : K ≤ d) :
    Tendsto (fun i => ((model (n i) d (n i - m i) K).card : ℝ) / (n i).choose d)
      l (𝓝 (Chord.binCDF d K p)) := by
  have hsum := tendsto_finsetSum (range (K + 1)) fun j hj =>
    fixedRank_tendsto hm hm' hn (tendsto_natCast_atTop_atTop.comp hn) hle hp d j
      ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hK)
  apply hsum.congr'
  filter_upwards [hle] with i hi
  exact (modelDensity_eq_sum hi hK).symm

theorem poissonModel_tendsto {ι : Type*} {l : Filter ι} {d m n : ι → ℕ} {μ : ℝ}
    (hd : Tendsto d l atTop) (hm : Tendsto m l atTop) (hn : Tendsto n l atTop)
    (hdn : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0))
    (hmn : Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 0))
    (hmean : Tendsto (fun i => (d i : ℝ) * m i / n i) l (𝓝 μ)) (K : ℕ) :
    Tendsto (fun i => ((model (n i) (d i) (n i - m i) K).card : ℝ) / (n i).choose (d i))
      l (𝓝 (Chord.poisCDF K μ)) := by
  have hsum := tendsto_finsetSum (range (K + 1)) fun j _ =>
    poissonRank_tendsto hd hm hn hdn hmn hmean j
  simp_rw [mul_comm (_ / _) (Real.exp _), ← mul_sum] at hsum
  apply hsum.congr'
  filter_upwards [tendsto_atTop.1 hd K, hmn.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    tendsto_atTop.1 hn 1] with i hdi hmi hni
  have hn0 : (0 : ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
  have hmle : m i ≤ n i := by exact_mod_cast (div_le_one hn0).mp hmi
  exact (modelDensity_eq_sum hmle hdi).symm

end Bounded45
