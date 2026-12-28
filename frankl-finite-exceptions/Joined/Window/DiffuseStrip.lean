module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Window.WidthChoice

@[expose] public section

open Finset Filter
open scoped Topology

namespace Window

/-- Summation over disjoint ranks in the propagation argument of §29.1.
The propagation premise is a bound on the conditional event mass at each
rank reached from the source. -/
theorem strip_mass_bound_of_propagation {a : Parameters} (b : Split a)
    (J : Finset ℤ) (cost : Row a.n → ℝ) (event : ℤ → Row a.n → Prop)
    [∀ j, DecidablePred (event j)] {mass atom weight : ℝ}
    (hm : 0 ≤ mass) (hw : 0 ≤ weight) (hSlice : 0 < (slice a.n a.d).card)
    (hAtom : ∀ j ∈ J, atom ≤ b.W j)
    (hPropagate : ∀ j ∈ J, mass * (b.rank j).card ≤ ((b.rank j).filter (event j)).card)
    (hCost : ∀ j ∈ J, ∀ X ∈ (b.rank j).filter (event j), weight ≤ cost X)
    (hNonneg : ∀ X ∈ slice a.n a.d, 0 ≤ cost X) :
    (J.card : ℝ) * mass * atom * weight ≤ expectation (slice a.n a.d) cost := by
  classical
  let S := slice a.n a.d
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hSlice
  have hRank (j : ℤ) (hj : j ∈ J) :
      mass * atom * weight * (S.card : ℝ) ≤ ∑ X ∈ b.rank j, cost X := by
    have hAtom' : atom * (S.card : ℝ) ≤ (b.rank j).card :=
      (le_div_iff₀ hS).mp (hAtom j hj)
    have hProp := (mul_le_mul_of_nonneg_left hAtom' hm).trans (hPropagate j hj)
    calc
      _ = (mass * (atom * (S.card : ℝ))) * weight := by ring
      _ ≤ (((b.rank j).filter (event j)).card : ℝ) * weight :=
        mul_le_mul_of_nonneg_right hProp hw
      _ = ∑ _X ∈ (b.rank j).filter (event j), weight := by simp
      _ ≤ ∑ X ∈ (b.rank j).filter (event j), cost X := sum_le_sum (hCost j hj)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun X hX _ =>
        hNonneg X (mem_filter.mp hX).1)
  change _ ≤ (∑ X ∈ S, cost X) / (S.card : ℝ)
  apply (le_div_iff₀ hS).mpr
  calc
    _ = ∑ _j ∈ J, mass * atom * weight * (S.card : ℝ) := by simp; ring
    _ ≤ ∑ j ∈ J, ∑ X ∈ b.rank j, cost X := sum_le_sum hRank
    _ = ∑ X ∈ S.filter (fun X => b.offset X ∈ J), cost X := by
      exact sum_fiberwise_eq_sum_filter S J b.offset cost
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun X hX _ => hNonneg X hX)

/-- A low rejection probability at the rounded short-branch trial rank
gives the power saving in the exponent required by X1. -/
theorem diffuse_power_of_trial_rank {s : Sequence} {K : ℕ → ℕ} {δ₀ : ℝ}
    (hK : Tendsto K atTop atTop) (hδ : 0 ≤ δ₀)
    (hReject : ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      b.reject (s.family i) ⌈b.P ^ (199/200 : ℝ)⌉₊ ≤ δ₀) :
    ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ (K i : ℝ) ^ (1/2 - 1/500 : ℝ) := by
  have hKT : Tendsto (fun i => (K i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK
  have hGap := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/2000 by norm_num)).comp hKT).eventually_ge_atTop 2
  filter_upwards [hReject, hGap, hK.eventually_ge_atTop 1] with i hReject hGap hKi
  let b := Split.pure (s.params i) (K i)
  let k : ℝ := K i
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (show 0 < K i by omega)
  let T : ℝ := b.P ^ (199/200 : ℝ)
  let l := ⌈T⌉₊
  have hT : T = k ^ (199/400 : ℝ) := by
    unfold T
    rw [show b.P = Real.sqrt k from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul hk.le]
    norm_num
  have hl : 1 ≤ l := by
    have hPos : 0 < T := hT.symm ▸ Real.rpow_pos_of_pos hk _
    exact Nat.ceil_pos.mpr hPos
  have hre : b.reject (s.family i) l ≤ δ₀ := hReject
  have hTransition : b.transition (s.family i) δ₀ ≤ l := by
    by_contra! h
    exact (not_lt_of_ge hre) ((transition_spec b (s.family i) hδ).2.2 l hl h)
  have hBase : (1 : ℝ) ≤ k ^ (199/400 : ℝ) :=
    Real.one_le_rpow (by dsimp [k]; exact_mod_cast hKi) (by norm_num)
  have hDouble : 2 * k ^ (199/400 : ℝ) ≤ k ^ (1/2 - 1/500 : ℝ) := calc
    _ ≤ k ^ (1/2000 : ℝ) * k ^ (199/400 : ℝ) :=
      mul_le_mul_of_nonneg_right hGap (Real.rpow_nonneg hk.le _)
    _ = _ := by rw [← Real.rpow_add hk]; congr 1; norm_num
  change (b.transition (s.family i) δ₀ : ℝ) ≤ _
  refine (show (b.transition (s.family i) δ₀ : ℝ) ≤ l by exact_mod_cast hTransition).trans ?_
  have hRound := (Nat.ceil_lt_add_one (show 0 ≤ T by rw [hT]; exact Real.rpow_nonneg hk.le _)).le
  have hUp : (l : ℝ) ≤ k ^ (199/400 : ℝ) + 1 := by simpa only [l, hT] using hRound
  exact hUp.trans ((by linarith only [hBase] : _ ≤ 2 * k ^ (199/400 : ℝ)).trans hDouble)

end Window
