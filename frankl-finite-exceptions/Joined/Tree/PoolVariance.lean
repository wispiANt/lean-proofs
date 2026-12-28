module

public import Joined.Tree.PoolProjection

@[expose] public section

open Finset Last.Lev
open scoped BigOperators

namespace WindowTree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def positiveLevels (k l : ℕ) : Finset (ℕ × ℕ) :=
  (range (k + 1) ×ˢ range (l + 1)).erase (0, 0)

noncomputable def productMean (I : Finset α) (J : Finset β) (k l : ℕ)
    (f : Finset α → Finset β → ℝ) : ℝ := by
  letI : CharZero ℝ := averagingCharZero
  exact 𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, f X Y

noncomputable def lowPositiveEnergy (I : Finset α) (J : Finset β) (k l cut : ℕ)
    (f : Finset α → Finset β → ℝ) : ℝ :=
  ∑ u ∈ (positiveLevels k l).filter (fun u => u.1 + u.2 ≤ cut),
    poolSquareMean I J k l (productLevel I J k l u.1 u.2 f)

/-- Pool variance is bounded by low positive degree energy times 1/b
and the full centred energy times 1/b^(cut+1). The constant term is
removed by the mean of the actual slice test. -/
theorem pool_variance_from_lowEnergy (I : Finset α) (J : Finset β) (b k l cut : ℕ)
    (hb : 0 < b) (hm : b*k ≤ I.card) (hn : b*l ≤ J.card)
    (f : Finset α → Finset β → ℝ) :
    poolSquareMean I J (b*k) (b*l)
      (fun U V => includeBoth k l f U V - productMean I J k l f) ≤
      lowPositiveEnergy I J k l cut f / b +
        poolSquareMean I J k l (fun X Y => f X Y - productMean I J k l f) / (b : ℝ)^(cut+1) := by
  let D := positiveLevels k l
  let g (u : ℕ × ℕ) := productLevel I J k l u.1 u.2 f
  let μ := productMean I J k l f
  have hk : k ≤ b*k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ b by omega)
  have hl : l ≤ b*l := by simpa using Nat.mul_le_mul_right l (show 1 ≤ b by omega)
  have hdeg (u : ℕ × ℕ) (_ : u ∈ D) : sectionalDegree I J k l u.1 u.2 (g u) :=
    productLevel_degree I J k l u.1 u.2 f
  have hpos (u : ℕ × ℕ) (hu : u ∈ D) : 0 < u.1 + u.2 := by
    have hn := (mem_erase.mp hu).1
    by_contra! h
    exact hn (Prod.ext (by omega) (by omega))
  have hcenter (X : Finset α) (hX : X ∈ I.powersetCard k)
      (Y : Finset β) (hY : Y ∈ J.powersetCard l) :
      (∑ u ∈ D, g u X Y) = f X Y - μ := productLevel_sum_positive f hX hY
  have hincl (U : Finset α) (hU : U ∈ I.powersetCard (b*k))
      (V : Finset β) (hV : V ∈ J.powersetCard (b*l)) :
      includeBoth k l (fun X Y => ∑ u ∈ D, g u X Y) U V = includeBoth k l f U V - μ := by
    have hsU := powersetCard_mono (mem_powersetCard.mp hU).1 (n := k)
    have hsV := powersetCard_mono (mem_powersetCard.mp hV).1 (n := l)
    have hneU : (U.powersetCard k).Nonempty :=
      powersetCard_nonempty.mpr (hk.trans_eq (mem_powersetCard.mp hU).2.symm)
    have hneV : (V.powersetCard l).Nonempty :=
      powersetCard_nonempty.mpr (hl.trans_eq (mem_powersetCard.mp hV).2.symm)
    simp only [includeBoth, WindowSlices.inclusionMean, realExpect]
    calc
      _ = 𝔼 Y ∈ V.powersetCard l, 𝔼 X ∈ U.powersetCard k, (f X Y - μ) :=
        expect_congr rfl fun Y hY => expect_congr rfl fun X hX => hcenter X (hsU hX) Y (hsV hY)
      _ = _ := by
        simp only [expect_sub_distrib, expect_const hneU, expect_const hneV]
  have h1 : poolSquareMean I J (b*k) (b*l) (includeBoth k l (fun X Y => ∑ u ∈ D, g u X Y)) =
      poolSquareMean I J (b*k) (b*l) (fun U V => includeBoth k l f U V - μ) := by
    exact expect_congr rfl fun U hU => expect_congr rfl fun V hV =>
      congrArg (fun t : ℝ => t^2) (hincl U hU V hV)
  have h2 : (∑ u ∈ D, poolSquareMean I J k l (g u)) =
      poolSquareMean I J k l (fun X Y => f X Y - μ) := by
    rw [← bidegree_square_sum _ _ _ _ _ _ hdeg]
    exact expect_congr rfl fun X hX => expect_congr rfl fun Y hY =>
      congrArg (fun t : ℝ => t^2) (hcenter X hX Y hY)
  have h := pool_inclusion_low_high (cut := cut) hb hm hn D g hpos hdeg
  rw [h1, h2] at h
  exact h

omit [DecidableEq α] [DecidableEq β] in
/-- The variance of a Boolean test under the uniform product law is
bounded by its mean, including empty slices under finite-sum conventions. -/
theorem indicator_centred_square_le_mean (I : Finset α) (J : Finset β) (k l : ℕ)
    (E : Finset α → Finset β → Prop) [DecidableRel E]
    (hk : k ≤ I.card) (hl : l ≤ J.card) :
    let f (X : Finset α) (Y : Finset β) := if E X Y then (1 : ℝ) else 0
    let μ := productMean I J k l f
    poolSquareMean I J k l (fun X Y => f X Y - μ) ≤ μ := by
  intro f μ
  have hneI : (I.powersetCard k).Nonempty := powersetCard_nonempty.mpr hk
  have hneJ : (J.powersetCard l).Nonempty := powersetCard_nonempty.mpr hl
  have hpoint (X Y) : (f X Y - μ)^2 = f X Y - (2 * μ) * f X Y + μ^2 := by
    by_cases h : E X Y <;> simp [f, h]; ring
  unfold poolSquareMean
  simp_rw [hpoint, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    expect_const hneI, expect_const hneJ]
  change μ - (2 * μ) * μ + μ^2 ≤ μ
  nlinarith [sq_nonneg μ]

end WindowTree
