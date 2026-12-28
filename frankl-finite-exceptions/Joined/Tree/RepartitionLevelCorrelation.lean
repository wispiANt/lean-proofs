module

public import Joined.Tree.PoolVariance
public import Joined.Tree.RepartitionProductIterate

@[expose] public section

universe u v

open Finset Last.Lev WindowSlices
open scoped BigOperators

namespace WindowTree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem repartition_product_one_level {I : Finset α} {J : Finset β}
    {k l i j : ℕ} (hI : 2*k ≤ I.card) (hJ : 2*l ≤ J.card)
    {f : Finset α → Finset β → ℝ} (hf : sectionalDegree I J k l i j f)
    {X : Finset α} {Y : Finset β} (hx : X ∈ I.powersetCard k) (hy : Y ∈ J.powersetCard l) :
    repartitionProductPower I J k l 1 f X Y =
      (inclusionWeight I.card k (2*k) i * inclusionWeight J.card l (2*l) j) * f X Y := by
  change repartitionStep I k (fun Z => repartitionStep J l (f Z) Y) X = _
  have hfit (A : Finset α) (ha : A ∈ (I.powersetCard (2*k)).filter (fun A => X ⊆ A))
      (Z : Finset α) (hz : Z ∈ A.powersetCard k) : Z ∈ I.powersetCard k :=
    powersetCard_mono (mem_powersetCard.mp (mem_filter.mp ha).1).1 hz
  let t := inclusionWeight J.card l (2*l) j
  calc
    _ = repartitionStep I k (fun Z => t*f Z Y) X := by
      unfold repartitionStep inclusionAdjoint inclusionMean
      exact expect_congr rfl fun A ha => expect_congr rfl fun Z hz =>
        repartition_step_level_value hJ (hf.2 Z (hfit A ha Z hz)) hy
    _ = t*repartitionStep I k (fun Z => f Z Y) X := by
      change (𝔼 A ∈ (I.powersetCard (2*k)).filter (fun A => X ⊆ A),
        𝔼 Z ∈ A.powersetCard k, t*f Z Y) =
        t*(𝔼 A ∈ (I.powersetCard (2*k)).filter (fun A => X ⊆ A), 𝔼 Z ∈ A.powersetCard k, f Z Y)
      simp only [← mul_expect]
    _ = _ := by rw [repartition_step_level_value hI (hf.1 Y hy) hx]; dsimp [t,inclusionWeight]; ring

private theorem repartition_product_one_congr {I : Finset α} {J : Finset β}
    {k l : ℕ} {f g : Finset α → Finset β → ℝ}
    (he : ∀ X ∈ I.powersetCard k, ∀ Y ∈ J.powersetCard l, f X Y = g X Y)
    {X : Finset α} {Y : Finset β} (hx : X ∈ I.powersetCard k) (hy : Y ∈ J.powersetCard l) :
    repartitionProductPower I J k l 1 f X Y = repartitionProductPower I J k l 1 g X Y := by
  rw [← fresh_product_repartition_transition I X J Y k l hx hy,
    ← fresh_product_repartition_transition I X J Y k l hx hy]
  refine expect_congr rfl fun P hp => expect_congr rfl fun Q hq =>
    expect_congr rfl fun U hu => expect_congr rfl fun V hv => he U ?_ V ?_
  · exact powersetCard_mono (union_subset (mem_powersetCard.mp hx).1
      ((mem_powersetCard.mp hp).1.trans sdiff_subset)) hu
  · exact powersetCard_mono (union_subset (mem_powersetCard.mp hy).1
      ((mem_powersetCard.mp hq).1.trans sdiff_subset)) hv

private theorem repartition_product_one_smul {I : Finset α} {J : Finset β}
    {k l : ℕ} (c : ℝ) (f : Finset α → Finset β → ℝ) (X : Finset α) (Y : Finset β)
    (hx : X ∈ I.powersetCard k) (hy : Y ∈ J.powersetCard l) :
    repartitionProductPower I J k l 1 (fun U V => c*f U V) X Y =
      c*repartitionProductPower I J k l 1 f X Y := by
  rw [← fresh_product_repartition_transition I X J Y k l hx hy,
    ← fresh_product_repartition_transition I X J Y k l hx hy]
  simp only [← mul_expect]

/-- The exact multiplier of the full product transition, at every
number of repartition stages, on a given bidegree. -/
theorem repartition_product_level_value {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β}
    {k l i j : ℕ} (hI : 2*k ≤ I.card) (hJ : 2*l ≤ J.card) (a : ℕ)
    {f : Finset α → Finset β → ℝ} (hf : sectionalDegree I J k l i j f)
    {X : Finset α} {Y : Finset β} (hx : X ∈ I.powersetCard k) (hy : Y ∈ J.powersetCard l) :
    repartitionProductPower I J k l a f X Y =
      (inclusionWeight I.card k (2*k) i * inclusionWeight J.card l (2*l) j)^a * f X Y := by
  rw [← repartition_product_power_iterate]
  let t := inclusionWeight I.card k (2*k) i * inclusionWeight J.card l (2*l) j
  change _ = t^a*f X Y
  induction a generalizing X Y with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ = repartitionProductPower I J k l 1 (fun U V => t^a*f U V) X Y :=
        repartition_product_one_congr (fun U hu V hv => ih hu hv) hx hy
      _ = t^a * repartitionProductPower I J k l 1 f X Y :=
        repartition_product_one_smul (t^a) f X Y hx hy
      _ = _ := by rw [repartition_product_one_level hI hJ hf hx hy,pow_succ]; dsimp [t]; ring

end WindowTree
