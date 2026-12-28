module

public import Joined.Tree.RepartitionLevelCorrelation

@[expose] public section

open Finset Last.Lev WindowSlices
open scoped BigOperators

universe u v

namespace WindowTree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem product_repartition_basic_law {I : Finset α} {J : Finset β} {k l : ℕ}
    (D : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → Finset α → Finset β → ℝ)
    {X : Finset α} {Y : Finset β} (hx : X ∈ I.powersetCard k) (hy : Y ∈ J.powersetCard l) :
    repartitionProductPower I J k l 1 (fun U V => ∑ d ∈ D, f d U V) X Y =
      ∑ d ∈ D, repartitionProductPower I J k l 1 (f d) X Y := by
  rw [← fresh_product_repartition_transition I X J Y k l hx hy]
  simp_rw [← fresh_product_repartition_transition I X J Y k l hx hy,expect_sum_comm]

private theorem repartition_full_expansion {I : Finset α} {J : Finset β} {k l : ℕ}
    (hI : 2*k ≤ I.card) (hJ : 2*l ≤ J.card) (g : Finset α → Finset β → ℝ) (a : ℕ)
    {X : Finset α} {Y : Finset β} (hx : X ∈ I.powersetCard k) (hy : Y ∈ J.powersetCard l) :
    repartitionProductPower I J k l a g X Y =
      ∑ d ∈ range (k+1) ×ˢ range (l+1),
        (inclusionWeight I.card k (2*k) d.1 * inclusionWeight J.card l (2*l) d.2)^a *
          productLevel I J k l d.1 d.2 g X Y := by
  let D := range (k+1) ×ˢ range (l+1)
  let h (d : ℕ × ℕ) := productLevel I J k l d.1 d.2 g
  let t (d : ℕ × ℕ) := inclusionWeight I.card k (2*k) d.1 * inclusionWeight J.card l (2*l) d.2
  change _ = ∑ d ∈ D, (t d)^a * h d X Y
  rw [← repartition_product_power_iterate]
  induction a generalizing X Y with
  | zero => simpa only [Function.iterate_zero,id_eq,pow_zero,one_mul] using (productLevel_sum g hx hy).symm
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ = repartitionProductPower I J k l 1 (fun U V => ∑ d ∈ D, (t d)^a*h d U V) X Y := by
        rw [← fresh_product_repartition_transition I X J Y k l hx hy,
          ← fresh_product_repartition_transition I X J Y k l hx hy]
        refine expect_congr rfl fun P hp => expect_congr rfl fun Q hq =>
          expect_congr rfl fun U hu => expect_congr rfl fun V hv => ih ?_ ?_
        · exact powersetCard_mono (union_subset (mem_powersetCard.mp hx).1
            ((mem_powersetCard.mp hp).1.trans sdiff_subset)) hu
        · exact powersetCard_mono (union_subset (mem_powersetCard.mp hy).1
            ((mem_powersetCard.mp hq).1.trans sdiff_subset)) hv
      _ = ∑ d ∈ D, repartitionProductPower I J k l 1 (fun U V => (t d)^a*h d U V) X Y :=
        product_repartition_basic_law D _ hx hy
      _ = _ := by
        refine sum_congr rfl fun d _ => ?_
        have he := repartition_product_level_value hI hJ 1
          (productLevel_degree I J k l d.1 d.2 g) hx hy
        change repartitionProductPower I J k l 1 (h d) X Y = (t d)^1*h d X Y at he
        rw [← fresh_product_repartition_transition I X J Y k l hx hy] at he ⊢
        simp only [← mul_expect,he,pow_one,pow_succ,pow_zero,one_mul,mul_assoc]

/-- Correlation along the unrestricted product repartition path is the
sum of the correlations of equal bidegrees, with their exact weights. -/
theorem repartition_full_correlation {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {J : Finset β} {k l : ℕ}
    (hI : 2*k ≤ I.card) (hJ : 2*l ≤ J.card) (a : ℕ)
    (f g : Finset α → Finset β → ℝ) :
    (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, f X Y*repartitionProductPower I J k l a g X Y) =
      ∑ d ∈ range (k+1) ×ˢ range (l+1),
        (inclusionWeight I.card k (2*k) d.1 * inclusionWeight J.card l (2*l) d.2)^a *
        (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l,
          productLevel I J k l d.1 d.2 f X Y * productLevel I J k l d.1 d.2 g X Y) := by
  let D := range (k+1) ×ˢ range (l+1)
  let F (d : ℕ × ℕ) := productLevel I J k l d.1 d.2 f
  let G (d : ℕ × ℕ) := productLevel I J k l d.1 d.2 g
  let t (d : ℕ × ℕ) := (inclusionWeight I.card k (2*k) d.1 * inclusionWeight J.card l (2*l) d.2)^a
  change _ = ∑ d ∈ D, t d*(𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, F d X Y*G d X Y)
  calc
    _ = 𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l,
        ∑ d ∈ D, t d * (∑ e ∈ D, F e X Y * G d X Y) := by
      refine expect_congr rfl fun X hx => expect_congr rfl fun Y hy => ?_
      rw [repartition_full_expansion hI hJ g a hx hy,← productLevel_sum f hx hy]
      change (∑ e ∈ D, F e X Y)*(∑ d ∈ D, t d*G d X Y) = _
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_mul,mul_sum]
      exact sum_congr rfl fun e _ => by ring
    _ = _ := by
      simp only [expect_sum_comm,← mul_expect]
      refine sum_congr rfl fun d hd => congrArg (t d * ·) ?_
      rw [sum_eq_single d]
      · intro e _ hed
        exact sectional_expect_mul_zero hed
          (productLevel_degree I J k l e.1 e.2 f) (productLevel_degree I J k l d.1 d.2 g)
      · exact fun h => (h hd).elim

end WindowTree
