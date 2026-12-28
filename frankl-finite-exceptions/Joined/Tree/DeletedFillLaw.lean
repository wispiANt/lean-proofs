module

public import Joined.Tree.DeletedCoupledMarginal
public import Joined.Tree.DeletedShiftTransport

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

/-- The filled-row coupling selects the retained count from the
original population, then chooses nested retained samples and an
independent deleted sample of the required size. -/
noncomputable def deletedFillAverage {α : Type*} [DecidableEq α] (A D : Finset α) (k : ℕ) :
    (Finset α × Finset α → ℝ) →ₗ[ℝ] ℝ where
  toFun f :=
    letI : CharZero ℝ := Last.Lev.averagingCharZero
    𝔼 X ∈ (A∪D).powersetCard k, 𝔼 Y ∈ A.powersetCard k, 𝔼 U ∈ Y.powersetCard (X∩A).card,
      𝔼 V ∈ D.powersetCard (k-(X∩A).card), f (U∪V,Y)
  map_add' f g := by simp only [Pi.add_apply,expect_add_distrib]
  map_smul' r f := by simp only [Pi.smul_apply,smul_eq_mul,← mul_expect,RingHom.id_apply]

theorem deleted_fill_average_nonneg {α : Type*} [DecidableEq α] (A D : Finset α) (k : ℕ)
    (f : Finset α × Finset α → ℝ)
    (hf : ∀ X ∈ (A∪D).powersetCard k, ∀ Y ∈ A.powersetCard k,
      ∀ U ∈ Y.powersetCard (X∩A).card, ∀ V ∈ D.powersetCard (k-(X∩A).card), 0 ≤ f (U∪V,Y)) :
    0 ≤ deletedFillAverage A D k f := by
  exact expect_nonneg fun X hX => expect_nonneg fun Y hY => expect_nonneg fun U hU =>
    expect_nonneg fun V hV => hf X hX Y hY U hU V hV

/-- The first coordinate of the fill coupling has the original
central row law. -/
theorem deleted_fill_original {α : Type*} [DecidableEq α] (A D : Finset α)
    (hAD : Disjoint A D) (k : ℕ) (hk : k ≤ A.card) (f : Finset α → ℝ) :
    deletedFillAverage A D k (fun P => f P.1) = 𝔼 X ∈ (A∪D).powersetCard k, f X := by
  exact deleted_filled_original_marginal A D hAD k hk f

/-- The second coordinate of the fill coupling has the reduced
central row law, with the same rank. -/
theorem deleted_fill_reduced {α : Type*} [DecidableEq α] (A D : Finset α)
    (hAD : Disjoint A D) (k : ℕ) (hk : k ≤ A.card) (f : Finset α → ℝ) :
    deletedFillAverage A D k (fun P => f P.2) = 𝔼 Y ∈ A.powersetCard k, f Y := by
  let S := (A∪D).powersetCard k
  let T := A.powersetCard k
  have hS : S.Nonempty := powersetCard_nonempty.mpr (hk.trans (card_le_card subset_union_left))
  change (𝔼 X ∈ S, 𝔼 Y ∈ T, 𝔼 U ∈ Y.powersetCard (X∩A).card,
    𝔼 V ∈ D.powersetCard (k-(X∩A).card), f Y) = 𝔼 Y ∈ T, f Y
  rw [← expect_const hS (𝔼 Y ∈ T, f Y)]
  refine expect_congr rfl fun X hX => expect_congr rfl fun Y hY => ?_
  have hx := deleted_count_parts A D X hAD k hX
  have hU : (Y.powersetCard (X∩A).card).Nonempty := powersetCard_nonempty.mpr
    ((mem_powersetCard.mp hY).2.symm ▸ hx.1)
  have hV : (D.powersetCard (k-(X∩A).card)).Nonempty := powersetCard_nonempty.mpr hx.2.2
  rw [expect_const hV,expect_const hU]

/-- The conditional original score on the filled row. Singleton and
empty deleted sets are included, and the actual surviving-population
factor remains visible. -/
theorem deleted_fill_linear_regression {α : Type*} [DecidableEq α] (A D : Finset α)
    (hAD : Disjoint A D) (k : ℕ) (hk : 0 < k) (hkA : k ≤ A.card)
    (c : α → ℝ) (hc : (∑ x ∈ A, c x)+(∑ x ∈ D, c x) = 0) (f : Finset α → ℝ) :
    deletedFillAverage A D k (fun P => f P.2*(∑ x ∈ P.1, c x)) =
      𝔼 Y ∈ A.powersetCard k, f Y *
        (((A.card : ℝ)/(A.card+D.card))*(∑ x ∈ Y, (c x-(∑ y ∈ A, c y)/(A.card : ℝ)))) := by
  let S := (A∪D).powersetCard k
  let j (X : Finset α) := (X∩A).card
  have hkS : k ≤ (A∪D).card := hkA.trans (card_le_card subset_union_left)
  have hS : S.Nonempty := powersetCard_nonempty.mpr hkS
  have hj : ∀ X ∈ S, j X ≤ k := fun X hX => (deleted_count_parts A D X hAD k hX).1
  have ht : ∀ X ∈ S, k-j X ≤ D.card := fun X hX => (deleted_count_parts A D X hAD k hX).2.2
  have hjmean : (𝔼 X ∈ S, (j X : ℝ)) = (k : ℝ)*A.card/(A.card+D.card) :=
    deleted_retained_count_mean A D hAD k hkS
  have htmean : (𝔼 X ∈ S, ((k-j X : ℕ) : ℝ)) = (k : ℝ)*D.card/(A.card+D.card) := by
    rw [expect_congr rfl (fun X hX => Nat.cast_sub (hj X hX)),expect_sub_distrib,expect_const hS,hjmean]
    have hpos : (0 : ℝ) < A.card := by exact_mod_cast (hk.trans_le hkA)
    field_simp
    ring
  change (𝔼 X ∈ S, 𝔼 Y ∈ A.powersetCard k, 𝔼 U ∈ Y.powersetCard (j X),
    𝔼 V ∈ D.powersetCard (k-j X), f Y*(∑ x ∈ U∪V, c x)) = _
  rw [expect_comm]
  refine expect_congr rfl fun Y hY => ?_
  simp only [← mul_expect]
  rw [deleted_linear_score_regression A D Y (hAD.mono_left (mem_powersetCard.mp hY).1) k hk hkA
    (mem_powersetCard.mp hY).2 S j (fun X => k-j X) hj ht hjmean htmean c hc]

end WindowTree
