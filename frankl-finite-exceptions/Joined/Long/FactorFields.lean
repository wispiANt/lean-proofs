module

public import Joined.ChainFirstStopTransition
public import Joined.PairRoundingExperiment
public import Joined.RoundingFieldBoxGeometry
public import Joined.RoundingFields
public import Joined.RoundingPartGeometry

@[expose] public section

/-! Fields with external factors, on any split (§33.5). -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

/-- The hidden slices of a field are nonempty and leave an unobserved margin of order `K`
inside and of order `g` outside, for every observation in the rectangle of radius `R`. -/
def FieldRoom {a : Parameters} (b : Split a) (F : HiddenField a) (κ R : ℝ) : Prop :=
  ∀ X : Row a.n,
    |(prefixCount b.m X : ℝ) - b.K| ≤ R →
    |((X.card - prefixCount b.m X : ℕ) : ℝ) - b.g| ≤ R →
    (F.conditionalRows b X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
      (κ * (b.K : ℝ) ≤ (F.insideSize : ℝ) - prefixCount b.m X ∧
        κ * (b.g : ℝ) ≤ (F.outsideSize : ℝ) - (X.card - prefixCount b.m X : ℕ))
      (κ * (b.K : ℝ) ≤ (b.m : ℝ) - prefixCount b.m X - F.insideSize ∧
        κ * (b.g : ℝ) ≤ (b.N : ℝ) - (X.card - prefixCount b.m X : ℕ) - F.outsideSize) F.mode

/-- The offset of an observed row. -/
def rowOffset {a : Parameters} (b : Split a) (X : Row a.n) : ℤ := (prefixCount b.m X : ℤ) - b.K

theorem row_offset_chain {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (o : ChainOrders b)
    {i : ℤ} (h0 : 0 ≤ (b.K : ℤ) + i) (h1 : (b.K : ℤ) + i ≤ b.m) :
    rowOffset b ((chainOfOrders o).row i) = i := by
  unfold rowOffset
  rw [chain_row_as_rank_pair hm, (rounding_rank_pair_cardinalities b hm _ _).1,
    show (orderedPrefix o.1 ((b.K : ℤ)+i).toNat).card = _ from
      prefix_permutation_card o.1 (by omega)]
  omega

/-- Finitely many groups of hidden fields. Group `ν` is multiplied by a function `factor ν`
of the normalized score and of the offset of the observed row. `slope` and `base` describe the group at
offset zero. -/
structure FactorFields (a : Parameters) where
  groups : ℕ
  weight : Fin groups → ℝ
  factor : Fin groups → ℝ → ℤ → ℝ
  count : Fin groups → ℕ
  field : (ν : Fin groups) → Fin (count ν) → HiddenField a
  slope : Fin groups → ℝ
  base : Fin groups → ℝ
  constant : ℝ

namespace FactorFields
variable {a : Parameters} (F : FactorFields a) (b : Split a)

noncomputable def group (ν : Fin F.groups) (X : Row a.n) : ℝ := ∑ j, (F.field ν j).value b X

noncomputable def value (c : Fin a.n → ℝ) (P : ℝ) (X : Row a.n) : ℝ :=
  F.constant + ∑ ν, F.weight ν * (F.factor ν (score c X / P) (rowOffset b X) * F.group b ν X)

/-- Uniform bounds. The factors are bounded, Lipschitz in the score and in the offset over `R`,
the tests are centred, and every group satisfies the
complexity bounds of 24.4. -/
structure Good (C κ S R : ℝ) : Prop where
  weight_nonneg : ∀ ν, 0 ≤ F.weight ν
  weight_sum : ∑ ν, F.weight ν ≤ C
  factor_le : ∀ ν x i, |F.factor ν x i| ≤ C
  factor_lip : ∀ ν x y i, |F.factor ν x i - F.factor ν y i| ≤ C * |x - y|
  factor_shift : ∀ ν x i, |F.factor ν x (i-1) - F.factor ν x i| ≤ C / R
  center_zero : ∀ ν j, (F.field ν j).center = 0
  slope_le : ∀ ν, |F.slope ν| ≤ C
  count_le : ∀ ν, (F.count ν : ℝ) ≤ C * R
  deviation_le : ∀ ν, ∑ j, (F.field ν j).deviation b ≤ C * S
  test_le : ∀ ν j X, |(F.field ν j).test X| ≤ 1
  room : ∀ ν j, FieldRoom b (F.field ν j) κ R

/-- Mean square distance of group `ν` at offset zero from its constant plus `slope ν` times
the central score. -/
noncomputable def centralError (c : Fin a.n → ℝ) (ν : Fin F.groups) : ℝ :=
  𝔼 o : ChainOrders b, (F.group b ν ((chainOfOrders o).row 0) - F.base ν -
    F.slope ν * score c ((chainOfOrders o).row 0))^2

end FactorFields

theorem hidden_value_le {a : Parameters} (b : Split a) (F : HiddenField a)
    (hF : ∀ X, |F.test X| ≤ 1) (X : Row a.n) : |F.value b X| ≤ 1 := by
  unfold HiddenField.value expectation
  rw [abs_div, Nat.abs_cast]
  refine div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine (sum_le_sum fun x _ => hF x).trans (by simp)

theorem group_le {a : Parameters} {F : FactorFields a} {b : Split a} {C κ S R : ℝ}
    (h : F.Good b C κ S R) (ν : Fin F.groups) (X : Row a.n) : |F.group b ν X| ≤ C * R := by
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
    hidden_value_le b _ (h.test_le ν j) X)).trans ?_
  simpa using h.count_le ν

/-- Sizes in one rectangle of radius `W`. -/
structure BoxRoom {a : Parameters} (b : Split a) (W : ℕ) (R κ c₁ : ℝ) : Prop where
  m_le : b.m ≤ a.n
  K_pos : 0 < b.K
  g_pos : 0 < b.g
  gap : c₁ * (b.K : ℝ) ≤ b.g
  W_le : (W : ℝ) ≤ R
  inner : 2 * W + 2 ≤ b.K ∧ 2 * W + 2 ≤ b.g
  inside : 2 * (b.K + W) ≤ b.m
  outside : 2 * (b.g + W) ≤ b.N
  margin : 2 ≤ κ * (b.K : ℝ) ∧ 2 ≤ κ * (b.g : ℝ)

/-- A sequence of splits with private cutoffs. The populations may be the free labels of a
design, so only sizes are prescribed. -/
structure CutoffExperiment where
  a : ℕ → Parameters
  b : (i : ℕ) → Split (a i)
  M : ℕ → ℕ
  L : ℕ → ℤ
  tests : (i : ℕ) → PrivateRankTests (b i) (M i) (L i)
  coeff : (i : ℕ) → Fin (a i).n → ℝ

structure CutoffExperiment.Valid (D : CutoffExperiment) (c₁ : ℝ) : Prop where
  central : Tendsto (fun i => ((D.b i).K : ℝ)) atTop atTop
  size : ∀ᶠ i in atTop, (D.b i).m ≤ (D.a i).n ∧ c₁ * ((D.b i).K : ℝ) ≤ (D.b i).g ∧
    9 * (D.b i).K ≤ (D.b i).m ∧ 9 * (D.b i).g ≤ (D.b i).N
  rate : ∀ᶠ i in atTop, ((D.a i).r : ℝ) * ((D.b i).K / (D.b i).m) ∈ Set.Icc (1/2 : ℝ) 2 ∧
    ((D.a i).r : ℝ) * ((D.b i).g / (D.b i).N) ∈ Set.Icc (1/2 : ℝ) 2
  valid : ∀ᶠ i in atTop, (D.tests i).Valid
  centered : ∀ᶠ i in atTop, CenteredOnParts (D.b i) (D.coeff i)

end WindowLong
