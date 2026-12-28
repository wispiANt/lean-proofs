module

public import Joined.Tree.RepartitionSpectrum

@[expose] public section

universe u v w

open Finset WindowSlices
open scoped BigOperators

namespace WindowTree

variable {α : Type u} [decAlpha : DecidableEq α] {β : Type v} [decBeta : DecidableEq β]

private theorem level_of_restriction {I : Finset α} {k i : ℕ} {f : Finset α → ℝ}
    (h : Last.Lev.res I k f ∈ Last.Lev.L I k i) : Last.Level I k i f := by
  obtain ⟨⟨w, hw⟩, ho⟩ := Last.Lev.mem_level h
  refine ⟨⟨w, fun X hx => (Last.Lev.ext_res f hx).symm.trans (hw X hx)⟩, ?_⟩
  intro J hJ hi
  refine (sum_congr rfl ?_).trans (ho J hJ hi)
  intro X hx
  exact (Last.Lev.ext_res f (mem_filter.mp hx).1).symm

private theorem degree_expect {γ : Type w} (S : Finset γ) (F : γ → Finset α → ℝ)
    {I : Finset α} {k i : ℕ} (hF : ∀ j ∈ S, Last.Level I k i (F j)) :
    Last.Level I k i (fun X => Last.Lev.realExpect S (fun j => F j X)) := by
  apply level_of_restriction
  rw [show (fun X => Last.Lev.realExpect S (fun j => F j X)) =
      (S.card : ℝ)⁻¹ • ∑ j ∈ S, F j by
    funext X
    change (𝔼 j ∈ S, F j X) = _
    rw [Finset.expect_eq_sum_div_card, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_inv_mul]]
  rw [map_smul, map_sum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => Last.Lev.level_mem (hF j hj))

private theorem average_repartitions_preserve_outer {I : Finset α} {J : Finset β}
    {k l i : ℕ} (a : ℕ) (F : Finset α → Finset β → ℝ)
    (hF : ∀ Y, Last.Level I k i (fun X => F X Y)) (Y : Finset β) :
    Last.Level I k i (fun X => ((repartitionStep J l)^[a] (F X)) Y) := by
  induction a generalizing Y with
  | zero => exact hF Y
  | succ a ih =>
    simp only [Function.iterate_succ_apply', repartitionStep, inclusionAdjoint]
    exact degree_expect _ _ (fun Z _ => degree_expect _ _ (fun W _ => ih W))

/-- Repartition independently on two parts. The two coordinate powers
act on functions of a pair of rows. -/
noncomputable def repartitionProductPower (I : Finset α) (J : Finset β) (k l a : ℕ)
    (F : Finset α → Finset β → ℝ) (X : Finset α) (Y : Finset β) : ℝ :=
  ((repartitionStep I k)^[a] (fun X' => ((repartitionStep J l)^[a] (F X')) Y)) X

/-- On a bidegree (i,j), the product repartition contracts the squared
L² norm by at most 2^(-2a(i+j)). In particular a positive degree-one
part has L² factor at most 2^(-a), and higher degrees at most 4^(-a). -/
theorem repartition_product_iterate_squared {I : Finset α} {J : Finset β} {k l i j : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hI : 2*k ≤ I.card) (hJ : 2*l ≤ J.card)
    (a : ℕ) (F : Finset α → Finset β → ℝ)
    (hF₁ : ∀ Y, Last.Level I k i (fun X => F X Y))
    (hF₂ : ∀ X, Last.Level J l j (F X)) :
    (𝔼 Y ∈ J.powersetCard l, 𝔼 X ∈ I.powersetCard k,
       (repartitionProductPower I J k l a F X Y)^2) ≤
      ((1/2 : ℝ)^(i+j))^(2*a) *
        (𝔼 Y ∈ J.powersetCard l, 𝔼 X ∈ I.powersetCard k, (F X Y)^2) := by
  let G (X : Finset α) (Y : Finset β) := ((repartitionStep J l)^[a] (F X)) Y
  have h₁ (Y : Finset β) :
      (𝔼 X ∈ I.powersetCard k, (repartitionProductPower I J k l a F X Y)^2) ≤
        ((1/2 : ℝ)^i)^(2*a) * (𝔼 X ∈ I.powersetCard k, (G X Y)^2) :=
    repartition_iterate_squared hk hI a (average_repartitions_preserve_outer a F hF₁ Y)
  have h₂ (X : Finset α) :
      (𝔼 Y ∈ J.powersetCard l, (G X Y)^2) ≤
        ((1/2 : ℝ)^j)^(2*a) * (𝔼 Y ∈ J.powersetCard l, (F X Y)^2) :=
    repartition_iterate_squared hl hJ a (hF₂ X)
  calc
    _ ≤ 𝔼 Y ∈ J.powersetCard l,
        ((1/2 : ℝ)^i)^(2*a) * (𝔼 X ∈ I.powersetCard k, (G X Y)^2) :=
      expect_le_expect fun Y _ => h₁ Y
    _ = ((1/2 : ℝ)^i)^(2*a) * (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, (G X Y)^2) := by
      rw [← mul_expect, expect_comm]
    _ ≤ ((1/2 : ℝ)^i)^(2*a) * (𝔼 X ∈ I.powersetCard k,
        ((1/2 : ℝ)^j)^(2*a) * (𝔼 Y ∈ J.powersetCard l, (F X Y)^2)) :=
      mul_le_mul_of_nonneg_left (expect_le_expect fun X _ => h₂ X) (by positivity)
    _ = _ := by rw [← mul_expect, ← mul_assoc, ← mul_pow, ← pow_add, expect_comm]

end WindowTree
