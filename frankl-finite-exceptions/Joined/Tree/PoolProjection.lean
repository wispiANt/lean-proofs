module

public import Joined.Tree.PoolDegreeEnergy

@[expose] public section

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowTree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

noncomputable def labelProjection (I : Finset α) (k i : ℕ) (f : Finset α → ℝ) :
    Finset α → ℝ := ext I k (pr I k i (res I k f))

private theorem labelProjection_level (I : Finset α) (k i : ℕ) (f : Finset α → ℝ) :
    Last.Level I k i (labelProjection I k i f) :=
  mem_level (pr_mem _)

private theorem labelProjection_sum {I : Finset α} {k : ℕ}
    (f : Finset α → ℝ) {X : Finset α} (hX : X ∈ I.powersetCard k) :
    (∑ i ∈ range (k + 1), labelProjection I k i f X) = f X := by
  have h := congrArg (fun z : E I k => ext I k z X) (pr_sum (res I k f))
  simpa [labelProjection, map_sum, Finset.sum_apply, ext_res f hX] using h

private theorem labelProjection_matrix (I : Finset α) (k i : ℕ) (f : Finset α → ℝ) (X : Finset α) :
    labelProjection I k i f X =
      ∑ Z : I.powersetCard k, f Z.val *
        ext I k (pr I k i (EuclideanSpace.basisFun (I.powersetCard k) ℝ Z)) X := by
  classical
  let B := EuclideanSpace.basisFun (I.powersetCard k) ℝ
  have h : (∑ Z : I.powersetCard k, f Z.val • B Z) = res I k f := by
    simpa only [B, EuclideanSpace.basisFun_repr, res_apply] using B.sum_repr (res I k f)
  unfold labelProjection
  rw [← h, map_sum, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun Z _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]

private theorem project_left_preserves_right
    {I : Finset α} {J : Finset β} {k l i j : ℕ} {g : Finset α → Finset β → ℝ}
    (h : ∀ X ∈ I.powersetCard k, Last.Level J l j (g X)) (X : Finset α) :
    Last.Level J l j (fun Y => labelProjection I k i (fun Z => g Z Y) X) := by
  classical
  apply level_of_res
  let C (Z : I.powersetCard k) :=
    ext I k (pr I k i (EuclideanSpace.basisFun (I.powersetCard k) ℝ Z)) X
  have he : res J l (fun Y => labelProjection I k i (fun Z => g Z Y) X) =
      ∑ Z : I.powersetCard k, C Z • res J l (g Z.val) := by
    ext Y
    rw [res_apply, labelProjection_matrix, WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_congr rfl fun Z _ => ?_
    simp [C, PiLp.smul_apply, mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun Z _ => Submodule.smul_mem _ _ (level_mem (h Z.val Z.property))

/-- Projection to a prescribed bidegree, by projecting the two sections. -/
noncomputable def productLevel (I : Finset α) (J : Finset β) (k l i j : ℕ)
    (f : Finset α → Finset β → ℝ) (X : Finset α) (Y : Finset β) : ℝ :=
  labelProjection I k i (fun Z => labelProjection J l j (f Z) Y) X

theorem productLevel_degree (I : Finset α) (J : Finset β) (k l i j : ℕ)
    (f : Finset α → Finset β → ℝ) :
    sectionalDegree I J k l i j (productLevel I J k l i j f) :=
  ⟨fun Y _ => labelProjection_level I k i (fun Z => labelProjection J l j (f Z) Y),
    fun X _ => project_left_preserves_right
      (fun Z _ => labelProjection_level J l j (f Z)) X⟩

theorem productLevel_sum {I : Finset α} {J : Finset β} {k l : ℕ}
    (f : Finset α → Finset β → ℝ) {X : Finset α} {Y : Finset β}
    (hX : X ∈ I.powersetCard k) (hY : Y ∈ J.powersetCard l) :
    (∑ uv ∈ range (k + 1) ×ˢ range (l + 1), productLevel I J k l uv.1 uv.2 f X Y) = f X Y := by
  rw [sum_product, sum_comm]
  calc
    _ = ∑ j ∈ range (l + 1), labelProjection J l j (f X) Y :=
      sum_congr rfl fun j _ => labelProjection_sum (fun Z => labelProjection J l j (f Z) Y) hX
    _ = _ := labelProjection_sum (f X) hY

private theorem level_zero_constant {I : Finset α} {k : ℕ} {f : Finset α → ℝ}
    (hf : Last.Level I k 0 f) : ∃ c : ℝ, ∀ X ∈ I.powersetCard k, f X = c := by
  obtain ⟨⟨w, hw⟩, _⟩ := hf
  refine ⟨w ∅, fun X hX => ?_⟩
  have hs : I.powerset.filter (fun Z => Z.card ≤ 0) = {∅} := by ext Z; simp; rintro rfl; simp
  rw [hw X hX, hs]
  simp

private theorem level_nonzero_mean {I : Finset α} {k j : ℕ} {f : Finset α → ℝ}
    (hj : 0 < j) (hf : Last.Level I k j f) :
    (𝔼 X ∈ I.powersetCard k, f X) = 0 := by
  have h := hf.2 ∅ (empty_subset _) (by simpa using hj)
  simp [expect_eq_sum_div_card, show (∑ X ∈ I.powersetCard k, f X) = 0 by simpa using h]

theorem sectional_nonzero_mean {I : Finset α} {J : Finset β} {k l i j : ℕ}
    (hij : 0 < i + j) {f : Finset α → Finset β → ℝ} (hf : sectionalDegree I J k l i j f) :
    (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, f X Y) = 0 := by
  by_cases hi : 0 < i
  · rw [expect_comm, expect_congr rfl (fun Y hY => level_nonzero_mean hi (hf.1 Y hY))]
    simp [expect_eq_sum_div_card]
  · have hj : 0 < j := by omega
    rw [expect_congr rfl (fun X hX => level_nonzero_mean hj (hf.2 X hX))]
    simp [expect_eq_sum_div_card]

/-- The (0,0) component of a test is its constant mean. -/
theorem productLevel_zero_mean {I : Finset α} {J : Finset β} {k l : ℕ}
    (f : Finset α → Finset β → ℝ) {X : Finset α} {Y : Finset β}
    (hX : X ∈ I.powersetCard k) (hY : Y ∈ J.powersetCard l) :
    productLevel I J k l 0 0 f X Y =
       𝔼 U ∈ I.powersetCard k, 𝔼 V ∈ J.powersetCard l, f U V := by
  let g := productLevel I J k l 0 0 f
  let D := range (k + 1) ×ˢ range (l + 1)
  have hD : (0, 0) ∈ D := by simp [D]
  have hg := productLevel_degree I J k l 0 0 f
  have hconstant (U : Finset α) (V : Finset β)
      (hU : U ∈ I.powersetCard k) (hV : V ∈ J.powersetCard l) : g U V = g X Y := by
    obtain ⟨a, ha⟩ := level_zero_constant (hg.1 V hV)
    obtain ⟨b, hb⟩ := level_zero_constant (hg.2 X hX)
    exact (ha U hU).trans ((ha X hX).symm.trans ((hb V hV).trans (hb Y hY).symm))
  have hmean :
      (𝔼 U ∈ I.powersetCard k, 𝔼 V ∈ J.powersetCard l, f U V) =
      ∑ uv ∈ D, 𝔼 U ∈ I.powersetCard k, 𝔼 V ∈ J.powersetCard l,
        productLevel I J k l uv.1 uv.2 f U V := by
    calc
      _ = 𝔼 U ∈ I.powersetCard k, 𝔼 V ∈ J.powersetCard l,
          ∑ uv ∈ D, productLevel I J k l uv.1 uv.2 f U V :=
        expect_congr rfl (fun U hU => expect_congr rfl fun V hV => (productLevel_sum f hU hV).symm)
      _ = _ := by simp_rw [expect_sum_comm]
  rw [hmean, sum_eq_single (0, 0)]
  · change g X Y = 𝔼 U ∈ I.powersetCard k, 𝔼 V ∈ J.powersetCard l, g U V
    symm
    rw [expect_congr rfl (fun U hU => expect_congr rfl fun V hV => hconstant U V hU hV),
      expect_const ⟨Y, hY⟩, expect_const ⟨X, hX⟩]
  · intro uv _ hne
    exact sectional_nonzero_mean (by
      by_contra! hp
      apply hne
      exact Prod.ext (by omega) (by omega)) (productLevel_degree I J k l uv.1 uv.2 f)
  · exact fun h => (h hD).elim

/-- The centred function is the sum of all positive total degrees. -/
theorem productLevel_sum_positive {I : Finset α} {J : Finset β} {k l : ℕ}
    (f : Finset α → Finset β → ℝ) {X : Finset α} {Y : Finset β}
    (hX : X ∈ I.powersetCard k) (hY : Y ∈ J.powersetCard l) :
    (∑ uv ∈ (range (k + 1) ×ˢ range (l + 1)).erase (0, 0),
      productLevel I J k l uv.1 uv.2 f X Y) =
      f X Y - (𝔼 U ∈ I.powersetCard k, 𝔼 V ∈ J.powersetCard l, f U V) := by
  have h := sum_erase_add (s := range (k + 1) ×ˢ range (l + 1))
    (f := fun uv => productLevel I J k l uv.1 uv.2 f X Y) (a := (0, 0)) (by simp)
  rw [productLevel_sum f hX hY, productLevel_zero_mean f hX hY] at h
  linarith

end WindowTree
