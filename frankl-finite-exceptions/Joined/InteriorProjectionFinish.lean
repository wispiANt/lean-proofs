module

public import Joined.InteriorDegreeBlocks
public import Joined.InteriorDegreeSum
public import Joined.Window.Defs

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

/-- Restricted energy estimates on a subspace imply its indicator projection
bound by testing on the projection itself. -/
theorem projection_from_restricted_energy {X : Type*} [Fintype X]
    (H : Submodule ℝ (EuclideanSpace ℝ X)) (A : X → Prop) [DecidablePred A]
    {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hA : (𝔼 x, if A x then (1:ℝ) else 0) ≤ δ)
    (hE : ∀ g ∈ H, (𝔼 x, if A x then (g x)^2 else 0) ≤ K * 𝔼 x, (g x)^2) :
    ‖H.starProjection (WithLp.toLp 2 (fun x => if A x then (1:ℝ) else 0))‖^2 /
      Fintype.card X ≤ δ*K := by
  let f : EuclideanSpace ℝ X := WithLp.toLp 2 (fun x => if A x then (1:ℝ) else 0)
  let v := H.starProjection f
  let M := 𝔼 x, (v x)^2
  let u (x : X) : ℝ := if A x then 1 else 0
  let w (x : X) : ℝ := if A x then v x else 0
  have hM : 0 ≤ M := expect_nonneg fun x _ => sq_nonneg _
  have hv : M = ‖v‖^2 / Fintype.card X := expect_euclidean_sq v
  have hu (x) : u x^2 = u x := by by_cases hx : A x <;> simp [u,hx]
  have hw (x) : w x^2 = if A x then (v x)^2 else 0 := by by_cases hx : A x <;> simp [w,hx]
  have hp (x) : u x * w x = v x * f x := by
    change u x * w x = v x * u x
    by_cases hx : A x <;> simp [u,w,hx]
  have him : (𝔼 x, u x * w x) = M := by
    simp_rw [hp]
    have hip : ⟪f,v⟫_ℝ = ⟪v,v⟫_ℝ := by
      have he' := H.starProjection_inner_eq_zero f v (H.starProjection_apply_mem f)
      rwa [inner_sub_left,sub_eq_zero] at he'
    simp only [PiLp.inner_apply] at hip
    change (∑ i, v i * f i) = ∑ i, v i * v i at hip
    change (𝔼 i, v i * f i) = 𝔼 i, (v i)^2
    simp only [Fintype.expect_eq_sum_div_card, sq, hip]
  have hsq := expect_mul_sq_le_sq_mul_sq (univ : Finset X) u w
  simp_rw [hu,hw,him] at hsq
  have hm : M^2 ≤ δ*(K*M) :=
    hsq.trans (mul_le_mul hA (hE v (H.starProjection_apply_mem f))
      (expect_nonneg fun _ _ => by split_ifs <;> first | exact sq_nonneg _ | exact le_rfl) hδ)
  change ‖v‖^2 / Fintype.card X ≤ _
  rw [← hv]
  rcases hM.eq_or_lt with he | hp
  · rw [← he]
    positivity
  · apply le_of_mul_le_mul_right _ hp
    convert hm using 1 <;> ring

noncomputable def degreeBudget (j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), sliceEnergyConst i

theorem degree_budget_bound {i j : ℕ} (h : i ≤ j) : sliceEnergyConst i ≤ degreeBudget j :=
  single_le_sum (fun i _ => (slice_energy_const_pos i).le) (mem_range.mpr (by omega))

theorem degree_budget_pos (j : ℕ) : 0 < degreeBudget j :=
  (slice_energy_const_pos 0).trans_le (degree_budget_bound (Nat.zero_le j))

theorem tensorExponent_antitone : Antitone InteriorBlock.tensorExponent := by
  apply antitone_nat_of_succ_le
  intro n
  change min (1/4 : ℝ) (InteriorBlock.tensorExponent n) / 2 ≤ _
  linarith [min_le_right (1/4 : ℝ) (InteriorBlock.tensorExponent n),
    InteriorBlock.tensorExponent_pos n]

/-- The restricted energy inequality on a product bidegree follows by applying
the section argument on the two original slices. -/
theorem product_bidegree_restricted_energy {m k n l j i t : ℕ}
    (hk : 20*j ≤ k) (hl : 20*j ≤ l) (hkm : k+k ≤ m) (hln : l+l ≤ n)
    (hit : i+t ≤ j)
    (A D : fullSlice m k × fullSlice n l → Prop) [DecidablePred A] [DecidablePred D]
    (hAD : ∀ x y, A x → (x.1.val \ y.1.val).card + (x.2.val \ y.2.val).card ≤ j → D y)
    (g : productSliceSpace m k n l) (hg : g ∈ productDegree m k n l i t) :
    (𝔼 x, if A x then (g x)^2 else 0) ≤
      (2 * degreeBudget j) * (𝔼 x, if D x then (1:ℝ) else 0)^(InteriorBlock.tensorExponent j / 2) *
        (𝔼 x, (g x)^2) := by
  classical
  let B := InteriorBlock.sliceDegree m k i
  let E := InteriorBlock.sliceDegree n l t
  let W := B.prod E
  have hB := InteriorBlock.sliceDegree_hasEstimate (m := m) (b := i)
    (by omega : 20*i ≤ k) hkm
  have hE := InteriorBlock.sliceDegree_hasEstimate (m := n) (b := t)
    (by omega : 20*t ≤ l) hln
  have hscore : W.score (fun x => g x) :=
    ⟨fun y _ => hg.1 y,fun x _ => hg.2 x⟩
  have hw : W.rows = univ := Finset.univ_product_univ
  have he := InteriorBlock.hasEstimate_prod (slice_energy_const_pos i).le (slice_energy_const_pos t).le
    (InteriorBlock.tensorExponent_pos i).le (InteriorBlock.tensorExponent_pos t).le hB hE D _ hscore
  unfold InteriorBlock.energy InteriorBlock.mass at he
  rw [hw] at he
  let δ : ℝ := 𝔼 x, if D x then (1:ℝ) else 0
  have hmass : (𝔼 x, @ite ℝ (D x) (Classical.propDecidable _) 1 0) = δ := by
    refine expect_congr rfl fun x _ => ?_
    by_cases hx : D x <;> simp [δ,hx]
  rw [hmass] at he
  refine (expect_le_expect (g := fun x => if W.inside D x then (g x)^2 else 0) ?_).trans (he.trans ?_)
  · intro x _
    by_cases hx : A x
    · have hi : W.inside D x := by
        intro y hy hnear
        have h1 : (x.1.val \ y.1.val).card ≤ i := hnear.1
        have h2 : (x.2.val \ y.2.val).card ≤ t := hnear.2
        exact hAD x y hx (by omega)
      rw [ite_eq_left hx,ite_eq_left hi]
    · rw [ite_eq_right hx]
      split_ifs <;> first | exact sq_nonneg _ | exact le_rfl | norm_num
  · haveI : Nonempty (fullSlice m k) := (powersetCard_nonempty.mpr (by simpa using (show k ≤ m by omega))).coe_sort
    haveI : Nonempty (fullSlice n l) := (powersetCard_nonempty.mpr (by simpa using (show l ≤ n by omega))).coe_sort
    have hδ : 0 ≤ δ := expect_nonneg fun _ _ => by split_ifs <;> norm_num
    have hδ₁ : δ ≤ 1 := (expect_le_expect (g := fun _ => 1) (fun _ _ => by split_ifs <;> norm_num)).trans_eq
      (Fintype.expect_const _)
    have hc : InteriorBlock.tensorExponent j ≤
        min (InteriorBlock.tensorExponent i) (InteriorBlock.tensorExponent t) :=
      le_min (tensorExponent_antitone (by omega : i ≤ j)) (tensorExponent_antitone (by omega : t ≤ j))
    have hpow : δ^(min (InteriorBlock.tensorExponent i) (InteriorBlock.tensorExponent t) / 2) ≤
        δ^(InteriorBlock.tensorExponent j / 2) :=
      Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (by have := InteriorBlock.tensorExponent_pos j; positivity)
        (by linarith)
    have hC : sliceEnergyConst i + sliceEnergyConst t ≤ 2*degreeBudget j := by
      linarith [degree_budget_bound (by omega : i ≤ j),degree_budget_bound (by omega : t ≤ j)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hC hpow (Real.rpow_nonneg hδ _) (by have := degree_budget_pos j; positivity))
      (expect_nonneg fun x _ => sq_nonneg _)

end WindowSlices
