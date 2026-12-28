module

public import Joined.WindowHomogeneous.ProjectionBound

@[expose] public section

/-! The leaf test of a homogeneous sequence as a test of a row, with its cutoff `T`. -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location WindowMerge MeasureTheory
open scoped BigOperators Topology

/-- The leaf test on rows of the right size, extended by the threshold test. -/
noncomputable def leafRow (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ)
    (U : Finset (Fin (s.N i))) : ℝ :=
  if U.card = s.d i then leaf s η δ i U else thresholdTest (s.coeff i) U

section
variable {s : HomogeneousSequence} {i : ℕ} {η δ : ℝ}

theorem leafRow_off (hη : 0 < η) (hηδ : η ≤ δ) (U : Finset (Fin (s.N i)))
    (hU : δ < |∑ x ∈ U, s.coeff i x|) : leafRow s η δ i U = thresholdTest (s.coeff i) U := by
  unfold leafRow
  split_ifs with hc
  · have hV : s.V i U = ∑ x ∈ U, s.coeff i x := rfl
    unfold leaf thresholdTest
    rw [hV]
    rcases lt_abs.mp hU with h₁ | h₁
    · rw [ite_eq_right (by linarith),ite_eq_left h₁,ite_eq_left (by linarith)]
    · rw [ite_eq_left (by linarith),ite_eq_right (by linarith)]
  · rfl

theorem leafRow_test (h : Good s i) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1) :
    LeafTest (s.coeff i) (leafRow s η δ i) := by
  have key (U : Finset (Fin (s.N i))) : 0 ≤ leafRow s η δ i U ∧ leafRow s η δ i U ≤ 1 := by
    unfold leafRow
    split_ifs with hU
    · exact leaf_mem h (mem_powersetCard.mpr ⟨subset_univ _,hU⟩)
    · exact threshold_bounds _ U
  exact ⟨fun U => (key U).1,fun U => (key U).2,
    fun U hU => leafRow_off hη hηδ U (hδ.trans_lt hU)⟩

/-- The leaf test is shifted. -/
theorem leafRow_shift (h : Good s i) :
    ShiftUp (s.d i) (s.coeff i) (leafRow s η δ i) := by
  intro U hU x hx y hy hxy
  have hc : (insert y (U.erase x)).card = s.d i := by
    rw [card_insert_of_notMem fun h => hy (mem_of_mem_erase h),card_erase_of_mem hx,hU]
    have := h.d_pos; omega
  have hV : s.V i (insert y (U.erase x)) = s.V i U+(s.coeff i y-s.coeff i x) := by
    change ∑ z ∈ insert y (U.erase x), s.coeff i z = ∑ z ∈ U, s.coeff i z+_
    rw [sum_insert (fun h => hy (mem_of_mem_erase h)),← add_sum_erase U (s.coeff i) hx]; ring
  have hlt : x < y := by
    by_contra hn
    exact absurd (h.scores.1 (not_lt.mp hn)) (not_le.mpr hxy)
  have hUm : U ∈ slice (s.N i) (s.d i) := mem_powersetCard.mpr ⟨subset_univ _,hU⟩
  have h₁ := h.shifted.2 U hUm x hx y hy hlt
  have h₂ := h.test_mem hUm
  have h₃ := h.test_mem (mem_powersetCard.mpr ⟨subset_univ _,hc⟩ :
    insert y (U.erase x) ∈ slice (s.N i) (s.d i))
  change s.test i U ≤ s.test i (insert y (U.erase x)) at h₁
  unfold leafRow
  rw [ite_eq_left hU,ite_eq_left hc]
  unfold leaf
  rw [hV]
  split_ifs <;> linarith

theorem average_row [NeZero (s.d i)] [Nonempty (RowPos (s.d i) (s.N i-2*s.d i) ≃ Fin (s.N i))]
    (F G : Finset (Fin (s.N i)) → ℝ) (hFG : ∀ U : Finset (Fin (s.N i)), U.card = s.d i →
      F U = G U) : setMean (s.d i) (s.N i-2*s.d i) F = s.average i G := by
  rw [setMean_eq_expectation]
  exact avg_congr fun U hU => hFG U (mem_powersetCard.mp hU).2

theorem leafRow_eq {U : Finset (Fin (s.N i))} (hU : U.card = s.d i) :
    leafRow s η δ i U = leaf s η δ i U := ite_eq_left hU

theorem rowGap_leaf [NeZero (s.d i)]
    [Nonempty (RowPos (s.d i) (s.N i-2*s.d i) ≃ Fin (s.N i))] :
    rowGap (s.d i) (s.N i-2*s.d i) (s.coeff i) (leafRow s η δ i) = leafDiscrepancy s η δ i :=
  average_row _ _ fun U hU => by rw [leafRow_eq hU]; rfl

theorem leaf_error_le (h : Good s i) {X : Row (s.N i)} (hX : X ∈ slice (s.N i) (s.d i)) :
    (leaf s η δ i X-s.threshold i X)^2 ≤ 1 := by
  have h₁ := leaf_mem (η := η) (δ := δ) h hX
  have h₂ := threshold_mem (s := s) X
  nlinarith

theorem leafProjection_bdd (h : Good s i) :
    BddAbove {a | ∃ w : Fin (s.N i) → ℝ, s.average i (fun X => (score w X)^2) ≤ 1 ∧
      a = (s.average i fun X => (leaf s η δ i X-s.threshold i X)*score w X)^2} := by
  refine ⟨1,?_⟩
  rintro a ⟨w,hw,rfl⟩
  refine (avg_cauchy _ _ _).trans (mul_le_one₀ ?_ (avg_nonneg fun _ _ => sq_nonneg _) hw)
  exact (avg_mono fun X hX => leaf_error_le h hX).trans_eq (avg_const h.nonempty 1)

theorem leafProjection_nonneg : 0 ≤ leafProjection s η δ i :=
  Real.sSup_nonneg (by rintro a ⟨w,_,rfl⟩; exact sq_nonneg _)

theorem linear_le_projection (h : Good s i) (w : Fin (s.N i) → ℝ) :
    (s.average i fun X => (leaf s η δ i X-s.threshold i X)*score w X)^2 ≤
      leafProjection s η δ i*s.average i fun X => (score w X)^2 := by
  set A := s.average i fun X => (score w X)^2 with hA
  set B := s.average i fun X => (leaf s η δ i X-s.threshold i X)*score w X with hB
  have hA₀ : 0 ≤ A := avg_nonneg fun _ _ => sq_nonneg _
  rcases hA₀.eq_or_lt with h₀ | h₀
  · have h₁ : B^2 ≤ _*A := avg_cauchy _ _ _
    rw [← h₀,mul_zero] at h₁ ⊢; exact h₁
  · have hr := Real.sqrt_pos.mpr h₀
    have hsq := Real.sq_sqrt hA₀
    let u : Fin (s.N i) → ℝ := fun x => (Real.sqrt A)⁻¹*w x
    have hu (X : Row (s.N i)) : score u X = (Real.sqrt A)⁻¹*score w X := (mul_sum _ _ _).symm
    have h₁ : s.average i (fun X => (score u X)^2) = (Real.sqrt A)⁻¹^2*A :=
      (avg_congr fun X _ => by rw [hu]; ring).trans
        (avg_mul (slice (s.N i) (s.d i)) ((Real.sqrt A)⁻¹^2) fun X => (score w X)^2)
    have h₂ : s.average i (fun X => (leaf s η δ i X-s.threshold i X)*score u X) =
        (Real.sqrt A)⁻¹*B :=
      (avg_congr fun X _ => by rw [hu]; ring).trans
        (avg_mul (slice (s.N i) (s.d i)) (Real.sqrt A)⁻¹
          fun X => (leaf s η δ i X-s.threshold i X)*score w X)
    have h₃ : (Real.sqrt A)⁻¹^2*A = 1 := by rw [inv_pow,hsq]; exact inv_mul_cancel₀ h₀.ne'
    have h₄ : ((Real.sqrt A)⁻¹*B)^2 ≤ leafProjection s η δ i :=
      le_csSup (leafProjection_bdd h) ⟨u,by rw [h₁,h₃],by rw [h₂]⟩
    calc B^2 = ((Real.sqrt A)⁻¹^2*A)*B^2 := by rw [h₃,one_mul]
      _ = ((Real.sqrt A)⁻¹*B)^2*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₄ hA₀

theorem leaf_linearBound (h : Good s i) [NeZero (s.d i)]
    [Nonempty (RowPos (s.d i) (s.N i-2*s.d i) ≃ Fin (s.N i))] :
    LinearBound (s.d i) (s.N i-2*s.d i)
      (fun U => leafRow s η δ i U-thresholdTest (s.coeff i) U) (leafProjection s η δ i) := by
  intro a w _
  have hd : (s.d i:ℝ) ≠ 0 := by exact_mod_cast h.d_pos.ne'
  let u : Fin (s.N i) → ℝ := fun x => a/s.d i+w x
  have hu {U : Finset (Fin (s.N i))} (hU : U.card = s.d i) : a+∑ x ∈ U, w x = score u U := by
    unfold score; simp only [u]
    rw [sum_add_distrib,sum_const,hU,nsmul_eq_mul]; field_simp
  rw [average_row (s := s) (i := i) _ (fun X => (leaf s η δ i X-s.threshold i X)*score u X)
      fun U hU => by beta_reduce; rw [leafRow_eq hU,hu hU]; rfl,
    average_row (s := s) (i := i) _ (fun X => (score u X)^2) fun U hU => by rw [hu hU]]
  exact linear_le_projection h u

end
end WindowHomogeneous
