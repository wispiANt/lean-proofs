module

public import Joined.InteriorSliceOperator

@[expose] public section

open Finset Last.Lev
open scoped BigOperators

namespace WindowSlices

noncomputable def sliceScalarLower (b : ℕ) : ℝ := (1/30 : ℝ)^b * (1/(6*(b : ℝ)^2))^b

theorem slice_scalar_lower_pos {b : ℕ} (hb : 0 < b) : 0 < sliceScalarLower b := by
  unfold sliceScalarLower
  have : (0 : ℝ) < b := by exact_mod_cast hb
  positivity

private theorem relabeled_alternating {m b : ℕ} (f : Fin b × Bool ↪ Fin m)
    (e : Equiv.Perm (Fin m)) (X : Finset (Fin m)) :
    alternatingTest f (X.map e⁻¹.toEmbedding) =
      alternatingTest (f.trans e.toEmbedding) X := by
  unfold alternatingTest
  apply prod_congr rfl
  intro i _
  unfold pairDifference
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, sliceBit,mem_map_equiv,
    Equiv.Perm.inv_def,Equiv.symm_symm]

/-- The normalized relabeling average has a positive eigenvalue, uniformly in
the ambient population and the sampling fraction. -/
theorem balanced_slice_scalar_lower {m k b : ℕ} (hb : 0 < b)
    (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m) :
    ∃ ρ ≥ sliceScalarLower b,
      ∀ f ∈ L (univ : Finset (Fin m)) k b, sliceProjectionAverage hb f = ρ • f := by
  classical
  let G := Equiv.Perm (Fin m)
  let N : ℝ := Fintype.card (fullSlice m k)
  let Q : ℝ := Fintype.card (BlockRows m k b hb)
  let ng : ℝ := Fintype.card G
  have hk : k ≤ m := by omega
  have hm : 40*b ≤ m := by omega
  letI := nonempty_blockRows hb hlarge hhalf
  have hQ : 0 < Q := by unfold Q; positivity
  have hN : 0 < N := by
    unfold N
    rw [card_fullSlice]
    exact_mod_cast Nat.choose_pos hk
  have hng : 0 < ng := by unfold ng G; positivity
  let w : ℝ := sliceProjectionWeight m k b hb
  have hw : w = N / (ng*Q) := rfl
  let f : Fin b × Bool ↪ Fin m := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_fin]
    omega))
  let v : SliceSpace m k := res univ k (alternatingTest f)
  obtain ⟨ρ,hρ⟩ := balanced_slice_scalar (m := m) (k := k) hb
  refine ⟨ρ,?_,hρ⟩
  have hv : v ∈ L univ k b := alternatingTest_degree f fun _ => mem_univ _
  have hmoment (a : Fin b × Bool ↪ Fin m) :
      ms (univ : Finset (Fin m)) k (alternatingTest a) =
        (2:ℝ)^b * k.descFactorial b * (m-k).descFactorial b / m.descFactorial (2*b) := by
    simpa using alternatingTest_second_moment a (fun _ => mem_univ _)
      (by simpa using hk) (show b ≤ min k ((univ : Finset (Fin m)).card-k) by
        rw [card_univ,Fintype.card_fin]; omega)
  have hvpos : 0 < ms (univ : Finset (Fin m)) k (alternatingTest f) := by
    rw [hmoment]
    have h1 : (0 : ℝ) < k.descFactorial b := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : b ≤ k)
    have h2 : (0 : ℝ) < (m-k).descFactorial b := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : b ≤ m-k)
    have h3 : (0 : ℝ) < m.descFactorial (2*b) := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2*b ≤ m)
    positivity
  have hvne : v ≠ 0 := by
    intro hz
    rw [ms_eq,show res (univ : Finset (Fin m)) k (alternatingTest f) = 0 from hz,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at hvpos
    exact (lt_irrefl _ hvpos)
  let good : Finset G := univ.filter fun e => ∀ i t, e (f (i,t)) ∈ balancedBlock m b hb i
  have hgood (e : G) (he : e ∈ good) :
      relabeledSliceRestriction hb e v ∈ conditionalSliceSpace hb ∧
       ((1/30 : ℝ)^b * (Q/N)) * ‖v‖^2 ≤ ‖relabeledSliceRestriction hb e v‖^2 := by
    let a := f.trans e.toEmbedding
    have ha : ∀ i t, a (i,t) ∈ balancedBlock m b hb i := (mem_filter.mp he).2
    have heq (X : BlockRows m k b hb) :
        relabeledSliceRestriction hb e v X = alternatingTest a (assembleBlockRow X).val :=
      relabeled_alternating f e _
    constructor
    · apply Submodule.starProjection_eq_self_iff.mp
      rw [conditional_slice_projection]
      ext X
      change (∑ Y, tensorKernel (balancedProjectionKernel hb) X Y *
        relabeledSliceRestriction hb e v Y) = _
      simp_rw [heq]
      exact balanced_project_alternating hb hlarge hhalf a ha X
    · have hh := balanced_test_moment_compare hb hlarge hhalf a ha
      simp_rw [← heq] at hh
      rw [expect_euclidean_sq,hmoment a,← hmoment f,ms_eq,card_univ,Fintype.card_fin,
        ← card_fullSlice m k] at hh
      change (1/30 : ℝ)^b * (‖v‖^2/N) ≤ ‖relabeledSliceRestriction hb e v‖^2/Q at hh
      apply (le_div_iff₀ hQ).mp at hh
      convert hh using 1 <;> ring
  have hlow := block_projection_scalar_lower (fun _ => w) (relabeledSliceRestriction hb)
    (fun _ => conditionalSliceSpace hb) (fun _ => by rw [hw]; positivity)
    good v hvne (hρ v hv) hgood
  have hp := balanced_pair_placement_lower hb hm f
  have he : (𝔼 e : G, if ∀ i t, e (f (i,t)) ∈ balancedBlock m b hb i then (1:ℝ) else 0) =
      (good.card : ℝ)/ng := by
    rw [expect_eq_sum_div_card,card_univ,← sum_filter]
    simp [good,ng]
  rw [he] at hp
  unfold sliceScalarLower
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) hlow
  rw [sum_const,nsmul_eq_mul,hw]
  field_simp

end WindowSlices
