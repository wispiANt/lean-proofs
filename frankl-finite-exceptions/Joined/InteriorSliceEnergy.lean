module

public import Joined.InteriorSliceScalar

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

theorem tensorExponent_le_one (b : ℕ) : InteriorBlock.tensorExponent b ≤ 1 := by
  cases b with
  | zero => norm_num [InteriorBlock.tensorExponent]
  | succ b =>
    change min (1/4 : ℝ) (InteriorBlock.tensorExponent b) / 2 ≤ 1
    linarith [min_le_left (1/4 : ℝ) (InteriorBlock.tensorExponent b)]

noncomputable def sliceEnergyConst (b : ℕ) : ℝ :=
  (50*(b : ℝ)+1) * (16 : ℝ)^b / (sliceScalarLower b)^2

theorem slice_energy_const_pos (b : ℕ) : 0 < sliceEnergyConst b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num [sliceEnergyConst,sliceScalarLower]
  · unfold sliceEnergyConst
    have := slice_scalar_lower_pos hb
    positivity

theorem slice_projection_average_mean_pairing {m k b : ℕ} (hb : 0 < b)
    (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m) (f g : SliceSpace m k) :
    ⟪f,sliceProjectionAverage hb g⟫_ℝ / (Fintype.card (fullSlice m k) : ℝ) =
      𝔼 e, 𝔼 X, f (relabeledBlockRow e X) *
        (conditionalSliceSpace hb).starProjection (relabeledSliceRestriction hb e g) X := by
  classical
  let G := Equiv.Perm (Fin m)
  let N : ℝ := Fintype.card (fullSlice m k)
  let Q : ℝ := Fintype.card (BlockRows m k b hb)
  let ng : ℝ := Fintype.card G
  letI := nonempty_blockRows hb hlarge hhalf
  have hQ : Q ≠ 0 := by unfold Q; positivity
  have hN : N ≠ 0 := by unfold N; rw [card_fullSlice]; exact_mod_cast (Nat.choose_pos (by omega : k ≤ m)).ne'
  have hg : ng ≠ 0 := by unfold ng G; positivity
  unfold sliceProjectionAverage
  rw [block_projection_average_pairing]
  simp only [PiLp.inner_apply,Fintype.expect_eq_sum_div_card]
  let p (e : G) (X : BlockRows m k b hb) :=
    f (relabeledBlockRow e X) * (conditionalSliceSpace hb).starProjection (relabeledSliceRestriction hb e g) X
  have he (e : G) : (∑ X, ⟪relabeledSliceRestriction hb e f X,
      (conditionalSliceSpace hb).starProjection (relabeledSliceRestriction hb e g) X⟫_ℝ) = ∑ X, p e X := by
    refine sum_congr rfl fun X _ => ?_
    change (conditionalSliceSpace hb).starProjection (relabeledSliceRestriction hb e g) X *
      f (relabeledBlockRow e X) = p e X
    exact mul_comm _ _
  simp_rw [he]
  change (∑ e : G, (N/(ng*Q)) * ∑ X, p e X)/N =
    (∑ e : G, (∑ X, p e X)/Q)/ng
  rw [← mul_sum, ← sum_div]
  field_simp

/-- Local energy in the balanced blocks, using the tensor interior estimate. -/
theorem balanced_local_restricted_energy {m k b : ℕ} (hb : 0 < b)
    (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m)
    (D A : fullSlice m k → Prop) [DecidablePred D] [DecidablePred A]
    (hA : ∀ X Y, A X → (X.val \ Y.val).card ≤ b → D Y)
    (g : SliceSpace m k) (hg : g ∈ L (univ : Finset (Fin m)) k b)
    (e : Equiv.Perm (Fin m)) :
    (𝔼 x : BlockRows m k b hb,
      (if A (relabeledBlockRow e x) then
        (conditionalSliceSpace hb).starProjection (relabeledSliceRestriction hb e g) x else 0)^2) ≤
      ((50*(b : ℝ)+1)*(16 : ℝ)^b) *
        (𝔼 x : BlockRows m k b hb, if D (relabeledBlockRow e x) then (1:ℝ) else 0)^
          (InteriorBlock.tensorExponent b) * (𝔼 x, (g x)^2) := by
  classical
  let G := Equiv.Perm (Fin m)
  let X := BlockRows m k b hb
  let pc := InteriorBlock.tensorExponent b
  let d (e : G) : ℝ := 𝔼 x : X, if D (relabeledBlockRow e x) then (1:ℝ) else 0
  let Z (e : G) := (conditionalSliceSpace hb).starProjection (relabeledSliceRestriction hb e g)
  let U := 𝔼 x, (g x)^2
  let C : ℝ := (50*(b : ℝ)+1)*(16 : ℝ)^b
  change (𝔼 x : X, (if A (relabeledBlockRow e x) then Z e x else 0)^2) ≤ C*(d e)^pc*U
  let I (i : Fin b) := balancedBlock m b hb i
  let r (i : Fin b) := balancedPart k b i
  let B (i : Fin b) := InteriorBlock.sliceRows (I i) (r i)
  let W := InteriorBlock.pi B
  have hr (i : Fin b) := balanced_slice_fractions hlarge hhalf i
  have hB (i : Fin b) : (B i).HasEstimate 50 (1/4) := by
    obtain ⟨hpos,hlt,hfrac,_,_⟩ := hr i
    exact InteriorBlock.sliceRows_hasEstimate hpos
      (by simpa [I,r,balanced_block_card] using hlt)
      (by simpa [I,r,balanced_block_card] using hfrac)
  letI (i : Fin b) : Nonempty ((I i).powersetCard (r i)) := ⟨Classical.choice
    (nonempty_blockRows hb hlarge hhalf) i⟩
  have hW : W.HasEstimate (50*(b : ℝ)+1) pc :=
    InteriorBlock.pi_hasEstimate B (fun _ => rfl) hB
  let H (i : Fin b) : Submodule ℝ (E (I i) (r i)) := L (I i) (r i) 1
  have hK (i : Fin b) : balancedProjectionKernel (k := k) hb i =
      operatorKernel (H i).starProjection.toLinearMap := by
    funext x y
    change pr (I i) (r i) 1 (EuclideanSpace.basisFun _ ℝ y) x =
      (H i).starProjection (EuclideanSpace.basisFun _ ℝ y) x
    rw [degree_starProjection]
  have hzscore (e : G) : W.score (fun x => Z e x) := by
    intro i x
    let F := relabeledSliceRestriction hb e g
    let K (i : Fin b) := operatorKernel (H i).starProjection.toLinearMap
    have hke : balancedProjectionKernel (k := k) hb = K := funext hK
    have he : Z e = finiteKernelMap (tensorKernel K) F := by
      change (conditionalSliceSpace hb).starProjection F = _
      rw [conditional_slice_projection]
      unfold conditionalSliceKernel
      rw [hke]
    change WithLp.toLp 2 (fun a => Z e (Function.update x i a)) ∈ H i
    rw [he]
    exact tensor_range_sections H F i x
  have hinside (e : G) (x : X) (ha : A (relabeledBlockRow e x)) :
      W.inside (fun y => D (relabeledBlockRow e y)) x := by
    intro y hy hnear
    apply hA _ _ ha
    have h := block_union_exchange_bound (fun i => (x i).val) (fun i => (y i).val) hnear
    change ((univ.biUnion fun i => (x i).val).map e⁻¹.toEmbedding \
        (univ.biUnion fun i => (y i).val).map e⁻¹.toEmbedding).card ≤ b
    simpa only [← Finset.map_sdiff,card_map,Fintype.card_fin] using h
  let D' (x : X) := D (relabeledBlockRow e x)
  have he := hW D' (fun x => Z e x) (hzscore e)
  have hfull := balanced_conditional_energy hb hlarge hhalf g hg e
  have he' : W.energy D' (fun x => Z e x) ≤ (50*(b : ℝ)+1)*(d e)^pc*
      (𝔼 x, (Z e x)^2) := by
    have hm : W.mass D' = d e := by
      unfold InteriorBlock.mass d
      refine expect_congr rfl fun x _ => ?_
      by_cases hD : D (relabeledBlockRow e x) <;> simp only [D',hD,ite_true,ite_false]
    rwa [hm] at he
  refine (expect_le_expect (g := fun x => if W.inside D' x then (Z e x)^2 else 0)
      (fun x _ => ?_)).trans ?_
  · by_cases ha : A (relabeledBlockRow e x)
    · rw [ite_eq_left ha,ite_eq_left (hinside e x ha)]
    · rw [ite_eq_right ha]
      split_ifs
      · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using sq_nonneg (Z e x)
      · simp
  · refine he'.trans ((mul_le_mul_of_nonneg_left hfull (by positivity)).trans_eq ?_)
    unfold C U
    ring

set_option maxHeartbeats 240000 in
/-- Restricted energy in a positive ambient slice degree. The bound is uniform in
the sampling fraction. -/
theorem slice_restricted_energy_pos {m k b : ℕ} (hb : 0 < b)
    (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m)
    (D A : fullSlice m k → Prop) [DecidablePred D] [DecidablePred A]
    (hA : ∀ X Y, A X → (X.val \ Y.val).card ≤ b → D Y)
    (g : SliceSpace m k) (hg : g ∈ L (univ : Finset (Fin m)) k b) :
    (𝔼 X, if A X then (g X)^2 else 0) ≤
      sliceEnergyConst b * (𝔼 X, if D X then (1:ℝ) else 0)^(InteriorBlock.tensorExponent b) *
        (𝔼 X, (g X)^2) := by
  classical
  let G := Equiv.Perm (Fin m)
  let X := BlockRows m k b hb
  let S := fullSlice m k
  let pc := InteriorBlock.tensorExponent b
  let δ : ℝ := 𝔼 x : S, if D x then (1:ℝ) else 0
  let d (e : G) : ℝ := 𝔼 x : X, if D (relabeledBlockRow e x) then (1:ℝ) else 0
  let mask (x : S) := if A x then g x else 0
  let h : SliceSpace m k := WithLp.toLp 2 mask
  let f (e : G) (x : X) := h (relabeledBlockRow e x)
  let Z (e : G) := (conditionalSliceSpace hb).starProjection (relabeledSliceRestriction hb e g)
  let z (e : G) (x : X) := if A (relabeledBlockRow e x) then Z e x else 0
  let M := 𝔼 x : S, if A x then (g x)^2 else 0
  let U := 𝔼 x : S, (g x)^2
  let C : ℝ := (50*(b : ℝ)+1)*(16 : ℝ)^b
  have hC : 0 ≤ C := by unfold C; positivity
  have hU : 0 ≤ U := expect_nonneg fun x _ => sq_nonneg _
  have hd (e : G) : 0 ≤ d e := expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hk : k ≤ m := by omega
  have hδ : (𝔼 e : G, d e) = δ :=
    relabeled_slice_marginal hb hk (fun x => if D x then 1 else 0)
  have hloc (e : G) : (𝔼 x, (z e x)^2) ≤ C*(d e)^pc*U :=
    balanced_local_restricted_energy hb hlarge hhalf D A hA g hg e
  obtain ⟨ρ,hρ,hscalar⟩ := balanced_slice_scalar_lower hb hlarge hhalf
  have hρpos := (slice_scalar_lower_pos hb).trans_le hρ
  have hM : 0 ≤ M := expect_nonneg fun x _ => by split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
  have hf : (𝔼 e, 𝔼 x, (f e x)^2) = M := by
    refine (expect_congr rfl fun e _ => expect_congr rfl fun x _ => ?_).trans
      (relabeled_slice_marginal hb hk (fun y => if A y then (g y)^2 else 0))
    change (mask (relabeledBlockRow e x))^2 =
      if A (relabeledBlockRow e x) then (g (relabeledBlockRow e x))^2 else 0
    by_cases ha : A (relabeledBlockRow e x) <;> simp [mask,ha]
  have hz : (𝔼 e, 𝔼 x, (z e x)^2) ≤ C * δ^pc * U := by
    refine (expect_le_expect fun e _ => hloc e).trans ?_
    have hav : (𝔼 e : G, C * (d e)^pc * U) = C * (𝔼 e : G, (d e)^pc) * U := by
      rw [← expect_mul, ← mul_expect]
    rw [hav]
    have hj := uniform_power_jensen d hd (InteriorBlock.tensorExponent_pos b).le (tensorExponent_le_one b)
    rw [hδ] at hj
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hC) hU
  have hp : ρ*M = (𝔼 e, 𝔼 x, f e x * z e x) := by
    have he := slice_projection_average_mean_pairing hb hlarge hhalf h g
    rw [hscalar g hg,real_inner_smul_right,mul_div_assoc] at he
    have hmg : ⟪h,g⟫_ℝ / (Fintype.card S : ℝ) = M := by
      change ⟪h,g⟫_ℝ / (Fintype.card S : ℝ) = 𝔼 x : S, if A x then (g x)^2 else 0
      rw [Fintype.expect_eq_sum_div_card,PiLp.inner_apply]
      congr 1
      exact sum_congr rfl fun x _ => by
        change g x * mask x = _
        unfold mask
        split_ifs <;> simp [sq]
    rw [hmg] at he
    refine he.trans (expect_congr rfl fun e _ => expect_congr rfl fun x _ => ?_)
    change f e x * Z e x = f e x * z e x
    by_cases ha : A (relabeledBlockRow e x)
    · simp [z,ha]
    · have hf0 : f e x = 0 := by
        change mask (relabeledBlockRow e x) = 0
        exact ite_eq_right ha
      rw [hf0,zero_mul,zero_mul]
  have hh := restricted_energy_transfer f z hM hρpos hf hz hp
  refine hh.trans ?_
  have hden : 0 < (sliceScalarLower b)^2 := sq_pos_of_pos (slice_scalar_lower_pos hb)
  have hpow : (sliceScalarLower b)^2 ≤ ρ^2 :=
    pow_le_pow_left₀ (slice_scalar_lower_pos hb).le hρ _
  have hnum : 0 ≤ C * δ^pc * U := by
    unfold δ
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg
      (expect_nonneg fun x _ => by split_ifs <;> norm_num) _)) hU
  exact (div_le_div_of_nonneg_left hnum hden hpow).trans_eq (by
    unfold sliceEnergyConst C δ pc U
    ring)

end WindowSlices
