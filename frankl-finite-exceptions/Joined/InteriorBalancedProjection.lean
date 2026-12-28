module

public import Joined.InteriorBitCovariance
public import Joined.InteriorConditionalArray
public import Joined.InteriorHarmonic
public import Joined.InteriorRestrictionMap
public import Joined.InteriorSliceProjection

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators

namespace WindowSlices

noncomputable def blockBit {m k b : ℕ} {hb : 0 < b} (i : Fin b)
    (X : (balancedBlock m b hb i).powersetCard (balancedPart k b i)) (a : Fin m) : ℝ :=
  if a ∈ X.val then 1 else 0

private theorem assemble_mem_block {m k b : ℕ} {hb : 0 < b}
    (X : BlockRows m k b hb) (a : Fin m) :
    a ∈ (assembleBlockRow X).val ↔ a ∈ (X (balancedBlockIndex m b hb a)).val := by
  classical
  change a ∈ univ.biUnion (fun i => (X i).val) ↔ _
  constructor
  · intro ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    have hb' : a ∈ balancedBlock m b hb i := (mem_powersetCard.mp (X i).property).1 hi
    rwa [(mem_balanced_block_iff hb a i).mp hb']
  · intro ha
    exact mem_biUnion.mpr ⟨balancedBlockIndex m b hb a,mem_univ _,ha⟩

private theorem restrict_monomial {m k b : ℕ} {hb : 0 < b}
    (X : BlockRows m k b hb) (J : Finset (Fin m)) :
    sub J (assembleBlockRow X).val = blockMonomial (balancedBlockIndex m b hb) J blockBit X := by
  classical
  unfold blockMonomial
  have hf (i : Fin b) (a : Fin m) (ha : balancedBlockIndex m b hb a = i) :
      blockBit i (X i) a = (if a ∈ (assembleBlockRow X).val then 1 else 0) := by
    subst i
    simp [blockBit,assemble_mem_block]
  calc
    _ = ∏ a ∈ J, (if a ∈ (assembleBlockRow X).val then (1:ℝ) else 0) := by
      by_cases h : J ⊆ (assembleBlockRow X).val
      · rw [show sub J (assembleBlockRow X).val = 1 by simp [sub,h]]
        symm
        exact prod_eq_one (fun a ha => ite_eq_left (h ha))
      · have h' : ∃ a ∈ J, a ∉ (assembleBlockRow X).val := by
          by_contra! hn
          exact h hn
        obtain ⟨a,ha,hna⟩ := h'
        rw [show sub J (assembleBlockRow X).val = 0 by simp [sub,h]]
        symm
        exact prod_eq_zero ha (by simp [hna])
    _ = ∏ i, ∏ a ∈ J.filter (fun a => balancedBlockIndex m b hb a = i),
        (if a ∈ (assembleBlockRow X).val then 1 else 0) :=
      (prod_fiberwise J (balancedBlockIndex m b hb) _).symm
    _ = _ := prod_congr rfl fun i _ => prod_congr rfl fun a ha =>
      (hf i a (mem_filter.mp ha).2).symm

noncomputable def balancedProjectionKernel {m k b : ℕ} (hb : 0 < b) (i : Fin b) :
    let S := (balancedBlock m b hb i).powersetCard (balancedPart k b i)
    S → S → ℝ :=
  operatorKernel (pr (balancedBlock m b hb i) (balancedPart k b i) 1)

/-- The actual conditional degree-one tensor projection in a fixed balanced
slice layout has exactly the transversal expansion. -/
theorem balanced_homogeneous_projection {m k b : ℕ} (hb : 0 < b)
    (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m)
    (coeff : Finset (Fin m) → ℝ) (X : BlockRows m k b hb) :
    let g (U : Finset (Fin m)) := ∑ J ∈ (univ : Finset (Fin m)).powersetCard b, coeff J * sub J U
    let p (i : Fin b) := (balancedPart k b i : ℝ)/balancedPart m b i
    (∑ Y : BlockRows m k b hb,
      tensorKernel (balancedProjectionKernel (k := k) hb) X Y * g (assembleBlockRow Y).val) =
      ∑ f : ∀ i, {a : Fin m // balancedBlockIndex m b hb a = i},
        coeff (univ.image fun i => (f i).val) * ∏ i, (blockBit i (X i) (f i).val-p i) := by
  dsimp only
  simp_rw [restrict_monomial]
  have hzero (i : Fin b) (x : (balancedBlock m b hb i).powersetCard (balancedPart k b i)) :
      ∑ y, balancedProjectionKernel (k := k) hb i x y = 0 := by
    have hkI : balancedPart k b i ≤ (balancedBlock m b hb i).card :=
      (balanced_slice_fractions hlarge hhalf i).2.1.le.trans_eq (balanced_block_card m b hb i).symm
    have he := finite_kernel_map_operator
      (pr (balancedBlock m b hb i) (balancedPart k b i) 1)
      (res (balancedBlock m b hb i) (balancedPart k b i) (fun _ => 1))
    have hv := congrArg (fun v : E (balancedBlock m b hb i) (balancedPart k b i) => v x)
      (he.trans (block_project_constant hkI))
    simpa [balancedProjectionKernel,finiteKernelMap] using hv
  have hbit (i : Fin b) (x : (balancedBlock m b hb i).powersetCard (balancedPart k b i))
      (a : Fin m) (ha : balancedBlockIndex m b hb a = i) :
      (∑ y, balancedProjectionKernel (k := k) hb i x y * blockBit i y a) =
        blockBit i x a - (balancedPart k b i : ℝ)/balancedPart m b i := by
    have hkI : balancedPart k b i ≤ (balancedBlock m b hb i).card :=
      (balanced_slice_fractions hlarge hhalf i).2.1.le.trans_eq (balanced_block_card m b hb i).symm
    let u : balancedBlock m b hb i := ⟨a,(mem_balanced_block_iff hb a i).mpr ha⟩
    have he := finite_kernel_map_operator
      (pr (balancedBlock m b hb i) (balancedPart k b i) 1)
      (res (balancedBlock m b hb i) (balancedPart k b i) (sub {a}))
    have hv := congrArg (fun v : E (balancedBlock m b hb i) (balancedPart k b i) => v x)
      (he.trans (block_project_bit hkI u))
    simpa [balancedProjectionKernel,finiteKernelMap,blockBit,sub,u,balanced_block_card] using hv

  simpa only [Fintype.card_fin] using
    tensor_project_homogeneous (balancedBlockIndex m b hb) blockBit
      (balancedProjectionKernel (k := k) hb) _ hzero hbit coeff X

/-- The projected polynomial's conditional energy is controlled uniformly in
the layout and in the parent sampling fraction. -/
theorem balanced_harmonic_projection_energy {m k b : ℕ} (hb : 0 < b)
    (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m)
    (coeff : Finset (Fin m) → ℝ) (ha : Last.Level (univ : Finset (Fin m)) b b coeff) :
    let g (U : Finset (Fin m)) := ∑ J ∈ U.powersetCard b, coeff J
    (𝔼 X : BlockRows m k b hb, (∑ Y : BlockRows m k b hb,
      tensorKernel (balancedProjectionKernel (k := k) hb) X Y * g (assembleBlockRow Y).val)^2) ≤
      (16 : ℝ)^b * smean (univ : Finset (Fin m)) k (fun U => (g U)^2) := by
  classical
  let I (i : Fin b) := balancedBlock m b hb i
  let r (i : Fin b) := balancedPart k b i
  let A (i : Fin b) := (I i).powersetCard (r i)
  let B (i : Fin b) := {a : Fin m // balancedBlockIndex m b hb a = i}
  let μ (i : Fin b) (_ : A i) : ℝ := 1/(Fintype.card (A i) : ℝ)
  let c (i : Fin b) : ℝ := (r i : ℝ)*((I i).card-r i) / ((I i).card*((I i).card-1))
  let p (i : Fin b) : ℝ := (r i : ℝ)/(I i).card
  let φ (i : Fin b) (X : A i) (a : B i) := blockBit i X a.val - p i
  let e (i : Fin b) : B i ≃ I i :=
    Equiv.subtypeEquivRight fun a => (mem_balanced_block_iff hb a i).symm
  have hcard (i : Fin b) : Fintype.card (B i) = (I i).card :=
    (Fintype.card_congr (e i)).trans (Fintype.card_coe _)
  have hr (i : Fin b) : 0 < r i ∧ r i < (I i).card := by
    rw [show (I i).card = balancedPart m b i from balanced_block_card m b hb i]
    exact ⟨(balanced_slice_fractions hlarge hhalf i).1,(balanced_slice_fractions hlarge hhalf i).2.1⟩
  have hc (i : Fin b) : 0 ≤ c i := by
    have h₁ : (1 : ℝ) < (I i).card := by exact_mod_cast (show 1 < (I i).card by obtain ⟨h₁,h₂⟩ := hr i; omega)
    have h₂ : (r i : ℝ) ≤ (I i).card := by exact_mod_cast (hr i).2.le
    unfold c
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₂))
      (mul_nonneg (by positivity) (by linarith))
  have hcov (i : Fin b) (u v : B i) :
      (∑ X : A i, μ i X * (φ i X u * φ i X v)) = c i * centeringKernel u v := by
    let f (X : Finset (Fin m)) : ℝ :=
      ((if u.val ∈ X then 1 else 0)-p i)*((if v.val ∈ X then 1 else 0)-p i)
    change (∑ X : A i, μ i X * f X.val) = _
    unfold μ
    rw [← mul_sum,one_div,← div_eq_inv_mul,Fintype.card_coe,Finset.sum_coe_sort]
    have hsize : 1 < (I i).card := by obtain ⟨h₁,h₂⟩ := hr i; omega
    have h := centered_bit_covariance (hr i).2.le hsize (e i u) (e i v)
    have hK : centeringKernel (e i u) (e i v) = centeringKernel u v := by
      simp [centeringKernel,hcard,(e i).injective.eq_iff]
    have hu : (e i u).val = u.val := rfl
    have hv : (e i v).val = v.val := rfl
    rw [hK,hu,hv] at h
    simpa [smean_eq,f,p,c,A] using h
  let a (f : ∀ i, B i) := coeff (univ.image (fun i => (f i).val))
  have henergy := tensor_feature_energy_many μ φ
    (fun (_ : Fin b) => centeringKernel) (fun _ => centering_kernel_symmetric)
    (fun _ => centering_kernel_idempotent) c hc hcov a
  have hweights (X : BlockRows m k b hb) :
      (∏ i, μ i (X i)) = 1/(Fintype.card (BlockRows m k b hb) : ℝ) := by
    unfold μ
    rw [show Fintype.card (BlockRows m k b hb) = ∏ i, Fintype.card (A i) from Fintype.card_pi,
      Nat.cast_prod]
    simp only [one_div,prod_inv_distrib]
  have hproj (X : BlockRows m k b hb) :
      (∑ Y : BlockRows m k b hb, tensorKernel (balancedProjectionKernel (k := k) hb) X Y *
        (∑ J ∈ (assembleBlockRow Y).val.powersetCard b, coeff J)) =
        ∑ f : ∀ i, B i, a f * ∏ i, φ i (X i) (f i) := by
    have he (U : Finset (Fin m)) :
        (∑ J ∈ (univ : Finset (Fin m)).powersetCard b, coeff J * sub J U) =
          ∑ J ∈ U.powersetCard b, coeff J := by
      simp only [sub,mul_ite,mul_one,mul_zero,← sum_filter]
      congr 1
      ext J
      simp [mem_powersetCard,and_comm]
    simpa only [he,balanced_block_card,φ,p,I,r,a] using
      (balanced_homogeneous_projection hb hlarge hhalf coeff X)
  have haSum : (∑ f : ∀ i, B i, (a f)^2) ≤
      ∑ J ∈ (univ : Finset (Fin m)).powersetCard b, (coeff J)^2 := by
    let sel (f : ∀ i, B i) := univ.image (fun i => (f i).val)
    have hinj : Function.Injective sel := fun f g h =>
      (blockTransversalEquiv (balancedBlockIndex m b hb)).injective (Subtype.ext h)
    have hsel (f : ∀ i, B i) : (sel f).card = b := by
      unfold sel
      rw [card_image_of_injective _ (fun i j h => (f i).property.symm.trans
        ((congrArg (balancedBlockIndex m b hb) h).trans (f j).property)),card_univ,Fintype.card_fin]
    have hsub : (univ.image sel) ⊆ (univ : Finset (Fin m)).powersetCard b := by
      intro J hJ
      obtain ⟨f,_,rfl⟩ := mem_image.mp hJ
      exact mem_powersetCard.mpr ⟨subset_univ _,hsel f⟩
    change (∑ f : ∀ i, B i, (coeff (sel f))^2) ≤ _
    have he : (∑ J ∈ univ.image sel, (coeff J)^2) = ∑ f : ∀ i, B i, (coeff (sel f))^2 :=
      sum_image (g := sel) (f := fun J => (coeff J)^2) hinj.injOn
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg hsub fun J _ _ => sq_nonneg _
  have hscale : (∏ i, c i) ≤ (2*((k : ℝ)/m))^b := by
    simpa only [c,r,I,balanced_block_card] using balanced_covariance_scale (b := b) hlarge hhalf
  have hn : ∑ J ∈ (univ : Finset (Fin m)).powersetCard b, (coeff J)^2 ≥ 0 :=
    sum_nonneg fun _ _ => sq_nonneg _
  dsimp only
  simp_rw [hproj]
  let v (X : BlockRows m k b hb) := (∑ f : ∀ i, B i, a f * ∏ i, φ i (X i) (f i))^2
  have he : (𝔼 X : BlockRows m k b hb, v X) = ∑ X, (∏ i, μ i (X i))*v X := by
    rw [expect_eq_sum_div_card,card_univ,div_eq_inv_mul,mul_sum]
    exact sum_congr rfl fun X _ => by rw [hweights X,one_div]
  change (𝔼 X : BlockRows m k b hb, v X) ≤ _
  rw [he]
  refine henergy.trans ((mul_le_mul_of_nonneg_left haSum
    (prod_nonneg fun i _ => hc i)).trans ((mul_le_mul_of_nonneg_right hscale hn).trans ?_))
  have hHm := harmonic_scale_lower (m := m) (k := k) (j := b)
    (by omega) hhalf (by omega)
  have hcardU : (univ : Finset (Fin m)).card = m := by simp
  have hfull := slice_harmonic_array_exact_moment (I := (univ : Finset (Fin m)))
    (k := k) (j := b) (by omega) (by omega) ha
  rw [hfull]
  simp only [card_univ,Fintype.card_fin,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  calc
    _ = (16 : ℝ)^b * (((k : ℝ)/m)/8)^b := by rw [← mul_pow]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hHm (by positivity)

end WindowSlices
