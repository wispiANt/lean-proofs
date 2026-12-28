module

public import Mathlib.Data.Finset.Card
public import Joined.InteriorTensorProjection

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

variable {I Θ : Type*} [DecidableEq I] [Fintype I] [DecidableEq Θ]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- A monomial restricted to a block product factors according to the labels
in each block. -/
noncomputable def blockMonomial (block : Θ → I) (J : Finset Θ)
    (bit : ∀ i, A i → Θ → ℝ) (x : ∀ i, A i) : ℝ :=
  ∏ i, ∏ a ∈ J.filter (fun a => block a = i), bit i (x i) a

/-- A monomial missing an active block is killed by conditional projection. -/
theorem tensor_kills_missing_block (block : Θ → I) (J : Finset Θ)
    (bit : ∀ i, A i → Θ → ℝ) (K : ∀ i, A i → A i → ℝ)
    (hzero : ∀ i (x : A i), ∑ y, K i x y = 0)
    (x : ∀ i, A i) {i : I} (hi : ∀ a ∈ J, block a ≠ i) :
    ∑ y, tensorKernel K x y * blockMonomial block J bit y = 0 := by
  rw [show (∑ y, tensorKernel K x y * blockMonomial block J bit y) =
    ∏ j, ∑ y : A j, K j (x j) y * ∏ a ∈ J.filter (fun a => block a = j), bit j y a from
      tensor_kernel_product_score K (fun j y => ∏ a ∈ J.filter (fun a => block a = j), bit j y a) x]
  have he : J.filter (fun a => block a = i) = ∅ := by
    ext a
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun h => hi a h.1 h.2
  apply prod_eq_zero (mem_univ i)
  simp [he,hzero]

/-- On a transversal monomial the block projection centers its single
selected label in each active block. -/
theorem tensor_centers_transversal (block : Θ → I) (J : Finset Θ)
    (bit : ∀ i, A i → Θ → ℝ) (K : ∀ i, A i → A i → ℝ) (p : I → ℝ)
    (pick : I → Θ) (hp : ∀ i, J.filter (fun a => block a = i) = {pick i})
    (hcenter : ∀ i (x : A i), (∑ y, K i x y * bit i y (pick i)) = bit i x (pick i) - p i)
    (x : ∀ i, A i) :
    (∑ y, tensorKernel K x y * blockMonomial block J bit y) =
      ∏ i, (bit i (x i) (pick i) - p i) := by
  have h := tensor_kernel_product_score K
    (fun j y => ∏ a ∈ J.filter (fun a => block a = j), bit j y a) x
  unfold blockMonomial
  rw [h]
  simp only [hp,prod_singleton,hcenter]

/-- A degree equal to the number of active blocks leaves no room for repeated
labels within a block once the monomial meets every block. -/
theorem transversal_of_hits_all (block : Θ → I) (J : Finset Θ)
    (hcard : J.card = Fintype.card I)
    (hhit : ∀ i, ∃ a ∈ J, block a = i) :
    ∃ pick : I → Θ, ∀ i, J.filter (fun a => block a = i) = {pick i} := by
  classical
  let toBlock (a : J) := block a.val
  have hsurj : Function.Surjective toBlock := by
    intro i
    obtain ⟨a,ha,hi⟩ := hhit i
    exact ⟨⟨a,ha⟩,hi⟩
  have hinj : Function.Injective toBlock :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by
      rw [Fintype.card_coe,hcard]))).mpr hsurj
  let e := Equiv.ofBijective toBlock ⟨hinj,hsurj⟩
  refine ⟨fun i => (e.symm i).val, fun i => ?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨hm,hb⟩ := mem_filter.mp ha
    have h' : e ⟨a,hm⟩ = e (e.symm i) := hb.trans (e.apply_symm_apply i).symm
    exact mem_singleton.mpr (congrArg (fun a : J => a.val) (e.injective h'))
  · intro ha
    obtain rfl := mem_singleton.mp ha
    exact mem_filter.mpr ⟨(e.symm i).property,e.apply_symm_apply i⟩

theorem transversal_choices_spec (block : Θ → I)
    (f : ∀ i, {a : Θ // block a = i}) (i : I) :
    ∃! a, a ∈ univ.image (fun j => (f j).val) ∧ block a = i := by
  refine ⟨(f i).val,⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(f i).property⟩,?_⟩
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha.1
  rw [(f j).property.symm.trans ha.2]

/-- Transversals can be indexed either as label sets or by their single
chosen label in each block. -/
noncomputable def blockTransversalEquiv (block : Θ → I) :
    (∀ i, {a : Θ // block a = i}) ≃
      {J : Finset Θ // ∀ i, ∃! a, a ∈ J ∧ block a = i} where
  toFun f := ⟨univ.image (fun i => (f i).val),transversal_choices_spec block f⟩
  invFun J i :=
    ⟨Classical.choose (J.property i), (Classical.choose_spec (J.property i)).1.2⟩
  left_inv f := by
    funext i
    apply Subtype.ext
    exact ((Classical.choose_spec (transversal_choices_spec block f i)).2
      _ ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(f i).property⟩).symm
  right_inv J := by
    apply Subtype.ext
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (Classical.choose_spec (J.property i)).1.1
    · intro ha
      refine mem_image.mpr ⟨block a,mem_univ _,?_⟩
      exact ((Classical.choose_spec (J.property (block a))).2 a ⟨ha,rfl⟩).symm

end WindowSlices
