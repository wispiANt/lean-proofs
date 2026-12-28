module

public import Joined.InteriorTensorEnergy
public import Joined.InteriorTransversal

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

variable {I Θ : Type*} [DecidableEq I] [Fintype I] [DecidableEq Θ] [Fintype Θ]
variable {A : I → Type*} [∀ i, Fintype (A i)]

private theorem card_transversal_choices (block : Θ → I) (f : ∀ i, {a : Θ // block a = i}) :
    (univ.image (fun i => (f i).val)).card = Fintype.card I := by
  rw [card_image_of_injective,card_univ]
  intro i j hij
  exact (f i).property.symm.trans ((congrArg block hij).trans (f j).property)

private theorem unique_fiber_filter (block : Θ → I) (J : Finset Θ)
    (i : I) {a : Θ} (ha : a ∈ J ∧ block a = i)
    (hu : ∀ b, b ∈ J ∧ block b = i → b = a) :
    J.filter (fun b => block b = i) = {a} := by
  ext b
  rw [mem_filter,mem_singleton]
  exact ⟨hu b,fun h => h.symm ▸ ha⟩

/-- The projection of a homogeneous array after conditioning on the blocks.
Nontransversals disappear and the retained label bits are centered. -/
theorem tensor_project_homogeneous (block : Θ → I)
    (bit : ∀ i, A i → Θ → ℝ) (K : ∀ i, A i → A i → ℝ) (p : I → ℝ)
    (hzero : ∀ i (x : A i), ∑ y, K i x y = 0)
    (hbit : ∀ i (x : A i) (a : Θ), block a = i →
      (∑ y, K i x y * bit i y a) = bit i x a - p i)
    (coeff : Finset Θ → ℝ) (x : ∀ i, A i) :
    (∑ y, tensorKernel K x y *
      (∑ J ∈ univ.powersetCard (Fintype.card I), coeff J * blockMonomial block J bit y)) =
      ∑ f : ∀ i, {a : Θ // block a = i},
        coeff (univ.image fun i => (f i).val) * ∏ i, (bit i (x i) (f i).val - p i) := by
  classical
  let Jset := (univ : Finset Θ).powersetCard (Fintype.card I)
  let good (J : Finset Θ) := ∀ i, ∃! a, a ∈ J ∧ block a = i
  let T (J : Finset Θ) := ∑ y, tensorKernel K x y * blockMonomial block J bit y
  have hT (J) (hJ : J ∈ Jset) (hn : ¬ good J) : T J = 0 := by
    have hmiss : ∃ i, ∀ a ∈ J, block a ≠ i := by
      by_contra! hh
      obtain ⟨pick,hpick⟩ := transversal_of_hits_all block J (mem_powersetCard.mp hJ).2 hh
      apply hn
      intro i
      have h (a) : a ∈ J ∧ block a = i ↔ a = pick i := by
        exact (mem_filter (s := J) (p := fun a => block a = i) (a := a)).symm.trans
          (by rw [hpick i,mem_singleton])
      exact ⟨pick i, (h _).mpr rfl, fun a ha => (h a).mp ha⟩
    obtain ⟨i,hi⟩ := hmiss
    exact tensor_kills_missing_block block J bit K hzero x hi
  have hfilter : Jset.filter good = univ.filter good := by
    ext J
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · exact And.right
    · intro hJ
      let f := (blockTransversalEquiv block).symm ⟨J,hJ⟩
      have he : univ.image (fun i => (f i).val) = J :=
        congrArg Subtype.val ((blockTransversalEquiv block).apply_symm_apply ⟨J,hJ⟩)
      exact ⟨mem_powersetCard.mpr ⟨subset_univ _,he ▸ card_transversal_choices block f⟩,hJ⟩
  have hreg (f : ∀ i, {a : Θ // block a = i}) :
      T (univ.image fun i => (f i).val) = ∏ i, (bit i (x i) (f i).val - p i) := by
    have hs := ((blockTransversalEquiv block) f).property
    have hp (i : I) : (univ.image fun j => (f j).val).filter (fun a => block a = i) =
        {(f i).val} := by
      apply unique_fiber_filter block _ _ ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(f i).property⟩
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha.1
      have hji : j = i := (f j).property.symm.trans ha.2
      rw [hji]
    exact tensor_centers_transversal block _ bit K p _ hp
      (fun i x' => hbit i x' (f i).val (f i).property) x
  calc
    _ = ∑ J ∈ Jset, coeff J * T J := by
      simp only [T,Jset,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun J _ => sum_congr rfl fun y _ => by ring
    _ = ∑ J ∈ Jset.filter good, coeff J * T J := by
      symm
      exact sum_subset (filter_subset _ _) fun J hJ hn => by
        rw [hT J hJ (fun hg => hn (mem_filter.mpr ⟨hJ,hg⟩)),mul_zero]
    _ = _ := by
      rw [hfilter,← sum_attach]
      let e : (univ.filter good : Finset (Finset Θ)) ≃
          {J : Finset Θ // good J} := Equiv.subtypeEquivRight fun J => by simp
      rw [show (∑ J ∈ (univ.filter good : Finset (Finset Θ)).attach, coeff J.val * T J.val) =
        ∑ J : (univ.filter good : Finset (Finset Θ)), coeff J.val * T J.val by simp]
      exact Fintype.sum_equiv (e.trans (blockTransversalEquiv block).symm) _ _ fun J => by
        obtain ⟨f,rfl⟩ := (e.trans (blockTransversalEquiv block).symm).symm.surjective J
        have hJ : ((e.trans (blockTransversalEquiv block).symm).symm f).val =
            univ.image (fun i => (f i).val) := rfl
        rw [hJ,Equiv.apply_symm_apply,hreg]

/-- Conditional energy bound for the projected homogeneous array. The
bound uses the squared norm of the entire array, including labels omitted
by the transversal projection. -/
theorem tensor_project_homogeneous_energy (block : Θ → I)
    (bit : ∀ i, A i → Θ → ℝ) (K : ∀ i, A i → A i → ℝ) (p : I → ℝ)
    (hzero : ∀ i (x : A i), ∑ y, K i x y = 0)
    (hbit : ∀ i (x : A i) (a : Θ), block a = i →
      (∑ y, K i x y * bit i y a) = bit i x a - p i)
    (μ : ∀ i, A i → ℝ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (C : ∀ i, {a : Θ // block a = i} → {a : Θ // block a = i} → ℝ)
    (hsym : ∀ i a b, C i a b = C i b a)
    (hidem : ∀ i a d, (∑ b, C i a b * C i b d) = C i a d)
    (hcov : ∀ i a d,
      (∑ x : A i, μ i x * ((bit i x a.val-p i)*(bit i x d.val-p i))) = c i * C i a d)
    (coeff : Finset Θ → ℝ) :
    (∑ x, (∏ i, μ i (x i)) * (∑ y, tensorKernel K x y *
      (∑ J ∈ univ.powersetCard (Fintype.card I), coeff J * blockMonomial block J bit y))^2) ≤
      (∏ i, c i) * ∑ J ∈ univ.powersetCard (Fintype.card I), (coeff J)^2 := by
  classical
  let B (i : I) := {a : Θ // block a = i}
  let select (f : ∀ i, B i) := univ.image (fun i => (f i).val)
  let φ (i : I) (x : A i) (a : B i) := bit i x a.val - p i
  simp_rw [tensor_project_homogeneous block bit K p hzero hbit]
  change (∑ x : ∀ i, A i, (∏ i, μ i (x i)) *
    (∑ f : ∀ i, B i, coeff (select f) * ∏ i, φ i (x i) (f i))^2) ≤ _
  refine (tensor_feature_energy_many (A := A) (B := B) μ φ
    C hsym hidem c hc hcov (fun f => coeff (select f))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hc i)
  have hinj : Function.Injective select := by
    intro f g he
    exact (blockTransversalEquiv block).injective (Subtype.ext he)
  have hs : (univ.image select) ⊆ (univ : Finset Θ).powersetCard (Fintype.card I) := by
    intro J hJ
    obtain ⟨f,_,rfl⟩ := mem_image.mp hJ
    exact mem_powersetCard.mpr ⟨subset_univ _,card_transversal_choices block f⟩
  have he : (∑ J ∈ univ.image select, (coeff J)^2) = ∑ f : ∀ i, B i, (coeff (select f))^2 :=
    sum_image (g := select) (f := fun J => (coeff J)^2) hinj.injOn
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hs fun J _ _ => sq_nonneg _

end WindowSlices
