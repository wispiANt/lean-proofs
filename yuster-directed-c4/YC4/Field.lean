module

public import YC4.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! Field setup, Vandermonde independence, and uniqueness of labels. -/

namespace YusterC4

open Finset
open scoped Classical

/-- The choices of §1 exist (a linear `ℓ` with `ℓ 1 = 1`; `3t ≤ q - 1` nonzero parameters). -/
theorem setup_nonempty : Nonempty Setup := by
  classical
  obtain ⟨ell, hell⟩ := Module.Projective.exists_dual_eq_one (ZMod 5) (one_ne_zero : (1 : F) ≠ 0)
  have hc : Fintype.card {x : F // x ≠ 0} = 15624 := by
    rw [Fintype.card_subtype_compl (· = (0 : F)), Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, GaloisField.card 5 6 (by decide)]
    decide
  let e : Par ≃ {x : F // x ≠ 0} := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨⟨ell, hell, fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun i => (e i).property⟩⟩

/-- `|F| = 5^6`. -/
theorem fieldCard : FieldCard := by
  unfold FieldCard
  rw [← Nat.card_eq_fintype_card, GaloisField.card 5 6 (by decide)]
  decide

/-- `|B| = 5^5` (a fibre of the surjective linear map `ℓ`). -/
theorem bCard (σ : Setup) : BCard σ := by
  classical
  let e : F ≃ ZMod 5 × ↥(Bset σ.ell) :=
    { toFun := fun x => (σ.ell x, ⟨x - (σ.ell x - 1) • (1 : F), by
        simp [Bset, σ.ell_one, smul_eq_mul]⟩)
      invFun := fun y => (y.2 : F) + (y.1 - 1) • (1 : F)
      left_inv := fun x => sub_add_cancel _ _
      right_inv := by
        intro ⟨a, y⟩
        have hy : σ.ell (y : F) = 1 := (mem_filter.mp y.property).2
        have h : σ.ell ((y : F) + (a - 1) • (1 : F)) = a := by
          simp [hy, σ.ell_one, smul_eq_mul, sub_eq_add_neg, add_left_comm]
        refine Prod.ext h (Subtype.ext ?_)
        change (y : F) + (a - 1) • (1 : F) -
          (σ.ell ((y : F) + (a - 1) • (1 : F)) - 1) • (1 : F) = (y : F)
        rw [h, add_sub_cancel_right] }
  have hc := Fintype.card_congr e
  rw [show Fintype.card F = q from fieldCard, Fintype.card_prod, ZMod.card, Fintype.card_coe] at hc
  unfold BCard b
  unfold q at hc
  omega

/-- Columns `v(a_i, 1)` of at most 12 distinct nonzero parameters are independent
(Vandermonde times `∏ a_i`). -/
theorem indep (σ : Setup) : Indep σ := by
  classical
  intro A c hA h i hi
  let e : Fin A.card ≃ ↥A := A.equivFin.symm
  let f : Fin A.card → F := fun j => σ.par (e j).val
  let v : Fin A.card → F := fun j => c (e j).val * f j
  have hf : Function.Injective f := σ.par_inj.comp (Subtype.val_injective.comp e.injective)
  have hv : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf (by
    intro k
    have hk := congrFun h (Fin.castLE hA k)
    simp only [Finset.sum_apply, Pi.zero_apply, gen, Fin.val_castLE] at hk
    rw [← Finset.sum_coe_sort A, ← e.sum_comp] at hk
    simpa only [v, f, pow_succ', mul_assoc] using hk)
  have hz := congrFun hv (e.symm ⟨i, hi⟩)
  have hz' : c i * σ.par i = 0 := by simpa [v, f] using hz
  exact (mul_eq_zero.mp hz').resolve_right (σ.par_ne i)

private noncomputable def labelCoeff (A : Finset Lab) (i : Par) : F :=
  ∑ p ∈ A.filter (fun p => p.1 = i), p.2

private theorem labelCoeff_mem (σ : Setup) {A : Finset Lab} (hA : Adm σ A)
    {p : Lab} (hp : p ∈ A) : labelCoeff A p.1 = p.2 := by
  classical
  have hfilter : A.filter (fun q => q.1 = p.1) = {p} := by
    ext q
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hq, he⟩ => hA.2.2 hq hp he, fun he => he.symm ▸ ⟨hp, rfl⟩⟩
  rw [labelCoeff, hfilter, sum_singleton]

private theorem labelCoeff_absent {A : Finset Lab} {i : Par} (hi : i ∉ A.image Prod.fst) :
    labelCoeff A i = 0 := by
  classical
  apply sum_eq_zero
  intro p hp
  obtain ⟨hm, he⟩ := mem_filter.mp hp
  exact (hi (he ▸ mem_image_of_mem Prod.fst hm)).elim

private theorem lsum_by_param (σ : Setup) (A : Finset Lab) (I : Finset Par)
    (hI : A.image Prod.fst ⊆ I) : lsum σ A = ∑ i ∈ I, gen (σ.par i) (labelCoeff A i) := by
  classical
  funext k
  simp only [lsum, Finset.sum_apply, gen, labelCoeff, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun p hp => hI (mem_image_of_mem _ hp))]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

private theorem labels_subset_of_coeff_eq (σ : Setup) {A B : Finset Lab}
    (hA : Adm σ A) (hB : Adm σ B)
    (h : ∀ i ∈ A.image Prod.fst, labelCoeff A i = labelCoeff B i) : A ⊆ B := by
  classical
  intro p hp
  have he := h p.1 (mem_image_of_mem _ hp)
  rw [labelCoeff_mem σ hA hp] at he
  by_cases hi : p.1 ∈ B.image Prod.fst
  · obtain ⟨p', hp', hf⟩ := mem_image.mp hi
    rw [← hf, labelCoeff_mem σ hB hp'] at he
    simpa only [Prod.ext hf.symm he] using hp'
  · rw [labelCoeff_absent hi] at he
    exact (one_ne_zero ((hA.2.1 p hp).symm.trans (by simp [he]))).elim

private theorem ell_labelCoeff (σ : Setup) {A : Finset Lab} (hA : Adm σ A) (i : Par) :
    σ.ell (labelCoeff A i) = if i ∈ A.image Prod.fst then 1 else 0 := by
  classical
  split_ifs with hi
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    rw [labelCoeff_mem σ hA hp, hA.2.1 p hp]
  · rw [labelCoeff_absent hi, map_zero]

/-- Label facts (compare coefficients on at most six parameters; apply `ℓ`). -/
theorem labelFacts (σ : Setup) : LabelFacts σ := by
  classical
  have compare (A B : Finset Lab) (hA : Adm σ A) (hB : Adm σ B) :
      ∃ I : Finset Par, A.image Prod.fst ⊆ I ∧ B.image Prod.fst ⊆ I ∧ I.card ≤ 12 ∧
        lsum σ A = ∑ i ∈ I, gen (σ.par i) (labelCoeff A i) ∧
        lsum σ B = ∑ i ∈ I, gen (σ.par i) (labelCoeff B i) := by
    let I := A.image Prod.fst ∪ B.image Prod.fst
    have hI : I.card ≤ 12 := by
      calc
        I.card ≤ (A.image Prod.fst).card + (B.image Prod.fst).card := card_union_le _ _
        _ ≤ A.card + B.card := Nat.add_le_add card_image_le card_image_le
        _ ≤ 12 := by have := hA.1; have := hB.1; omega
    exact ⟨I, subset_union_left, subset_union_right, hI,
      lsum_by_param σ A I subset_union_left, lsum_by_param σ B I subset_union_right⟩
  constructor
  · intro A B hA hB h
    obtain ⟨I, hAI, hBI, hI, hAs, hBs⟩ := compare A B hA hB
    have hz : ∑ i ∈ I, gen (σ.par i) (labelCoeff A i - labelCoeff B i) = 0 := by
      have he : lsum σ A - lsum σ B = 0 := sub_eq_zero.mpr h
      rw [hAs, hBs, ← sum_sub_distrib] at he
      funext k
      simpa only [Finset.sum_apply, gen, sub_mul, Pi.sub_apply, Pi.zero_apply] using congrFun he k
    have hc i hi := sub_eq_zero.mp (indep σ I _ hI hz i hi)
    exact Subset.antisymm (labels_subset_of_coeff_eq σ hA hB (fun i hi => hc i (hAI hi)))
      (labels_subset_of_coeff_eq σ hB hA (fun i hi => (hc i (hBI hi)).symm))
  · intro A B hA hB h
    obtain ⟨I, hAI, hBI, hI, hAs, hBs⟩ := compare A B hA hB
    have hz : ∑ i ∈ I, gen (σ.par i) (labelCoeff A i + labelCoeff B i) = 0 := by
      rw [hAs, hBs, ← sum_add_distrib] at h
      funext k
      simpa only [Finset.sum_apply, gen, add_mul, Pi.add_apply, Pi.zero_apply] using congrFun h k
    have hc i hi := congrArg σ.ell (indep σ I _ hI hz i hi)
    have absent (i : Par) (hi : i ∈ I) : i ∉ A.image Prod.fst ∧ i ∉ B.image Prod.fst := by
      have he := hc i hi
      rw [map_add, map_zero, ell_labelCoeff σ hA, ell_labelCoeff σ hB] at he
      by_cases ha : i ∈ A.image Prod.fst <;> by_cases hb : i ∈ B.image Prod.fst
      · exact ((show (1 + 1 : ZMod 5) ≠ 0 by decide) (by simpa [ha, hb] using he)).elim
      · simp [ha, hb] at he
      · simp [ha, hb] at he
      · exact ⟨ha, hb⟩
    constructor
    · apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hi := mem_image_of_mem Prod.fst hp
      exact (absent p.1 (hAI hi)).1 hi
    · apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hi := mem_image_of_mem Prod.fst hp
      exact (absent p.1 (hBI hi)).2 hi

#print axioms setup_nonempty
#print axioms fieldCard
#print axioms bCard
#print axioms indep
#print axioms labelFacts

end YusterC4
