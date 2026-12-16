module

public import FT.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

@[expose] public section

/-! Incidence counts and transitivity on disjoint pairs of subspaces. -/
noncomputable section

open Module Finset
open scoped Classical
namespace FT
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {a b k : ℕ}

theorem exists_rank_le (A : Submodule K V) (h : k ≤ finrank K A) :
    ∃ B : Submodule K V, B ≤ A ∧ finrank K B = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
  refine ⟨(Submodule.span K (Set.range v)).map A.subtype, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hv, Fintype.card_fin]

theorem gr_nonempty (hk : k ≤ finrank K V) : Nonempty (Gr K V k) := by
  obtain ⟨B, _, hB⟩ := exists_rank_le (⊤ : Submodule K V) (k := k) (by simpa)
  exact ⟨B, hB⟩

variable [FiniteDimensional K V]

theorem extend_space_iso {A B : Submodule K V} (f : A ≃ₗ[K] B) :
    ∃ e : V ≃ₗ[K] V, ∀ x : A, e x = (f x : V) := by
  obtain ⟨C, hC⟩ := A.exists_isCompl
  obtain ⟨D, hD⟩ := B.exists_isCompl
  have hCD : finrank K C = finrank K D := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    have := Submodule.finrank_add_eq_of_isCompl hD
    have := f.finrank_eq
    omega
  let g := LinearEquiv.ofFinrankEq C D hCD
  refine ⟨(A.prodEquivOfIsCompl C hC).symm ≪≫ₗ f.prodCongr g ≪≫ₗ B.prodEquivOfIsCompl D hD, ?_⟩
  intro x
  simp [Submodule.coe_prodEquivOfIsCompl']

omit [FiniteDimensional K V] in
private theorem map_eq_of_extension {A B : Submodule K V} (f : A ≃ₗ[K] B)
    (e : V ≃ₗ[K] V) (he : ∀ x : A, e x = (f x : V)) :
    A.map e.toLinearMap = B := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change e (⟨x,hx⟩ : A).val ∈ B
    rw [he]
    exact Subtype.property _
  · intro hy
    refine ⟨(f.symm ⟨y,hy⟩).val, Subtype.property _, ?_⟩
    change e _ = y
    rw [he, f.apply_symm_apply]

theorem aut_exists {A B : Submodule K V} (hd : finrank K A = finrank K B) :
    ∃ e : V ≃ₗ[K] V, A.map e.toLinearMap = B := by
  let f := LinearEquiv.ofFinrankEq A B hd
  obtain ⟨e, he⟩ := extend_space_iso f
  exact ⟨e, map_eq_of_extension f e he⟩

private def pairIso (A S : Submodule K V) (h : Disjoint A S) :=
  LinearEquiv.ofInjective (A.subtype.coprod S.subtype) (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range,
      Submodule.ker_subtype, Submodule.ker_subtype, Submodule.prod_bot]
    rwa [Submodule.range_subtype, Submodule.range_subtype])

theorem aut_exists_pair {A S A' S' : Submodule K V}
    (hA : finrank K A = finrank K A') (hS : finrank K S = finrank K S')
    (h : Disjoint A S) (h' : Disjoint A' S') :
    ∃ e : V ≃ₗ[K] V, A.map e.toLinearMap = A' ∧ S.map e.toLinearMap = S' := by
  let f := LinearEquiv.ofFinrankEq A A' hA
  let g := LinearEquiv.ofFinrankEq S S' hS
  let u := pairIso A S h
  let v := pairIso A' S' h'
  obtain ⟨e, he⟩ := extend_space_iso (u.symm ≪≫ₗ f.prodCongr g ≪≫ₗ v)
  have hs (x : A) (y : S) : e ((x : V) + y) = (f x : V) + g y := by
    have hh := he (u (x,y))
    simp only [LinearEquiv.trans_apply, u.symm_apply_apply, LinearEquiv.prodCongr_apply] at hh
    exact hh
  refine ⟨e, map_eq_of_extension f e ?_, map_eq_of_extension g e ?_⟩
  · intro x
    simpa using hs x 0
  · intro y
    simpa using hs 0 y

def grAut (e : V ≃ₗ[K] V) (k : ℕ) : Equiv.Perm (Gr K V k) where
  toFun A := ⟨A.val.map e.toLinearMap, (e.finrank_map_eq A.val).trans A.property⟩
  invFun B := ⟨B.val.map e.symm.toLinearMap, (e.symm.finrank_map_eq B.val).trans B.property⟩
  left_inv A := by
    apply Subtype.ext
    change (A.val.map e.toLinearMap).map e.symm.toLinearMap = A.val
    rw [Submodule.map_equiv_eq_comap_symm e.symm, LinearEquiv.symm_symm]
    exact (Submodule.orderIsoMapComap e).symm_apply_apply A.val
  right_inv B := by
    apply Subtype.ext
    change (B.val.map e.symm.toLinearMap).map e.toLinearMap = B.val
    rw [Submodule.map_equiv_eq_comap_symm e.symm, LinearEquiv.symm_symm]
    exact (Submodule.orderIsoMapComap e).apply_symm_apply B.val

variable [Fintype K]

theorem gr_card_pos (hk : k ≤ finrank K V) : 0 < Fintype.card (Gr K V k) := by
  let := gr_nonempty hk
  exact Fintype.card_pos

theorem incidence_uniform (A A' : Submodule K V) (k : ℕ)
    (hd : finrank K A = finrank K A') :
    (star k A).card = (star k A').card := by
  obtain ⟨e, he⟩ := aut_exists hd
  refine card_equiv (grAut e k) fun B => ?_
  simp only [star, mem_filter, mem_univ, true_and, ← he]
  exact (Submodule.orderIsoMapComap e).le_iff_le.symm

theorem incidence_uniform_inside (C A A' : Submodule K V) (k : ℕ)
    (hAC : A ≤ C) (hAC' : A' ≤ C) (hd : finrank K A = finrank K A') :
    (univ.filter (fun B : Gr K V k => A ≤ B.val ∧ B.val ≤ C)).card =
      (univ.filter (fun B : Gr K V k => A' ≤ B.val ∧ B.val ≤ C)).card := by
  have hu (S : Submodule K V) (h : S ≤ C) :
      (S.comap C.subtype).map C.subtype = S := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr h]
  have hr : finrank K (A.comap C.subtype) = finrank K (A'.comap C.subtype) := by
    rw [← Submodule.finrank_map_subtype_eq C (A.comap _),
      ← Submodule.finrank_map_subtype_eq C (A'.comap _), hu _ hAC, hu _ hAC', hd]
  obtain ⟨f,hf⟩ := aut_exists hr
  obtain ⟨e,he⟩ := extend_space_iso f
  have hC := map_eq_of_extension f e he
  have hA : A.map e.toLinearMap = A' := by
    have heq : e.toLinearMap.comp C.subtype = C.subtype.comp f.toLinearMap := by
      exact LinearMap.ext he
    calc
      _ = ((A.comap C.subtype).map C.subtype).map e.toLinearMap := by rw [hu _ hAC]
      _ = A' := by rw [← Submodule.map_comp, heq, Submodule.map_comp, hf, hu _ hAC']
  refine card_equiv (grAut e k) fun B => ?_
  simp only [mem_filter, mem_univ, true_and]
  let E := Submodule.orderIsoMapComap e
  change A ≤ B.val ∧ B.val ≤ C ↔ A' ≤ E B.val ∧ E B.val ≤ C
  exact and_congr (E.le_iff_le.symm.trans (by rw [show E A = A' from hA]))
    (E.le_iff_le.symm.trans (by rw [show E C = C from hC]))

omit [Fintype K] [FiniteDimensional K V] in
private theorem aut_disjoint (e : V ≃ₗ[K] V) (A B : Submodule K V) :
    Disjoint A B ↔ Disjoint (A.map e.toLinearMap) (B.map e.toLinearMap) := by
  let E := Submodule.orderIsoMapComap e
  change Disjoint A B ↔ Disjoint (E A) (E B)
  rw [disjoint_iff, disjoint_iff, ← E.map_inf, map_eq_bot_iff E]

theorem disj_card_eq (A A' : Gr K V a) (b : ℕ) :
    (neighbors b A.val).card = (neighbors b A'.val).card := by
  obtain ⟨e, he⟩ := aut_exists (A.property.trans A'.property.symm)
  refine card_equiv (grAut e b) fun B => ?_
  simp only [neighbors, mem_filter, mem_univ, true_and, ← he]
  exact aut_disjoint e _ _

theorem disj_card_pos (A : Gr K V a) (h : a + b ≤ finrank K V) :
    0 < (neighbors b A.val).card := by
  obtain ⟨D,hD⟩ := A.val.exists_isCompl
  have hd := Submodule.finrank_add_eq_of_isCompl hD
  rw [A.property] at hd
  obtain ⟨B, hB, hr⟩ := exists_rank_le D (k := b) (by omega)
  exact card_pos.mpr ⟨⟨B,hr⟩, mem_filter.mpr ⟨mem_univ _, hD.disjoint.mono_right hB⟩⟩

theorem disj_contains_card_eq (A A' : Gr K V a) (b : ℕ) {S S' : Submodule K V}
    (hs : finrank K S = finrank K S') (h : Disjoint A.val S) (h' : Disjoint A'.val S') :
    ((neighbors b A.val).filter (fun B => S ≤ B.val)).card =
      ((neighbors b A'.val).filter (fun B => S' ≤ B.val)).card := by
  obtain ⟨e, he, he'⟩ := aut_exists_pair (A.property.trans A'.property.symm) hs h h'
  refine card_equiv (grAut e b) fun B => ?_
  simp only [neighbors, mem_filter, mem_univ, true_and, ← he, ← he']
  exact and_congr (aut_disjoint e _ _) (Submodule.orderIsoMapComap e).le_iff_le.symm

theorem inside_card (A : Submodule K V) (k : ℕ) :
    (inside k A).card = Fintype.card (Gr K A k) := by
  rw [← Finset.card_univ]
  symm
  refine card_bij (fun B _ => ⟨B.val.map A.subtype,
    (A.finrank_map_subtype_eq _).trans B.property⟩) ?_ ?_ ?_
  · intro B _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  · intro B _ D _ he
    exact Subtype.ext (Submodule.map_injective_of_injective A.subtype_injective
      (congrArg Subtype.val he))
  · intro B hb
    have hB := (mem_filter.mp hb).2
    have hmap : (B.val.comap A.subtype).map A.subtype = B.val := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hB]
    refine ⟨⟨B.val.comap A.subtype, ?_⟩, mem_univ _, Subtype.ext hmap⟩
    rw [← A.finrank_map_subtype_eq, hmap, B.property]

theorem gr_one_card (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    (Fintype.card (Gr K V 1) : ℝ) = qnum (Fintype.card K) (finrank K V) := by
  let : Finite V := Module.finite_of_finite K
  have h := Projectivization.card' K V
  rw [Module.natCard_eq_pow_finrank (K := K),
    Nat.card_congr (Projectivization.equivSubmodule K V), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at h
  have hq : (1 : ℝ) < Fintype.card K := by linarith [card_ge_two K]
  have hr := congrArg (fun n : ℕ => (n : ℝ)) h
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (Fintype.card_pos (α := K)),
    Nat.cast_one] at hr
  rw [qnum, eq_div_iff (sub_ne_zero.mpr hq.ne')]
  exact eq_sub_iff_add_eq.mpr hr.symm

theorem points_card (A : Submodule K V) :
    ((inside 1 A).card : ℝ) = qnum (Fintype.card K) (finrank K A) := by
  rw [inside_card, gr_one_card]

theorem points_sum (A : Submodule K V) :
    (∑ P : Gr K V 1, if P.val ≤ A then (1 : ℝ) else 0) =
      qnum (Fintype.card K) (finrank K A) := by
  rw [← sum_filter, ← points_card]
  simp [inside]

/-- Double count incident pairs of a point and a subspace. -/
theorem dens_star (P : Submodule K V) (hP : finrank K P = 1) (hk : k ≤ finrank K V) :
    dens (star k P) = qnum (Fintype.card K) k / qnum (Fintype.card K) (finrank K V) := by
  have hq : (1 : ℝ) < Fintype.card K := by linarith [card_ge_two K]
  have hn : 0 < finrank K V := by have := P.finrank_le; omega
  have hv : (0 : ℝ) < Fintype.card (Gr K V k) := by exact_mod_cast gr_card_pos hk
  rw [dens, div_eq_div_iff hv.ne' (qnum_pos hq hn).ne']
  calc
    _ = ∑ Q : Gr K V 1, ∑ A : Gr K V k, if Q.val ≤ A.val then (1 : ℝ) else 0 := by
      have hc (Q : Gr K V 1) : (∑ A : Gr K V k, if Q.val ≤ A.val then (1 : ℝ) else 0) =
          (star k P).card := by
        rw [← sum_filter, ← incidence_uniform Q.val P k (Q.property.trans hP.symm)]
        simp [star]
      simp_rw [hc]
      simp [gr_one_card, mul_comm]
    _ = _ := by
      rw [sum_comm]
      simp_rw [points_sum, show ∀ A : Gr K V k, finrank K A.val = k from fun A => A.property]
      simp [mul_comm]

/-- Passage to annihilators as a bijection on ranks. -/
def annGr (hk : k ≤ finrank K V) : Gr K V k ≃ Gr K (Dual K V) (finrank K V - k) where
  toFun A := ⟨A.val.dualAnnihilator, by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq A.val
    rw [A.property] at this
    omega⟩
  invFun B := ⟨B.val.dualCoannihilator, by
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq B.val
    rw [B.property] at this
    omega⟩
  left_inv _ := Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv _ := Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq

theorem dens_inside (D : Submodule K V) (hD : finrank K D + 1 = finrank K V)
    (hk : k ≤ finrank K V) :
    dens (inside k D) = qnum (Fintype.card K) (finrank K V - k) /
      qnum (Fintype.card K) (finrank K V) := by
  have hA : finrank K D.dualAnnihilator = 1 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq D
    omega
  have hc : (inside k D).card = (star (finrank K V - k) D.dualAnnihilator).card := by
    refine card_equiv (annGr hk) fun B => ?_
    simp only [inside, star, mem_filter, mem_univ, true_and]
    exact Subspace.dualAnnihilator_le_dualAnnihilator_iff.symm
  have hd := dens_star D.dualAnnihilator hA (k := finrank K V - k)
    (by rw [Subspace.dual_finrank_eq]; omega)
  rw [Subspace.dual_finrank_eq] at hd
  rw [dens, hc, Fintype.card_congr (annGr hk)]
  exact hd

end FT
