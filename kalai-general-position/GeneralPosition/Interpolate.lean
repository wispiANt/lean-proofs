module

public import GeneralPosition.Row

@[expose] public section

open Finset Module
namespace Cascade
noncomputable section
variable {α V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {v : α → V} {P A : Finset α} {u p : α → ℝ}

omit [FiniteDimensional ℝ V] in
theorem residual_sum (z : V →ₗ[ℝ] ℝ) (p : α → ℝ)
    (hr : ∑ y ∈ A, u y • v y = 0) :
    ∑ y ∈ A, u y * (p y - z (v y)) = ∑ y ∈ A, u y * p y := by
  have he := congrArg z hr
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
  simp only [mul_sub,sum_sub_distrib,he,sub_zero]

theorem UniformRow.interpolate (h : UniformRow v P) (ha : A ⊆ P)
    (hs : A.card = finrank ℝ V + 1)
    (hw : ∀ y ∈ A, 0 < u y) (hr : ∑ y ∈ A, u y • v y = 0)
    (ht : ∑ y ∈ A, u y * p y = 0) :
    ∃ z : V →ₗ[ℝ] ℝ, ∀ y ∈ A, z (v y) = p y := by
  classical
  obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < A.card by omega)
  let D := A.erase a
  have hd : D.card = finrank ℝ V := by simp [D,card_erase_of_mem ha',hs]
  have hi := h D ((erase_subset a A).trans ha) hd.le
  have htop : Submodule.span ℝ (Set.range fun y : ↥D => v y.val) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((linearIndependent_iff_card_eq_finrank_span.mp hi).symm.trans
      ((Fintype.card_coe _).trans hd))
  let B := Basis.mk hi htop.ge
  let z := B.constr ℝ (fun y => p y.val)
  have he (y) (hy : y ∈ A) (hn : y ≠ a) : z (v y) = p y := by
    let i : ↥D := ⟨y,mem_erase.mpr ⟨hn,hy⟩⟩
    have hb : B i = v y := Basis.mk_apply _ _ _
    rw [← hb]
    exact B.constr_basis ℝ (fun y => p y.val) i
  refine ⟨z,fun y hy => ?_⟩
  by_cases hy' : y = a
  · subst y
    have hz := (residual_sum z p hr).trans ht
    rw [sum_eq_single_of_mem a ha' (fun b hb hn => by simp [he b hb hn])] at hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hw a ha').ne')).symm
  exact he y hy hy'

def CoveredPrices (v : α → V) (P : Finset α) (p : α → ℝ) :=
  ∀ B ⊆ P, Circuit v B → ∃ w : α → ℝ, (∀ i ∈ B, 0 < w i) ∧
    ∑ i ∈ B, w i • v i = 0 ∧ 0 ≤ ∑ i ∈ B, w i * p i

theorem UniformRow.price_form (h : UniformRow v P) (ha : A ⊆ P)
    (hs : A.card = finrank ℝ V + 1)
    (hw : ∀ y ∈ A, 0 < u y) (hr : ∑ y ∈ A, u y • v y = 0)
    (ht : ∑ y ∈ A, u y * p y = 0) (hp : CoveredPrices v P p) :
    ∃ z : V →ₗ[ℝ] ℝ, ∀ y ∈ P, z (v y) ≤ p y := by
  classical
  obtain ⟨z,hz⟩ := h.interpolate ha hs hw hr ht
  refine ⟨z,fun y hy => ?_⟩
  have hv : UniformRow v (insert y A) :=
    fun B hb => h B (hb.trans (insert_subset hy ha))
  obtain ⟨B,hB,hyB,hc⟩ := hv.through (subset_insert _ _) ⟨hs,u,hw,hr⟩ y (mem_insert_self ..)
  obtain ⟨w,hpos,hrel,hle⟩ := hp B (hB.trans (insert_subset hy ha)) hc
  rw [← residual_sum z p hrel,sum_eq_single_of_mem y hyB (fun i hi hn => by
    simp [hz i ((mem_insert.mp (hB hi)).resolve_left hn)])] at hle
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hle (hpos y hyB))

omit [FiniteDimensional ℝ V] in
theorem price_equality (z : V →ₗ[ℝ] ℝ)
    (hw : ∀ y ∈ A, 0 < u y) (hr : ∑ y ∈ A, u y • v y = 0)
    (ht : ∑ y ∈ A, u y * p y = 0) (hz : ∀ y ∈ A, z (v y) ≤ p y) :
    ∀ y ∈ A, z (v y) = p y := by
  have he := (sum_eq_zero_iff_of_nonneg
    (fun y hy => mul_nonneg (hw y hy).le (sub_nonneg.mpr (hz y hy)))).mp
      ((residual_sum z p hr).trans ht)
  exact fun y hy => (sub_eq_zero.mp ((mul_eq_zero.mp (he y hy)).resolve_left (hw y hy).ne')).symm

end
end Cascade
