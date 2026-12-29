module

public import GeneralPosition.Placed

@[expose] public section

open Matrix
namespace Cascade.Failure
open Generic
noncomputable section

variable {d r k : ℕ} {f : Failure d r k} {J : Finset f.Slot}
  (e : f.V ≃ₗ[ℝ] (↥(Jᶜ) → ℝ)) (p : Params f.Slot ↥f.U)
  (l : Option ↥J ≃ ↥f.U) (lab : f.Slot → ↥f.U)
  (hl : ∀ j : ↥J, lab j.val = l (some j))
  (a : ↥J → Fin r) (b : Fin r) (w : f.Slot → ℝ)

include hl in
theorem expand_columns (s : f.Slot) :
    (matrix J Sigma.fst lab p a *ᵥ w) s =
      (∑ j : ↥J, w j.val * offer J Sigma.fst p (l (some j)) (a j) s) +
      ∑ j ∈ Jᶜ, w j * p.1 s j := by
  change (∑ j, matrix J Sigma.fst lab p a s j * w j) = _
  rw [← Finset.sum_add_sum_compl J,← Finset.sum_coe_sort]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro j _
    simp [matrix,Degree.assign,j.property,hl j,mul_comm]
  · exact Finset.sum_congr rfl fun j hj => by
      simp [matrix,Degree.assign,Finset.mem_compl.mp hj,mul_comm]

include hl in
theorem deleted_stack_zero (h : f.NoMotion (decode e p))
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (he : matrix J Sigma.fst lab p a *ᵥ w = -offer J Sigma.fst p (l none) b) :
    ∀ j ∈ Jᶜ, w j = 0 := by
  let _ := f.finite.fintype
  let g : Option ↥J → Fin r := fun u => u.elim b a
  let c : Option ↥J → ℝ := fun u => u.elim 1 (fun j => w j.val)
  have hn (u) : 0 ≤ c u := by cases u with
    | none => exact zero_le_one
    | some j => exact hw _ j.property
  have hx : ∀ j ∈ Jᶜ, -w j = 0 := by
    refine no_placement e p h (g ∘ l.symm) (c ∘ l.symm) (fun _ => hn _) (fun j => -w j) ?_
    intro s
    rw [← Equiv.sum_comp l, Fintype.sum_option]
    simp only [Function.comp_apply,Equiv.symm_apply_apply,neg_mul,Finset.sum_neg_distrib]
    have hz := congrFun he s
    rw [expand_columns p l lab hl, Pi.neg_apply] at hz
    change _ = 1 * offer J Sigma.fst p (l none) b s +
      ∑ j : ↥J, w j.val * offer J Sigma.fst p (l (some j)) (a j) s
    rw [one_mul]
    linarith
  exact fun j hj => neg_eq_zero.mp (hx j hj)


def Dependence [Fintype ↥f.U] (q : Data f.V ↥f.U f.E) (b : Fin r) (u : ↥f.U → ℝ) : Prop :=
  (∀ j, 0 ≤ u j) ∧ ∑ j, u j • q.1 b (q.2 j) = 0

include hl in
theorem deleted_weights (h : f.NoMotion (decode e p))
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (he : matrix J Sigma.fst lab p a *ᵥ w = -offer J Sigma.fst p (l none) b) :
    (decode e p).1 b ((decode e p).2 (l none)) +
      ∑ j : ↥J, (if a j = b then w j.val else 0) •
        (decode e p).1 b ((decode e p).2 (l (some j))) = 0 := by
  apply (f.rowCoords b).injective
  funext i
  rw [map_add,map_sum,map_zero,Pi.add_apply,
    Pi.zero_apply,Finset.sum_apply]
  have hz := congrFun he ⟨b,i⟩
  rw [expand_columns p l lab hl, Pi.neg_apply, Finset.sum_eq_zero
    (s := Jᶜ) (fun j hj => by rw [deleted_stack_zero e p l lab hl a b w h hw he j hj,zero_mul]),
    add_zero] at hz
  rw [add_eq_zero_iff_neg_eq]
  refine Eq.trans ?_ (hz.symm.trans ?_)
  · simp [offer,offer_apply]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j = b
    · simp [hj,offer,offer_apply]
    simp [hj,Ne.symm hj,offer]

include hl in
theorem deleted_relation [Fintype ↥f.U] (h : f.NoMotion (decode e p))
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (he : matrix J Sigma.fst lab p a *ᵥ w = -offer J Sigma.fst p (l none) b) :
    ∃ u, Dependence (f := f) (decode e p) b u ∧ u (l none) = 1 := by
  let c : Option ↥J → ℝ := fun o => o.elim 1 (fun j => if a j = b then w j.val else 0)
  have hn (o) : 0 ≤ c o := by
    cases o with
    | none => exact zero_le_one
    | some j => exact ite_nonneg (hw j.val j.property) le_rfl
  refine ⟨c ∘ l.symm, ⟨fun j => hn _, ?_⟩,by simp [c]⟩
  rw [← Equiv.sum_comp l,Fintype.sum_option]
  simpa [c] using deleted_weights e p l lab hl a b w h hw he

theorem generic_relation [Fintype ↥f.U] (hn : J.card+1 = f.U.ncard)
    (h : f.NoMotion (decode e p)) (hc : Complete J Sigma.fst p) (b : Fin r) :
    ∃ u, Dependence (f := f) (decode e p) b u ∧ u ≠ 0 := by
  classical
  let _ : Nonempty (Fin r) := ⟨b⟩
  let l : Option ↥J ≃ ↥f.U := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,hn])
  let lab := fun j => if h : j ∈ J then l (some ⟨j,h⟩) else l none
  have hl (j : ↥J) : lab j.val = l (some j) := by simp [lab]
  have hi : Set.InjOn lab ↑J := by
    intro i hi j hj he
    rw [hl ⟨i,hi⟩,hl ⟨j,hj⟩] at he
    exact congrArg Subtype.val (Option.some.inj (l.injective he))
  let z := -offer J Sigma.fst p (l none) b
  obtain ⟨a,hd,hw⟩ := hc.cover J Sigma.fst lab hi z
  let M := matrix J Sigma.fst lab p a
  have he : M *ᵥ (M⁻¹ *ᵥ z) = z := by
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  obtain ⟨u,hu,ho⟩ := deleted_relation e p l lab hl a b (M⁻¹ *ᵥ z) h hw he
  exact ⟨u,hu,fun hz => by simp [hz] at ho⟩


/-- A nonzero nonnegative dependence persists in the limit because its
coefficients can be normalized on a compact sphere. -/
theorem relation (f : Failure d r k) [Fintype ↥f.U] (i : Fin r) :
    ∃ u, Dependence (f := f) f.data i u ∧ u ≠ 0 := by
  classical
  by_contra! h
  have hc : IsClosed {z : Data f.V ↥f.U f.E × (↥f.U → ℝ) |
      Dependence (f := f) z.1 i z.2} := by
    unfold Dependence
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · exact isClosed_le (f := fun _ => (0 : ↥f.U → ℝ)) continuous_const continuous_snd
    apply isClosed_eq _ continuous_const
    apply continuous_finsetSum
    intro j _
    fun_prop
  have hs := stable_homogeneous (Dependence (f := f) · i ·) hc (by
    intro q w hw t ht
    refine ⟨fun j => mul_nonneg ht.le (hw.1 j), ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,hw.2,smul_zero]) h
  obtain ⟨J,hJ,hcJ⟩ := f.frame_exists
  let e : f.V ≃ₗ[ℝ] (↥(Jᶜ) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [f.vdim,Module.finrank_pi,Fintype.card_coe,hJ])
  obtain ⟨p,hp,hm,hg⟩ := generic_near e hJ _ hs
  obtain ⟨u,hu,hne⟩ := generic_relation e p hcJ hm hg i
  exact hne (hp u hu)

end
end Cascade.Failure
