module

public import GeneralPosition.Frame

@[expose] public section

open Set Module Matrix
namespace Cascade.Failure
open Generic
noncomputable section
variable {d r k : ℕ} {f : Failure d r k}

theorem NoMotion.sum_zero {p : Data f.V ↥f.U f.E} (h : f.NoMotion p)
    [Fintype ↥f.U] (a : ↥f.U → Fin r) (w : ↥f.U → ℝ) (hw : ∀ l, 0 ≤ w l) (z : f.V)
    (hz : ∀ i, p.1 i z = ∑ l, if a l = i then w l • p.1 i (p.2 l) else 0) :
    z = 0 := by
  classical
  let J := fun i => {u | ∃ hu : u ∈ f.U, a ⟨u,hu⟩ = i}
  have hj (i) : J i ⊆ f.U := fun _ hu => hu.choose
  have hd : Pairwise (Function.onFun Disjoint J) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro u ⟨hu,he⟩ ⟨_,he'⟩
    exact hij (he.symm.trans he')
  let _ : ∀ i, Fintype ↥(J i) := fun i => (f.finite.subset (hj i)).fintype
  refine h J hj hd (z,fun i u => w (inclusion (hj i) u)) (fun i => ⟨fun _ => hw _, ?_⟩)
  change p.1 i z = _
  rw [hz]
  symm
  refine Fintype.sum_of_injective (inclusion (hj i)) (inclusion_injective _) _ _ ?_ ?_
  · intro l hl
    have hn : a l ≠ i := fun he => hl ⟨⟨l.val,l.property,he⟩,rfl⟩
    simp [hn]
  · intro u
    obtain ⟨_,he⟩ := u.property
    have he' : a (inclusion (hj i) u) = i := he
    simp [he']

variable {J : Finset f.Slot} (e : f.V ≃ₗ[ℝ] (↥(Jᶜ) → ℝ))

theorem decode_apply (p : Params f.Slot ↥f.U) (i : Fin r) (z : f.V)
    (a : Fin (rowRank (f.A i))) :
    f.rowCoords i ((decode e p).1 i z) a = ∑ j : ↥(Jᶜ), e z j * p.1 ⟨i,a⟩ j.val := by
  rw [decoded]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem offer_apply (p : Params f.Slot ↥f.U) (i : Fin r) (l : ↥f.U)
    (a : Fin (rowRank (f.A i))) :
    f.rowCoords i ((decode e p).1 i ((decode e p).2 l)) a =
      ∑ j ∈ Jᶜ, p.2 l j * p.1 ⟨i,a⟩ j := by
  rw [decode_apply]
  change ∑ j : ↥(Jᶜ), e (e.symm _) j * _ = _
  simp only [e.apply_symm_apply]
  exact Finset.sum_coe_sort _ (fun j => p.2 l j * p.1 ⟨i,a⟩ j)

theorem no_placement [Fintype ↥f.U] (p : Params f.Slot ↥f.U)
    (h : f.NoMotion (decode e p)) (a : ↥f.U → Fin r) (w : ↥f.U → ℝ)
    (hw : ∀ l, 0 ≤ w l) (v : f.Slot → ℝ)
    (hv : ∀ s, ∑ j ∈ Jᶜ, v j * p.1 s j =
      ∑ l, w l * offer J Sigma.fst p l (a l) s) :
    ∀ j ∈ Jᶜ, v j = 0 := by
  let z := e.symm fun j => v j.val
  have hz : z = 0 := by
    apply h.sum_zero a w hw
    intro i
    apply (f.rowCoords i).injective
    funext u
    rw [decode_apply,map_sum,Finset.sum_apply]
    simp only [z,e.apply_symm_apply]
    refine (Finset.sum_coe_sort Jᶜ (fun j => v j * p.1 ⟨i,u⟩ j)).trans
      ((hv ⟨i,u⟩).trans (Finset.sum_congr rfl fun l _ => ?_))
    by_cases he : a l = i
    · simp [he,offer,map_smul,offer_apply]
    simp [offer,he,Ne.symm he]
  intro j hj
  have he := congrArg e hz
  simp only [z,e.apply_symm_apply,map_zero] at he
  exact congrFun he ⟨j,hj⟩

end
end Cascade.Failure
