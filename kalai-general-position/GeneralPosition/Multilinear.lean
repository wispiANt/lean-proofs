module

public import GeneralPosition.Freeze

@[expose] public section

open Matrix
namespace Cascade.Generic
noncomputable section
variable {I B L : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype L] [DecidableEq L] {J : Finset I} (block : I → B)
    (p : Params I L) (l : Order J L) (s : Signs J B)

def replace (p : Params I L) (t : L) (v : I → ℝ) : Params I L :=
  (p.1,Function.update p.2 t v)

omit [Fintype L] [DecidableEq L] in
theorem frozen_congr {q : Params I L} (h : p.1 = q.1)
    (hv : ∀ u, u ≠ l none → ∀ i ∈ Jᶜ, p.2 u i = q.2 u i) :
    frozen block l s p = frozen block l s q := by
  apply Finset.sum_congr rfl
  intro a _
  suffices minor block p l a = minor block q l a by rw [this]
  ext i j
  by_cases hj : j ∈ J
  · simp only [minor,matrix,Degree.assign,of_apply,dite_eq_left hj,offer,h]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hv _ (by simp [labels,hj]) k hk]
  simp [minor,matrix,Degree.assign,hj,h]

omit [Fintype L] [Fintype B] in
theorem minor_replace (a : ↥J → B) (j : ↥J) (v : I → ℝ) :
    minor block (replace p (l (some j)) v) l a =
      (minor block p l a).updateCol j.val
        (offer J block (replace p (l (some j)) v) (l (some j)) (a j)) := by
  ext i k
  by_cases hk : k = j.val
  · subst k
    simp [minor,matrix,Degree.assign]
  rw [Matrix.updateCol_ne hk]
  by_cases h : k ∈ J
  · have hn : (⟨k,h⟩ : ↥J) ≠ j := fun he => hk (congrArg Subtype.val he)
    simp [minor,matrix,Degree.assign,h,offer,replace,labels,hn]
  simp [minor,matrix,Degree.assign,h,replace]

omit [Fintype L] in
theorem frozen_linear (t : L) (ht : t ≠ l none) :
    ∃ F : (I → ℝ) →ₗ[ℝ] ℝ, ∀ v, frozen block l s (replace p t v) = F v := by
  obtain ⟨o,rfl⟩ := l.surjective t
  cases o with
  | none => contradiction
  | some j =>
    let M := minor block p l
    let D (a : ↥J → B) : (I → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => ((M a).updateCol j.val x).det
        map_add' := det_updateCol_add _ _
        map_smul' := fun c x => det_updateCol_smul _ _ c x }
    let H (a : ↥J → B) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun v => offer J block (replace p (l (some j)) v) (l (some j)) (a j)
        map_add' := by
          intro x y
          ext i
          simp [offer,replace,add_mul,Finset.sum_add_distrib,ite_add_ite]
        map_smul' := by
          intro c x
          ext i
          simp [offer,replace,mul_assoc,Finset.mul_sum,mul_ite] }
    refine ⟨∑ a, factor (s a) • (D a).comp (H a), fun v => ?_⟩
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [minor_replace]; rfl

variable (S : Order J L → Signs J B) (t : L)

def total (p : Params I L) :=
  ∑ l : Order J L with l none = t, frozen block l (S l) p

theorem total_congr {q : Params I L} (h : p.1 = q.1)
    (hv : ∀ u, u ≠ t → ∀ i ∈ Jᶜ, p.2 u i = q.2 u i) :
    total block S t p = total block S t q := by
  apply Finset.sum_congr rfl
  intro l hl
  apply frozen_congr _ _ _ _ h
  rwa [(Finset.mem_filter.mp hl).2]

theorem total_linear (u : L) (hu : u ≠ t) :
    ∃ F : (I → ℝ) →ₗ[ℝ] ℝ, ∀ v, total block S t (replace p u v) = F v := by
  let T := Finset.univ.filter fun l : Order J L => l none = t
  have he (l : ↥T) := frozen_linear block p l.val (S l.val) u
    (by rwa [(Finset.mem_filter.mp l.property).2])
  choose F hF using he
  refine ⟨∑ l, F l, fun v => ?_⟩
  unfold total
  rw [← Finset.sum_coe_sort,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun l _ => hF l v

theorem total_poly : LinePoly (total block S t) :=
  LinePoly.sum _ _ fun l => frozen_poly block l (S l)

theorem total_basis {K : Type} [Fintype K] (v : K → I → ℝ)
    (hv : ∀ w : I → ℝ, ∃ c : K → ℝ, ∀ i ∈ Jᶜ, w i = (∑ k, c k • v k) i)
    (hn : total block S t p ≠ 0) (D : Finset L) (ht : t ∉ D) :
    ∃ q : Params I L, q.1 = p.1 ∧ total block S t q ≠ 0 ∧
      ∀ u ∈ D, ∃ k, q.2 u = v k := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨p,rfl,hn,by simp⟩
  | @insert u D hu ih =>
    obtain ⟨ht',ht⟩ := not_or.mp (mt Finset.mem_insert.mpr ht)
    obtain ⟨q,hq,hnq,hd⟩ := ih ht
    obtain ⟨c,hc⟩ := hv (q.2 u)
    obtain ⟨F,hF⟩ := total_linear block q S t u (Ne.symm ht')
    have he : total block S t q = ∑ k, c k * F (v k) := by
      rw [total_congr block q S t (q := replace q u (∑ k, c k • v k)) rfl ?_,hF,map_sum]
      · simp
      intro x _ i hi
      by_cases hx : x = u
      · simpa [replace,hx] using hc i hi
      simp [replace,hx]
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he ▸ hnq :
      ∑ k, c k * F (v k) ≠ 0)
    refine ⟨replace q u (v k),hq,by rw [hF]; exact right_ne_zero_of_mul hk,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨k,by simp [replace]⟩
    have hne : x ≠ u := fun h => hu (h ▸ hx)
    simpa [replace,hne] using hd x hx

end
end Cascade.Generic
