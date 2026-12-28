module

public import Chord.VertexDirection
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! The active inequalities at an interior-quota vertex must span
the full space of weights and quota. -/

namespace Chord

open Finset

theorem quotaVertex_active_card {ι : Type*} [Fintype ι]
    (accepted : Finset (Finset ι)) {w : ι → ℝ} {b : ℝ}
    (hx : (w,b) ∈ (quotaPolytope accepted).extremePoints ℝ)
    (hb₀ : 0 < b) (hb₁ : b < (Fintype.card ι : ℝ)) :
    Fintype.card ι + 1 ≤
      (univ.filter (fun i => w i = 0 ∨ w i = 1)).card +
      (accepted.filter (fun A => (∑ i ∈ A, w i) = b)).card := by
  classical
  let E := univ.filter (fun i => w i = 0 ∨ w i = 1)
  let T := accepted.filter (fun A => (∑ i ∈ A, w i) = b)
  let A : ((ι → ℝ) × ℝ) →ₗ[ℝ] ((E → ℝ) × (T → ℝ)) :=
    { toFun := fun uv => (fun i => uv.1 i, fun S => (∑ i ∈ S.val, uv.1 i) - uv.2)
      map_add' := by
        intro uv u'v'
        apply Prod.ext
        · rfl
        · funext S
          change _ = _
          simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, sum_add_distrib]
          ring
      map_smul' := by
        intro r uv
        apply Prod.ext
        · rfl
        · funext S
          change (∑ i ∈ S.val, r*uv.1 i)-r*uv.2 = r*((∑ i ∈ S.val, uv.1 i)-uv.2)
          rw [← mul_sum, mul_sub] }
  have hinj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    refine le_antisymm ?_ bot_le
    rintro ⟨u,v⟩ huv
    by_contra hn
    have ha : A (u,v) = 0 := huv
    have he (i : ι) (hi : w i = 0 ∨ w i = 1) : u i = 0 := by
      have hnE : i ∈ E := mem_filter.mpr ⟨mem_univ i, hi⟩
      exact congrArg (fun g : (E → ℝ) × (T → ℝ) => g.1 ⟨i,hnE⟩) ha
    have ht (S : Finset ι) (hS : S ∈ accepted) (heq : (∑ i ∈ S, w i) = b) :
        (∑ i ∈ S, u i) = v := by
      have hnT : S ∈ T := mem_filter.mpr ⟨hS, heq⟩
      have hz := congrArg (fun g : (E → ℝ) × (T → ℝ) => g.2 ⟨S,hnT⟩) ha
      exact sub_eq_zero.mp hz
    have hv : b = 0 ∨ b = (Fintype.card ι : ℝ) → v = 0 := by
      rintro (h | h)
      · exact False.elim (hb₀.ne' h)
      · exact False.elim (hb₁.ne h)
    exact (not_extreme_of_active_direction accepted hx.1 he hv ht hn) hx
  have hr := A.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_coe] at hr
  exact hr

end Chord
