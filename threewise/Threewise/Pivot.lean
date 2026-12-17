module

public import Mathlib.Algebra.Field.ZMod
public import Threewise.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

public section
namespace Threewise
open scoped BigOperators
open Finset
variable {n : ℕ}

theorem pivots (V : Submodule (ZMod 2) (Cube n)) :
    ∃ J : Finset (Fin n), J.card ≤ Module.finrank (ZMod 2) (Cube n ⧸ V) ∧
      ∀ x : Cube n, ∃ v : V, ∀ i ∉ J, v.val i = x i := by
  classical
  let b := Pi.basisFun (ZMod 2) (Fin n)
  let f := V.mkQ ∘ b
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) f
  let := Fintype.ofInjective a ha
  let J := univ.image a
  refine ⟨J, card_image_le.trans ?_, fun x => ?_⟩
  · rw [card_univ]
    exact hli.fintype_card_le_finrank
  have hx : V.mkQ x ∈ Submodule.span (ZMod 2) (Set.range (f ∘ a)) := by
    rw [hspan, show Set.range f = V.mkQ '' Set.range b from Set.range_comp _ _,
      ← Submodule.map_span, b.span_eq]
    exact ⟨x, trivial, rfl⟩
  have aux : ∀ z ∈ Submodule.span (ZMod 2) (Set.range (f ∘ a)),
      ∃ y : Cube n, V.mkQ y = z ∧ ∀ i ∉ J, y i = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl⟩ := hz
      refine ⟨b (a k), rfl, fun i hi => ?_⟩
      have h : i ≠ a k := by rintro rfl; exact hi (mem_image_of_mem a (mem_univ _))
      simp [b, Pi.single_eq_of_ne h]
    | zero => exact ⟨0, map_zero _, fun i _ => rfl⟩
    | add u v _ _ hu hv =>
      obtain ⟨y,rfl,hy⟩ := hu
      obtain ⟨w,rfl,hw⟩ := hv
      exact ⟨y+w, map_add _ _ _, fun i hi => by simp [hy i hi, hw i hi]⟩
    | smul r z _ hz =>
      obtain ⟨y,rfl,hy⟩ := hz
      exact ⟨r • y, map_smul _ _ _, fun i hi => by simp [hy i hi]⟩
  obtain ⟨y,hy,hy'⟩ := aux _ hx
  have h : x-y ∈ V := (Submodule.Quotient.mk_eq_zero V).mp
    (show V.mkQ (x-y) = 0 by rw [map_sub, hy, sub_self])
  exact ⟨⟨x-y,h⟩, fun i hi => by simp [hy' i hi]⟩

theorem affine_bound {X : Family n} (hX : Up X) (V : Submodule (ZMod 2) (Cube n))
    [Fintype V] (x : Cube n) :
    ∃ J : Finset (Fin n), J.card ≤ Module.finrank (ZMod 2) (Cube n ⧸ V) ∧
      (𝔼 v : V, ind X (x + v.val)) ≤ dens (sect X J 1) := by
  classical
  obtain ⟨J,hJ,h⟩ := pivots V
  refine ⟨J,hJ,?_⟩
  let F := ind (sect X J 1)
  have he : ∀ y : Cube n, (𝔼 v : V, ind X (x + v.val)) ≤ 𝔼 v : V, F (y + v.val) := by
    intro y
    obtain ⟨w,hw⟩ := h (x-y)
    have eq : (𝔼 v : V, F (y + v.val)) = 𝔼 v : V, F (y + (w+v).val) :=
      Fintype.expect_equiv (Equiv.addLeft w).symm _ _ (fun v => by simp)
    rw [eq]
    apply expect_le_expect
    intro v _
    by_cases hv : x + v.val ∈ X
    · have hm : fixBits J 1 (y + (w+v).val) ∈ X := by
        apply hX _ hv
        intro i hi
        by_cases hj : i ∈ J
        · simp [fixBits,hj]
        · simpa [fixBits,hj,hw i hj,← add_assoc] using hi
      simp only [ind,F,sect,mem_filter,mem_univ,true_and,hv,hm,ite_true,le_refl]
    · simp [ind,F,hv]; split <;> norm_num
  have hav := expect_le_expect (s := univ) (fun y _ => he y)
  rw [Fintype.expect_const, expect_comm] at hav
  have et (v : V) : (𝔼 y, F (y + v.val)) = dens (sect X J 1) :=
    Fintype.expect_equiv (Equiv.addRight v.val) _ _ (fun _ => rfl)
  simp_rw [et, Fintype.expect_const] at hav
  exact hav
end Threewise
