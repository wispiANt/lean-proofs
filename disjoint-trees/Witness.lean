module
public import Gluing
@[expose] public noncomputable section
namespace Shore
open exteriorPower Module Set
variable {F V Y : Type*} [Field F] [AddCommGroup V] [Module F V]
  {p q : ℕ} (v : Y → V)

/-- A family of ordered column images. We allow collisions in the
description: every colliding tuple maps to zero. -/
def space (F : Type*) [Field F] [Module F V] (v : Y → V)
    (P : (Fin p → Y) → Prop) : Submodule F (⋀[F]^p V) :=
  Submodule.span F {x | ∃ a, P a ∧ x = ιMulti F p (v ∘ a)}

lemma generator {P : (Fin p → Y) → Prop} {a} (ha : P a) :
    ιMulti F p (v ∘ a) ∈ space F v P :=
  Submodule.subset_span ⟨a,ha,rfl⟩

lemma space_mono {P Q : (Fin p → Y) → Prop} (h : ∀ a, P a → Q a) :
    space F v P ≤ space F v Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact generator _ (h a ha)

lemma collision (a : Fin p → Y) (h : ¬ Function.Injective a) :
    ιMulti F p (v ∘ a) = 0 :=
  AlternatingMap.map_eq_zero_of_not_injective _ _ fun he =>
    h fun _ _ e => he (congrArg v e)

lemma nonzero_copy {P : (Fin p → Y) → Prop} (h : space F v P ≠ ⊥) :
    ∃ a, P a ∧ Function.Injective a := by
  by_contra! hn
  apply h
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact collision v a (hn a ha)

lemma append_wedge (a : Fin p → Y) (b : Fin q → Y) :
    wedge F V p q (ιMulti F p (v ∘ a)) (ιMulti F q (v ∘ b)) =
      ιMulti F (p+q) (v ∘ Fin.append a b) := by
  have eq : v ∘ Fin.append a b = Fin.append (v ∘ a) (v ∘ b) := by
    funext i
    cases i using Fin.addCases <;> simp
  apply Subtype.ext
  change (ιMulti F p (v ∘ a)).val * (ιMulti F q (v ∘ b)).val = _
  rw [eq,ιMulti_apply_coe,ιMulti_apply_coe,ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]

theorem space_glue {P : (Fin p → Y) → Prop} {Q : (Fin q → Y) → Prop}
    {R : (Fin (p+q) → Y) → Prop}
    (h : ∀ a b, P a → Q b → Function.Injective (Fin.append a b) → R (Fin.append a b))
    (x) (hx : x ∈ space F v P) (y) (hy : y ∈ space F v Q) :
    wedge F V p q x y ∈ space F v R := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ _ h₁
    | mem y hy =>
      obtain ⟨b,hb,rfl⟩ := hy
      rw [append_wedge]
      by_cases hi : Function.Injective (Fin.append a b)
      · exact generator _ (h a b ha hb hi)
      · rw [collision _ _ hi]
        exact Submodule.zero_mem _

end Shore
