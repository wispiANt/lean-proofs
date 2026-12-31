module
public import OneSymbol.Ideal

@[expose] public noncomputable section
namespace OneSymbol
open Finset Module

variable {n k : ℕ} {K : Type} [Field K]

def degree (S : Finset (Fin n)) : Fin (n+1) :=
  ⟨Sᶜ.card, by rw [card_compl,Fintype.card_fin]; omega⟩

def part (P : Submodule K (Coeff K n)) (d : Fin (n+1)) :
    Submodule K (Coeff K n) where
  carrier := {f | f ∈ P ∧ ∀ S, degree S ≠ d → f S = 0}
  zero_mem' := ⟨P.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun {x y} hx hy => ⟨P.add_mem hx.1 hy.1, fun S h => by
    simp [hx.2 S h, hy.2 S h]⟩
  smul_mem' := fun a x hx => ⟨P.smul_mem a hx.1, fun S h => by simp [hx.2 S h]⟩

theorem sum_part (P : Submodule K (Coeff K n)) :
    ∑ d, finrank K (part P d) ≤ finrank K P := by
  let f : (∀ d, part P d) →ₗ[K] P :=
    { toFun y := ⟨∑ d, (y d).val, P.sum_mem fun d _ => (y d).property.1⟩
      map_add' := by intros; apply Subtype.ext; simp [sum_add_distrib]
      map_smul' := by intros; apply Subtype.ext; simp [Finset.smul_sum] }
  rw [← finrank_pi_fintype]
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro y hy
  funext d
  apply Subtype.ext
  funext S
  by_cases h : degree S = d
  · have hsum : (∑ e, (y e).val) = 0 := congrArg Subtype.val hy
    have he := congrFun hsum S
    erw [Finset.sum_apply, sum_eq_single_of_mem d (mem_univ _) (fun e _ hne =>
      (y e).property.2 S (by rw [h]; exact Ne.symm hne))] at he
    exact he
  exact (y d).property.2 S h

end OneSymbol
