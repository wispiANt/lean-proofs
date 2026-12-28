module

public import Joined.Tree.RepartitionPrivateSampling

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- Restricting independent uniform seeds to any collection of
distinct addresses gives independent uniform seeds at those
addresses. -/
theorem repartition_uniform_seed_restriction {ι κ Ω : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype Ω] [Nonempty Ω]
    (e : ι ↪ κ) (F : (ι → Ω) → ℝ) :
    (𝔼 s : κ → Ω, F (s ∘ e)) = 𝔼 s : ι → Ω, F s := by
  classical
  let P (i : κ) := i ∈ Set.range e
  let emb : ι ≃ {i // P i} := Equiv.ofInjective e e.injective
  let inv := Equiv.arrowCongr emb.symm (Equiv.refl Ω)
  let E : (κ → Ω) ≃ (ι → Ω) × ({i // ¬P i} → Ω) :=
    (Equiv.piEquivPiSubtypeProd P (fun _ => Ω)).trans (Equiv.prodCongr inv (Equiv.refl _))
  calc
    _ = 𝔼 x : (ι → Ω) × ({i // ¬P i} → Ω), F x.1 :=
      Fintype.expect_equiv E _ _ (fun x => rfl)
    _ = _ := by
      rw [← univ_product_univ,expect_product]
      simp only [Fintype.expect_const]

end WindowTree
