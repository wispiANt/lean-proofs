module

public import Joined.Tree.RepartitionFreshOrder

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The two unexposed orders supply independent fresh rows given the
exposed assignments. The past observable may depend on both orders
through their exposed positions. -/
theorem private_fresh_order_product {m N k l : ℕ} (A B : Row m) (C D : Row N)
    (hB : B ∈ Aᶜ.powersetCard k) (hD : D ∈ Cᶜ.powersetCard l)
    (f : Equiv.Perm (Fin m) → Equiv.Perm (Fin N) → Row m → Row N → ℝ)
    (h₁ : ∀ π η : Equiv.Perm (Fin m), (∀ x ∈ A, η x = x) → ∀ ρ X Y, f (π*η) ρ X Y = f π ρ X Y)
    (h₂ : ∀ ρ η : Equiv.Perm (Fin N), (∀ y ∈ C, η y = y) → ∀ π X Y, f π (ρ*η) X Y = f π ρ X Y) :
    (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N), f π ρ (π • B) (ρ • D)) =
      𝔼 π : Equiv.Perm (Fin m), 𝔼 X ∈ (π • Aᶜ).powersetCard k,
        𝔼 ρ : Equiv.Perm (Fin N), 𝔼 Y ∈ (ρ • Cᶜ).powersetCard l, f π ρ X Y := by
  calc
    _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 X ∈ (π • Aᶜ).powersetCard k,
        𝔼 ρ : Equiv.Perm (Fin N), f π ρ X (ρ • D) :=
      private_fresh_order_disintegration A B hB
        (fun π X => 𝔼 ρ : Equiv.Perm (Fin N), f π ρ X (ρ • D))
        (fun π η hη X => expect_congr rfl fun ρ _ => h₁ π η hη ρ X (ρ • D))
    _ = _ := expect_congr rfl fun π _ => expect_congr rfl fun X _ =>
      private_fresh_order_disintegration C D hD (fun ρ => f π ρ X) (fun ρ η hη Y => h₂ ρ η hη π X Y)

end WindowTree
