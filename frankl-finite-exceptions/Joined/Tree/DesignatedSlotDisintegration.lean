module

public import Joined.MergerPoolSampling
public import Joined.Tree.DesignatedCyclicIntervals
public import Joined.Tree.RepartitionFreshOrder

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem fixed_designated_positions {n : ℕ} {A R : Row n} (hR : R ⊆ A)
    (ρ : Equiv.Perm (Fin n)) (hρ : ∀ x ∈ A, ρ x = x) : ρ • R = R := by
  rw [← image_smul]
  calc
    _ = R.image id := image_congr fun x hx => hρ x (hR hx)
    _ = R := image_id

/-- The marked weight and the prescribed recipients only depend on
the designated positions. Conditional on those positions, the free
component of the pool is uniform on the actual complement. -/
theorem designated_weighted_slot_disintegration {n k : ℕ}
    (A M R B : Row n) (hM : M ⊆ A) (hR : R ⊆ A) (hB : B ∈ Aᶜ.powersetCard k)
    (w : Fin n → ℝ) (f : Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), (∏ x ∈ π • M, w x)*f (π • (B∪R))) =
      𝔼 π : Equiv.Perm (Fin n), (∏ x ∈ π • M, w x)*
        (𝔼 U ∈ (π • Aᶜ).powersetCard k, f (U∪π • R)) := by
  have he := private_fresh_order_disintegration A B hB
    (fun π X => (∏ x ∈ π • M,w x)*f (X∪π • R)) (by
      intro π ρ hρ X
      rw [mul_smul,mul_smul,fixed_designated_positions hM ρ hρ,
        fixed_designated_positions hR ρ hρ])
  simp only [← mul_expect,smul_finset_union] at he ⊢
  exact he

/-- The two-part slot law disintegrates jointly over the designated
positions. Holes can be represented by an empty recipient set. -/
theorem designated_product_slot_disintegration {m N k l : ℕ}
    (A M R B : Row m) (D T Q C : Row N)
    (hM : M ⊆ A) (hR : R ⊆ A) (hB : B ∈ Aᶜ.powersetCard k)
    (hT : T ⊆ D) (hQ : Q ⊆ D) (hC : C ∈ Dᶜ.powersetCard l)
    (w : Fin m → ℝ) (v : Fin N → ℝ) (f : Row m → Row N → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        (∏ x ∈ π • M,w x)*(∏ y ∈ ρ • T,v y)*f (π • (B∪R)) (ρ • (C∪Q))) =
      𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        (∏ x ∈ π • M,w x)*(∏ y ∈ ρ • T,v y)*
        (𝔼 X ∈ (π • Aᶜ).powersetCard k, 𝔼 Y ∈ (ρ • Dᶜ).powersetCard l, f (X∪π • R) (Y∪ρ • Q)) := by
  let K (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
  let L (ρ : Equiv.Perm (Fin N)) := ∏ y ∈ ρ • T,v y
  change (𝔼 π, 𝔼 ρ, K π*L ρ*f (π • (B∪R)) (ρ • (C∪Q))) = _
  calc
    _ = 𝔼 π, 𝔼 ρ, K π*L ρ*(𝔼 Y ∈ (ρ • Dᶜ).powersetCard l, f (π • (B∪R)) (Y∪ρ • Q)) := by
      refine expect_congr rfl fun π _ => ?_
      simpa only [K,L,mul_assoc,← mul_expect] using
        congrArg (K π * ·) (designated_weighted_slot_disintegration D T Q C hT hQ hC v (f (π • (B∪R))))
    _ = 𝔼 ρ, 𝔼 π, K π*L ρ*(𝔼 Y ∈ (ρ • Dᶜ).powersetCard l, f (π • (B∪R)) (Y∪ρ • Q)) :=
      expect_comm ..
    _ = 𝔼 ρ, 𝔼 π, K π*L ρ*(𝔼 X ∈ (π • Aᶜ).powersetCard k, 𝔼 Y ∈ (ρ • Dᶜ).powersetCard l,
        f (X∪π • R) (Y∪ρ • Q)) := by
      refine expect_congr rfl fun ρ _ => ?_
      have h := designated_weighted_slot_disintegration A M R B hM hR hB w
        (fun X => 𝔼 Y ∈ (ρ • Dᶜ).powersetCard l, f X (Y∪ρ • Q))
      calc
        _ = L ρ*(𝔼 π, K π*(𝔼 Y ∈ (ρ • Dᶜ).powersetCard l, f (π • (B∪R)) (Y∪ρ • Q))) := by
          rw [mul_expect]
          exact expect_congr rfl fun π _ => by ring
        _ = L ρ*(𝔼 π, K π*(𝔼 X ∈ (π • Aᶜ).powersetCard k, 𝔼 Y ∈ (ρ • Dᶜ).powersetCard l,
            f (X∪π • R) (Y∪ρ • Q))) := congrArg (L ρ * ·) h
        _ = _ := by
          rw [mul_expect]
          exact expect_congr rfl fun π _ => by ring
    _ = _ := expect_comm ..

end WindowTree
