module

public import Joined.Tree.PrivateFramePairLaw

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem independent_pair_laws {X Y U V : Type*}
    (A G : Finset X) (B H : Finset Y) (C : Finset U) (D : Finset V)
    (S : U → Finset X) (T : V → Finset Y)
    (mix₁ : X → X → X) (mix₂ : Y → Y → Y)
    (h₁ : ∀ f : X → X → ℝ, (𝔼 x ∈ A, 𝔼 y ∈ G, f x (mix₁ x y)) =
      𝔼 u ∈ C, 𝔼 x ∈ S u, 𝔼 y ∈ S u, f x y)
    (h₂ : ∀ f : Y → Y → ℝ, (𝔼 x ∈ B, 𝔼 y ∈ H, f x (mix₂ x y)) =
      𝔼 v ∈ D, 𝔼 x ∈ T v, 𝔼 y ∈ T v, f x y)
    (F : X → Y → X → Y → ℝ) :
    (𝔼 x ∈ A, 𝔼 y ∈ B, 𝔼 p ∈ G, 𝔼 q ∈ H, F x y (mix₁ x p) (mix₂ y q)) =
      𝔼 u ∈ C, 𝔼 v ∈ D, 𝔼 x ∈ S u, 𝔼 y ∈ T v, 𝔼 p ∈ S u, 𝔼 q ∈ T v, F x y p q := by
  calc
    _ = (𝔼 x ∈ A, 𝔼 p ∈ G, 𝔼 y ∈ B, 𝔼 q ∈ H, F x y (mix₁ x p) (mix₂ y q)) :=
      expect_congr rfl fun x _ => expect_comm ..
    _ = (𝔼 u ∈ C, 𝔼 x ∈ S u, 𝔼 p ∈ S u, 𝔼 y ∈ B, 𝔼 q ∈ H, F x y p (mix₂ y q)) :=
      h₁ (fun x p => 𝔼 y ∈ B, 𝔼 q ∈ H, F x y p (mix₂ y q))
    _ = (𝔼 u ∈ C, 𝔼 x ∈ S u, 𝔼 p ∈ S u, 𝔼 v ∈ D, 𝔼 y ∈ T v, 𝔼 q ∈ T v, F x y p q) :=
      expect_congr rfl fun u _ => expect_congr rfl fun x _ =>
        expect_congr rfl fun p _ => h₂ (fun y q => F x y p q)
    _ = (𝔼 u ∈ C, 𝔼 x ∈ S u, 𝔼 v ∈ D, 𝔼 p ∈ S u, 𝔼 y ∈ T v, 𝔼 q ∈ T v, F x y p q) :=
      expect_congr rfl fun u _ => expect_congr rfl fun x _ => expect_comm ..
    _ = (𝔼 u ∈ C, 𝔼 v ∈ D, 𝔼 x ∈ S u, 𝔼 p ∈ S u, 𝔼 y ∈ T v, 𝔼 q ∈ T v, F x y p q) :=
      expect_congr rfl fun u _ => expect_comm ..
    _ = _ := expect_congr rfl fun u _ => expect_congr rfl fun v _ =>
      expect_congr rfl fun x _ => expect_comm ..

/-- The first and second private order laws disintegrate independently
on the two images of their fixed central frames. -/
theorem private_two_part_frame_pair_disintegration {m N k l : ℕ}
    (A : Row m) (B : Row N) (hA : A ∈ slice m k) (hB : B ∈ slice N l)
    (F : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) →
      (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) → ℝ) :
    let G := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • A = A)
    let H := (univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • B = B)
    let S (U : Row m) := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • A = U)
    let T (V : Row N) := (univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • B = V)
    (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), 𝔼 r ∈ G ×ˢ H, F p (p*r)) =
      𝔼 U ∈ slice m k, 𝔼 V ∈ slice N l,
        𝔼 p ∈ S U ×ˢ T V, 𝔼 r ∈ S U ×ˢ T V, F p r := by
  intro G H S T
  rw [← univ_product_univ]
  simp only [expect_product,Prod.fst_mul,Prod.snd_mul]
  exact independent_pair_laws univ G univ H (slice m k) (slice N l) S T
    (· * ·) (· * ·) (private_frame_pair_disintegration A hA)
    (private_frame_pair_disintegration B hB) (fun x y p q => F (x,y) (p,q))

end WindowTree
