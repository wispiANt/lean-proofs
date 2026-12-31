module
public import CameronGreedy.Columns
import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section
namespace CameronGreedy
open Finset Equiv
variable {G : Type} [Group G] {n r : ℕ} (ρ : G →* Perm (Fin n))
  (B : Finset (Point n r))

@[instance_reducible] def pointAction : MulAction (stabilizer ρ B) (Point n r) where
  smul g x := act ρ g.val x
  one_smul x := by
    change act ρ ((1 : stabilizer ρ B).val) x = x
    apply Subtype.ext
    ext i
    simp [act]
    rfl
  mul_smul g h x := by
    change act ρ (g * h).val x = act ρ g.val (act ρ h.val x)
    apply Subtype.ext
    simp only [act, Subgroup.coe_mul, map_mul, map_map]
    rfl

theorem act_fixed (g : G) (x : Point n r) :
    act ρ g x = x ↔ ∀ i, ρ g i ∈ x.val ↔ i ∈ x.val := by
  rw [Subtype.ext_iff]
  constructor
  · intro e i
    change x.val.map (ρ g).toEmbedding = x.val at e
    simpa only [e, Equiv.coe_toEmbedding] using (mem_map' (ρ g).toEmbedding (a := i) (s := x.val))
  · intro h
    ext i
    simp only [act, mem_map_equiv]
    simpa using (h ((ρ g).symm i)).symm

theorem mem_child (g : G) (x : Point n r) :
    g ∈ stabilizer ρ (insert x B) ↔ g ∈ stabilizer ρ B ∧ act ρ g x = x := by
  rw [act_fixed]
  change (∀ y ∈ insert x B, ∀ i, ρ g i ∈ y.val ↔ i ∈ y.val) ↔ _
  rw [forall_mem_insert, and_comm]
  rfl

noncomputable def order (D : Finset (Point n r)) := Nat.card (stabilizer ρ D)

theorem orbit_order (x : Point n r) :
    orbitSize ρ B x * order ρ (insert x B) = order ρ B := by
  let _ := pointAction ρ B
  let e : MulAction.stabilizer (stabilizer ρ B) x ≃ stabilizer ρ (insert x B) :=
    { toFun := fun g => ⟨g.val.val, (mem_child ρ B _ x).mpr ⟨g.val.property, g.property⟩⟩
      invFun := fun g => ⟨⟨g.val, ((mem_child ρ B _ x).mp g.property).1⟩,
        ((mem_child ρ B _ x).mp g.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (stabilizer ρ B) x)
  rw [Nat.card_prod, Nat.card_congr e] at h
  exact h

theorem minimizes [Finite G] (x y : Point n r)
    (h : orbitSize ρ B y ≤ orbitSize ρ B x) :
    order ρ (insert x B) ≤ order ρ (insert y B) := by
  have hp : 0 < orbitSize ρ B x := by
    unfold orbitSize
    exact Nat.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [orbit_order, ← orbit_order ρ B y]
  exact Nat.mul_le_mul_right _ h

end CameronGreedy
