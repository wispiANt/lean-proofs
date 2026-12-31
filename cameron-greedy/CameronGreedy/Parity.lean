module
public import CameronGreedy.Orbit
public import CameronGreedy.Counting
import Mathlib.GroupTheory.Index

@[expose] public section
namespace CameronGreedy
open Finset Equiv

variable {n r : ℕ} {G : Type} [Group G] (ρ : G →* Perm (Fin n)) (B : Finset (Point n r))

theorem base_order : IsBase ρ B ↔ order ρ B = 1 := by
  rw [IsBase, Subgroup.eq_bot_iff_forall, order, Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    exact ⟨⟨fun a b => Subtype.ext ((h _ a.property).trans (h _ b.property).symm)⟩,
      ⟨1⟩⟩
  · rintro ⟨h,_⟩ g hg
    exact congrArg Subtype.val (h.elim (⟨g,hg⟩ : stabilizer ρ B) 1)

theorem parity_order (h : ¬ IsBase (sym n) B) :
    order (alt n) B * 2 = order (sym n) B := by
  let f := Perm.sign.comp (stabilizer (sym n) B).subtype
  have hi := mt (sym_base_iff B).mpr h
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,he,hne⟩ := hi
  have sur : Function.Surjective f := by
    intro a
    rcases Int.units_eq_one_or a with h|h
    · exact ⟨1,(map_one f).trans h.symm⟩
    · exact ⟨⟨swap i j,column_swap B he⟩,(Perm.sign_swap hne).trans h.symm⟩
  let e : stabilizer (alt n) B ≃ f.ker :=
    { toFun := fun g => ⟨⟨g.val.val,g.property⟩,Perm.mem_alternatingGroup.mp g.val.property⟩
      invFun := fun g => ⟨⟨g.val.val,Perm.mem_alternatingGroup.mpr g.property⟩,g.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have two : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  unfold order
  rw [Nat.card_congr e, ← two]
  exact Subgroup.card_ker_mul_card_of_surjective sur

theorem alt_step (x : Point n r)
    (ha : ¬ IsBase (alt n) (insert x B))
    (h : ∀ y, orbitSize (alt n) B y ≤ orbitSize (alt n) B x) (y : Point n r) :
    order (sym n) (insert x B) ≤ order (sym n) (insert y B) := by
  have k := minimizes (alt n) B x y (h y)
  by_cases hy : IsBase (sym n) (insert y B)
  · have ey := (base_order _ _).mp (sym_to_alt _ hy)
    have ex := mt (base_order _ _).mpr ha
    have hp : 0 < order (alt n) (insert x B) := Nat.card_pos
    omega
  rw [← parity_order _ (mt (sym_to_alt _) ha), ← parity_order _ hy]
  exact Nat.mul_le_mul_right _ k

end CameronGreedy
