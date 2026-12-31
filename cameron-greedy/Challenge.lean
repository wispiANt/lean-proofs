module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Lattice.Nat

@[expose] public section
namespace CameronGreedy

abbrev Point (n r : ℕ) := {s : Finset (Fin n) // s.card = r}

variable {n r : ℕ} {G : Type} [Group G] (ρ : G →* Equiv.Perm (Fin n))

def act (g : G) (x : Point n r) : Point n r :=
  ⟨x.val.map (ρ g).toEmbedding, by simp [x.property]⟩

def stabilizer (B : Finset (Point n r)) : Subgroup G where
  carrier := {g | ∀ x ∈ B, ∀ i, ρ g i ∈ x.val ↔ i ∈ x.val}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x hx i
    rw [map_mul, Equiv.Perm.mul_apply, ha x hx, hb x hx]
  inv_mem' := by
    intro g hg x hx i
    simpa using (hg x hx ((ρ g)⁻¹ i)).symm

def IsBase (B : Finset (Point n r)) : Prop := stabilizer ρ B = ⊥

noncomputable def minBaseSize (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ B : Finset (Point n r), IsBase ρ B ∧ B.card = k}

noncomputable def orbitSize (B : Finset (Point n r)) (x : Point n r) : ℕ :=
  Nat.card (Set.range fun g : stabilizer ρ B => act ρ g.val x)

def IsGreedySequence (seq : List (Point n r)) : Prop :=
  IsBase ρ seq.toFinset ∧
  ∀ (pre : List (Point n r)) (x : Point n r) (post : List (Point n r)),
    seq = pre ++ x :: post →
    ¬ IsBase ρ pre.toFinset ∧
    ∀ y : Point n r, orbitSize ρ pre.toFinset y ≤ orbitSize ρ pre.toFinset x

abbrev sym (n : ℕ) := MonoidHom.id (Equiv.Perm (Fin n))
abbrev alt (n : ℕ) := (alternatingGroup (Fin n)).subtype

theorem symmetric_bound (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r < n)
    (seq : List (Point n r)) (h : IsGreedySequence (sym n) seq) :
    seq.length < 5 * minBaseSize (sym n) r := by sorry

theorem alternating_bound (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r < n)
    (seq : List (Point n r)) (h : IsGreedySequence (alt n) seq) :
    seq.length < 5 * minBaseSize (alt n) r := by sorry

end CameronGreedy
