module
public import Biclique.Defs
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B]
abbrev Family (B : Type) := Finset B → Prop
def Hits (X : Family B) (W : Finset B) := ∀ x, X x → ∃ v ∈ x, v ∈ W
/-- All elements still occurring in some word after deleting W. -/
noncomputable def live (X : Family B) (W : Finset B) : Finset B :=
  univ.filter fun v => ∃ x, X x ∧ Disjoint x W ∧ v ∈ x
/-- Rank a, opposite rank b and residual factor n/d, expressed without subtraction. -/
structure Side (X Y : Family B) (a b n d : ℕ) : Prop where
  size : ∀ x, X x → x.card = a
  support : ∀ v, ∃ x, X x ∧ v ∈ x
  minimum : ∀ W, Hits X W → W.card ≤ b → Y W
  residual : ∀ W, n*a*b ≤ d*(live X W).card + n*a*W.card
structure Loom (X Y : Family B) (a b n d : ℕ) : Prop where
  left : Side X Y a b n d
  right : Side Y X b a n d
  cross : ∀ x y, X x → Y y → ∃! v, v ∈ x ∧ v ∈ y

abbrev Row (B : Type) (r M : ℕ) := (B × Fin r) × Fin M
abbrev Cell (B : Type) (r s M : ℕ) := Row B r M × Fin (s*M)
variable {r s M : ℕ}
noncomputable def picked (S : Finset (Cell B r s M)) (w : Row B r M) :=
  univ.filter fun j => (w,j) ∈ S
noncomputable def touched (S : Finset (Cell B r s M)) (v : B) (i : Fin r) :=
  univ.filter fun j => 0 < (picked S ((v,i),j)).card
noncomputable def blocked (S : Finset (Cell B r s M)) (v : B) :=
  univ.filter fun i => (touched S v i).card = M
noncomputable def heavy (S : Finset (Cell B r s M)) :=
  univ.filter fun v => r ≤ (blocked S v).card + 4*s
noncomputable def dense (S : Finset (Cell B r s M)) :=
  univ.filter fun w => s*M ≤ (picked S w).card + 4*r
def LeftTest (X : Family B) (S : Finset (Cell B r s M)) :=
  ∀ x, X x → ∀ e : ↥x ≃ Fin r, ∃ v : ↥x, (touched S v (e v)).card = M
def RightTest (Y : Family B) (S : Finset (Cell B r s M)) :=
  ∀ y, Y y → ∃ i : Fin r, ∀ e : (↥y × Fin M) ≃ Fin (s*M),
    ∃ p : ↥y × Fin M, (((p.1.val,i),p.2),e p) ∈ S
end Biclique
