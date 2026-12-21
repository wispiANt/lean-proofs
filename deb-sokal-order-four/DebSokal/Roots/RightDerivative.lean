module

public import DebSokal.Roots.Factorization

/-!
# Uniqueness of the right derivative

A controlled difference quotient for nonnegative increments suffices to identify the
derivative. Uniqueness lets the row recurrence and its linear factorization supply
interchangeable derivative formulas.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Translate.Root
open Triangles

def D (f : ℝ → ℝ) (x d : ℝ) :=
  ∃ u : ℝ → ℝ, Controlled u ∧ u 0 = d ∧ ∀ h, 0 ≤ h → f (x+h) = f x + h*u h

namespace D
variable {f g : ℝ → ℝ} {x d e : ℝ}

lemma of_slope (h : Slope (fun t => f (x+t)) d) : D f x d := by
  obtain ⟨u,c,b,t⟩ := h
  exact ⟨u,c,b,fun h _ => by simpa using t h⟩

lemma unique (p : D f x d) (q : D f x e) : d = e := by
  obtain ⟨u,c,rfl,t⟩ := p
  obtain ⟨v,b,rfl,w⟩ := q
  have eq (h : ℝ) (hh : 0 < h) : u h = v h := by
    have a := (t h hh.le).symm.trans (w h hh.le)
    exact mul_left_cancel₀ hh.ne' (add_left_cancel a)
  have a := c.add ((Controlled.const (-1)).mul b)
  have z := b.add ((Controlled.const (-1)).mul c)
  have l := a.nonneg (fun h hh => by rw [eq h hh]; simp)
  have r := z.nonneg (fun h hh => by rw [eq h hh]; simp)
  exact le_antisymm (by simpa [← sub_eq_add_neg] using r) (by simpa [← sub_eq_add_neg] using l)

lemma id (x : ℝ) : D (fun t => t) x 1 :=
  ⟨_,Controlled.const 1,rfl,fun _ _ => by simp⟩
lemma const (x d : ℝ) : D (fun _ => d) x 0 :=
  ⟨_,Controlled.const 0,rfl,fun _ _ => by simp⟩

lemma add (p : D f x d) (q : D g x e) : D (fun y => f y+g y) x (d+e) := by
  obtain ⟨u,c,rfl,t⟩ := p
  obtain ⟨v,b,rfl,w⟩ := q
  refine ⟨_,c.add b,rfl,fun h hh => ?_⟩
  dsimp only; rw [t h hh,w h hh]; ring

lemma mul (p : D f x d) (q : D g x e) : D (fun y => f y*g y) x (d*g x+f x*e) := by
  obtain ⟨u,c,rfl,t⟩ := p
  obtain ⟨v,b,rfl,w⟩ := q
  refine ⟨_,(c.mul ((Controlled.const (g x)).add (Controlled.var.mul b))).add
    ((Controlled.const (f x)).mul b),by simp,fun h hh => ?_⟩
  dsimp only; rw [t h hh,w h hh]; ring

end D
end DebSokal.Translate.Root
