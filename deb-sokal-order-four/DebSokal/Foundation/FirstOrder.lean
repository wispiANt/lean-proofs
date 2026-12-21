module

public import DebSokal.Foundation.Boundary

/-!
# First-order expansions at zero

The identity `f h = f 0 + h * u h` with a controlled quotient records the slope as `u 0`.
The algebra rules compute these slopes for finite polynomial expressions.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Translate
open Triangles Finset

def Slope (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, Controlled u ∧ u 0 = d ∧ ∀ h, f h = f 0 + h * u h

namespace Slope
variable {f g : ℝ → ℝ} {a b : ℝ}

lemma control (p : Slope f a) : Controlled f := by
  obtain ⟨u,c,_,h⟩ := p
  exact (funext h).symm ▸ ((Controlled.const (f 0)).add (Controlled.var.mul c))

lemma const (a : ℝ) : Slope (fun _ => a) 0 :=
  ⟨_,Controlled.const 0,rfl,by simp⟩

lemma line (x z : ℝ) : Slope (fun h => x+h*z) z :=
  ⟨_,Controlled.const z,rfl,by simp⟩

lemma add (p : Slope f a) (q : Slope g b) :
    Slope (fun h => f h + g h) (a+b) := by
  obtain ⟨u,c,rfl,e⟩ := p
  obtain ⟨v,c',rfl,e'⟩ := q
  refine ⟨_,c.add c',rfl,fun h => ?_⟩
  dsimp only; rw [e h,e' h]; ring

lemma mul (p : Slope f a) (q : Slope g b) :
    Slope (fun h => f h * g h) (a*g 0 + f 0*b) := by
  have cg := q.control
  obtain ⟨u,c,rfl,e⟩ := p
  obtain ⟨v,c',rfl,e'⟩ := q
  refine ⟨_,(c.mul cg).add ((Controlled.const (f 0)).mul c'),rfl,fun h => ?_⟩
  dsimp only; rw [e h,e' h]; ring

lemma scale (p : Slope f a) (c : ℝ) : Slope (fun h => c*f h) (c*a) := by
  simpa only [zero_mul,zero_add] using (const c).mul p

lemma power (x z : ℝ) (n : ℕ) :
    Slope (fun h => (x+h*z)^n) (z*n*x^(n-1)) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih =>
    simp only [pow_succ]
    convert ih.mul (line x z) using 1
    simp only [Nat.cast_succ,zero_mul,add_zero,Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel,pow_succ]; ring

variable {ι : Type} {F : ι → ℝ → ℝ} {D : ι → ℝ}
lemma sum (s : Finset ι) (p : ∀ i, Slope (F i) (D i)) :
    Slope (fun h => ∑ i ∈ s, F i h) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (p i).add ih

end Slope
end DebSokal.Translate
