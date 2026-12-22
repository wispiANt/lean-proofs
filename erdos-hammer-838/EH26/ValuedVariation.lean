module

public import EH26.ValuedLocal

/-! A finite-sample bound on variation implies a global bound witnessed
by first-order tests. The rank is the maximum number of changes up to
a point, even if none of the changes has a first point. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Variation
variable {X A B C : Type} [LE X] [LT X] [LawfulOrderLT X] [IsLinearOrder X]

structure Gauge (r : X → Nat) (n : Nat) (f : X → A) (xs : List X) : Prop where
  mono : ∀ x y, x ≤ y → r x ≤ r y
  bound : ∀ x, r x ≤ n
  same : ∀ x ∈ xs, ∀ y ∈ xs, r x = r y → f x = f y

def Limited (n : Nat) (f : X → A) := ∀ xs : List X, ∃ r, Gauge r n f xs

variable {f : X → A} {g : X → B} {h : X → C} {m n : Nat}

omit [LT X] [LawfulOrderLT X] [IsLinearOrder X] in
theorem Limited.map (k : Limited n f) (e : ∀ x y, f x = f y → g x = g y) :
    Limited n g := by
  intro xs
  obtain ⟨r,q⟩ := k xs
  exact ⟨r,q.mono,q.bound,fun x i y j t => e x y (q.same x i y j t)⟩

omit [LT X] [LawfulOrderLT X] [IsLinearOrder X] in
theorem Limited.const (a : A) : Limited (X:=X) 0 (fun _ => a) :=
  fun _ => ⟨fun _ => 0,fun _ _ _ => Nat.le_refl _,fun _ => Nat.le_refl _,fun _ _ _ _ _ => rfl⟩

omit [LT X] [LawfulOrderLT X] in
theorem Limited.combine (k : Limited n f) (l : Limited m g)
    (e : ∀ x y, f x = f y → g x = g y → h x = h y) : Limited (n+m) h := by
  intro xs
  obtain ⟨r,a⟩ := k xs
  obtain ⟨s,b⟩ := l xs
  refine ⟨fun x => r x + s x,fun x y t => Nat.add_le_add (a.mono x y t) (b.mono x y t),
    fun x => Nat.add_le_add (a.bound x) (b.bound x),?_⟩
  intro x i y j t
  have u : r x = r y ∧ s x = s y := by
    rcases (show x ≤ y ∨ y ≤ x from le_total) with p|p
    · have := a.mono x y p; have := b.mono x y p; omega
    have := a.mono y x p; have := b.mono y x p; omega
  exact e x y (a.same _ i _ j u.1) (b.same _ i _ j u.2)

theorem Limited.pair (k : Limited n f) (l : Limited m g) :
    Limited (n+m) (fun x => (f x,g x)) :=
  k.combine l (fun _ _ a b => Prod.ext a b)

omit [LT X] [LawfulOrderLT X] [IsLinearOrder X] in
theorem Limited.weaken (k : Limited n f) (t : n ≤ m) : Limited m f := by
  intro xs
  obtain ⟨r,a⟩ := k xs
  exact ⟨r,a.mono,fun x => Nat.le_trans (a.bound x) t,a.same⟩

def Reaches (f : X → A) : Nat → X → Prop
  | 0, _ => True
  | k+1, x => ∃ y z, y ≤ z ∧ z ≤ x ∧ f y ≠ f z ∧ Reaches f k y

omit [LT X] [LawfulOrderLT X] in
theorem reaches_mono (f : X → A) (k : Nat) {x y : X} (p : x ≤ y) :
    Reaches f k x → Reaches f k y := by
  cases k with
  | zero => exact id
  | succ k =>
    rintro ⟨a,b,l,r,s,t⟩
    exact ⟨a,b,l,le_trans r p,s,t⟩

omit [LT X] [LawfulOrderLT X] [IsLinearOrder X] in
theorem support {x : X} {k : Nat} (h : Reaches f k x) :
    ∃ ys : List X, ∀ xs : List X, ys ⊆ xs → ∀ (r : X → Nat) (n : Nat),
      Gauge r n f xs → k ≤ r x := by
  induction k generalizing x with
  | zero => exact ⟨[],fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨y,z,l,p,d,t⟩ := h
    obtain ⟨ys,b⟩ := ih t
    refine ⟨y::z::ys,?_⟩
    intro xs sub r n a
    have lo := b xs (fun _ m => sub (.tail _ (.tail _ m))) r n a
    have ne := mt (a.same y (sub (.head _)) z (sub (.tail _ (.head _)))) d
    have := a.mono y z l
    have := a.mono z x p
    omega

theorem Limited.bound (h : Limited n f) {x : X} {k : Nat} (p : Reaches f k x) : k ≤ n := by
  obtain ⟨xs,t⟩ := support p
  obtain ⟨r,a⟩ := h xs
  exact Nat.le_trans (t xs (List.Subset.refl _) r n a) (a.bound x)

theorem Limited.controls (h : Limited n f) (x y : X)
    (same : ∀ k, k ≤ n → (Reaches f k x ↔ Reaches f k y)) : f x = f y := by
  have promote (a b : X) (ab : a ≤ b) (ne : f a ≠ f b)
      (s : ∀ k, k ≤ n → (Reaches f k a ↔ Reaches f k b)) : False := by
    have step (k : Nat) : Reaches f k a := by
      induction k with
      | zero => trivial
      | succ k ih =>
        have t : Reaches f (k+1) b := ⟨a,b,ab,le_refl _,ne,ih⟩
        exact (s _ (h.bound t)).mpr t
    have := h.bound (step (n+1))
    omega
  by_cases e : f x = f y
  · exact e
  rcases (show x ≤ y ∨ y ≤ x from le_total) with p|p
  · exact False.elim (promote x y p e same)
  exact False.elim (promote y x p (Ne.symm e) fun k hk => (same k hk).symm)

end Variation
end EH26.Valued
