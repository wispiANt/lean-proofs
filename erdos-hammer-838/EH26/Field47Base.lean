module

public import EH26.FrameGap

/-! Generate the two cut fields inside the ambient ordered field
using the exact closure operations of Cells.Fiber.Closed. The base
family excludes the moving coordinates. Each one-coordinate test adds
its earlier coordinates to the raw fixed entries. -/

@[expose] public section
namespace EH26.Frame.Field47
open Std Trajectory Gap45 Cells Cells.Fiber EH26.Sweep.Scalar.Field.Uni

variable {F C : Type}

/-- All X rows, but only the Z rows on the left of the cut. -/
def raw (X Z : Index → Nat → F) (fixed : Nat → Nat → F) (cut : Index → Prop) (x : F) :=
  (∃ i j, x = fixed i j) ∨ (∃ i j, x = X i j) ∨ ∃ i, cut i ∧ ∃ j, x = Z i j

variable [Lean.Grind.Field F]

def packFixed (base : Nat → Nat → F) (xs : List F) : Nat → Nat → F
  | 0,j => xs[j]?.getD 0
  | i+1,j => base i j

variable [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

def rc (G : F → Prop) (x : F) :=
  ∀ K, Closed K → (∀ a, G a → K a) → K x

theorem closed (G : F → Prop) : Closed (rc G) where
  int z _ c _ := c.int z
  add a b u v K c h := c.add a b (u K c h) (v K c h)
  mul a b u v K c h := c.mul a b (u K c h) (v K c h)
  root l m nz x r K c h := c.root l (fun a t => m a t K c h) nz x r

theorem mem {G : F → Prop} {x : F} (h : G x) : rc G x :=
  fun _ _ k => k x h

theorem mono {G H : F → Prop} (h : ∀ a, G a → H a) : ∀ a, rc G a → rc H a :=
  fun _ m K c b => m K c (fun x k => b x (h x k))

def field (d : Data C F) (cut : Index → Prop) := rc (raw d.X d.Z d.fixed cut)

def assign (d : Data C F) : Data C F :=
  {d with Lp := field d d.p, Lq := field d d.q}

def baseField (X Z : Index → Nat → F) (base : Nat → Nat → F)
    (cuts : Nat → Index → Prop) (i : Nat) :=
  rc (raw X Z base (cuts i))

theorem cut_mono (X Z : Index → Nat → F) (base : Nat → Nat → F)
    {p q : Index → Prop} (h : ∀ i, p i → q i) :
    ∀ a, rc (raw X Z base p) a → rc (raw X Z base q) a := by
  apply mono
  intro a m
  rcases m with m|m|⟨i,u,v⟩
  · exact .inl m
  · exact .inr (.inl m)
  · exact .inr (.inr ⟨i,h i u,v⟩)

theorem nested (d : Data C F) {p q : Index → Prop} (h : ∀ i, p i → q i) :
    ∀ a, field d p a → field d q a := cut_mono d.X d.Z d.fixed h

theorem base_mono (X Z : Index → Nat → F) (base : Nat → Nat → F)
    (cuts : Nat → Index → Prop) (h : ∀ i j, cuts i j → cuts (i+1) j) :
    ∀ i a, baseField X Z base cuts i a → baseField X Z base cuts (i+1) a :=
  fun i => cut_mono X Z base (h i)

variable (d : Data C F) (base : Nat → Nat → F) (cuts : Nat → Index → Prop)
  (n : Nat) (xs : List F)

theorem base_in (fix : d.fixed = packFixed base xs) {cut : Index → Prop} (h : cut = cuts n) :
    ∀ a, baseField d.X d.Z base cuts n a → field d cut a := by
  subst cut
  apply mono
  intro a m
  rcases m with ⟨i,j,t⟩|m
  · exact .inl ⟨i+1,j,by rw [fix]; exact t⟩
  exact .inr m

theorem laterBase (fix : d.fixed = packFixed base xs) (q : d.q = cuts (n+1)) :
    ∀ a, baseField d.X d.Z base cuts (n+1) a → (assign d).Lq a :=
  base_in d base cuts (n+1) xs fix q

theorem fields (fix : d.fixed = packFixed base xs) (p : d.p = cuts n) (q : d.q = cuts (n+1)) :
    Fields (assign d) (baseField d.X d.Z base cuts) n xs := by
  refine ⟨closed _,closed _,base_in d base cuts n xs fix p,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,e⟩ := List.getElem?_of_mem ha
    exact mem (.inl ⟨0,j,by simp [fix,packFixed,e]⟩)
  · intro i j
    change d.fixed i j ∈ xs ∨ d.fixed i j = 0 ∨ baseField d.X d.Z base cuts (n+1) (d.fixed i j)
    rw [fix]
    cases i with
    | zero =>
      rw [packFixed]
      cases e : xs[j]? with
      | none => exact .inr (.inl rfl)
      | some a => exact .inl (List.mem_of_getElem? e)
    | succ i => exact .inr (.inr (mem (.inl ⟨i,j,rfl⟩)))
  · exact fun i j => mem (.inr (.inl ⟨i,j,rfl⟩))
  · exact fun i m j => mem (.inr (.inr ⟨i,q ▸ (show d.q i from m),j,rfl⟩))

end EH26.Frame.Field47
