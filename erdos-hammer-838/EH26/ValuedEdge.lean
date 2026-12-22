module

public import EH26.ValuedBound

/-! Eliminate one scalar under index quantifiers by naming one final
segment. Replace each atom by its truth near that segment's left edge.
A second name and an adjacency check are unnecessary. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Edge
open Variation
variable {X A : Type} [LE X] [LT X] [LawfulOrderLT X] [IsLinearOrder X]
abbrev Pred (X : Type) := X → Prop

def Up (s : Pred X) := ∀ x y, x ≤ y → s x → s y
def Near (s p : Pred X) := ∃ z, s z ∧ ∀ y, y ≤ z → s y → p y
def cut (p : Pred X) (k : Nat) := Reaches p k

theorem up (p : Pred X) (k : Nat) : Up (cut p k) :=
  fun _ _ h => reaches_mono _ _ h

omit [LT X] [LawfulOrderLT X] in
theorem comparable {s t : Pred X} (a : Up s) (b : Up t) :
    (∀ x, s x → t x) ∨ ∀ x, t x → s x := by
  by_cases k : ∀ x, s x → t x
  · exact .inl k
  right
  intro x hx
  by_cases e : s x
  · exact e
  apply False.elim
  apply k
  intro y hy
  rcases (show x ≤ y ∨ y ≤ x from le_total) with p|p
  · exact b x y p hx
  exact False.elim (e (a y x p hy))

theorem tight (cs : List (Pred X)) (h : ∀ s ∈ cs, Up s) (x : X) :
    ∃ s ∈ ((fun _ => True)::cs), s x ∧ ∀ t ∈ cs, t x → ∀ y, s y → t y := by
  induction cs with
  | nil => exact ⟨_,.head _,trivial,by simp⟩
  | cons a cs ih =>
    obtain ⟨s,m,p,q⟩ := ih fun _ k => h _ (.tail _ k)
    have us : Up s := by
      rcases List.mem_cons.mp m with rfl | n
      · exact fun _ _ _ _ => trivial
      exact h _ (.tail _ n)
    have mem : s ∈ ((fun _ => True)::a::cs) := by simp_all; grind
    by_cases w : a x ∧ ∀ y, a y → s y
    · refine ⟨a,by simp,w.1,?_⟩
      intro t k r y z
      rcases List.mem_cons.mp k with rfl|k
      · exact z
      exact q _ k r y (w.2 y z)
    refine ⟨s,mem,p,?_⟩
    intro t k r
    rcases List.mem_cons.mp k with rfl|k
    · exact (comparable us (h _ (.head _))).resolve_right fun e => w ⟨r,e⟩
    exact q _ k r

omit [LT X] [LawfulOrderLT X] in
theorem bottom (cs : List (Pred X)) (h : ∀ t ∈ cs, Up t) (s : Pred X) (ne : ∃ x, s x) :
    ∃ x, s x ∧ ∀ t ∈ cs, t x → ∀ y, s y → t y := by
  induction cs with
  | nil => obtain ⟨x,k⟩ := ne; exact ⟨x,k,by simp⟩
  | cons a cs ih =>
    obtain ⟨x,p,q⟩ := ih fun _ k => h _ (.tail _ k)
    by_cases w : ∃ y, s y ∧ ¬ a y ∧ y ≤ x
    · obtain ⟨y,m,n,l⟩ := w
      refine ⟨y,m,?_⟩
      intro t k r
      rcases List.mem_cons.mp k with rfl|k
      · contradiction
      exact q _ k (h _ (.tail _ k) _ _ l r)
    refine ⟨x,p,?_⟩
    intro t k r
    rcases List.mem_cons.mp k with rfl|k
    · intro y b
      rcases (show x ≤ y ∨ y ≤ x from le_total) with l|l
      · exact h _ (.head _) _ _ l r
      exact Classical.byContradiction fun z => w ⟨y,b,z,l⟩
    exact q _ k r

def covers (cs : List (Pred X)) (p : Pred X) :=
  ∃ n, Limited n p ∧ ∀ k, k ≤ n → cut p k ∈ cs

theorem near_iff {cs : List (Pred X)} {s p : Pred X} {x : X}
    (h : covers cs p) (m : s x)
    (q : ∀ t ∈ cs, t x → ∀ y, s y → t y) : Near s p ↔ p x := by
  obtain ⟨n,b,c⟩ := h
  have same (y : X) (l : y ≤ x) (k : s y) : p y = p x :=
    b.controls y x fun i w => ⟨reaches_mono p i l,fun r => q _ (c i w) r y k⟩
  constructor
  · rintro ⟨z,u,v⟩
    rcases (show x ≤ z ∨ z ≤ x from le_total) with l | l
    · exact v x l m
    exact (same z l u) ▸ (v z (le_refl _) u)
  exact fun t => ⟨x,m,fun y l k => (same y l k).symm ▸ t⟩

end Edge
end EH26.Valued
