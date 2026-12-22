module

public import EH26.FrameShapes

/-! Interpretation of the bounded shapes in the actual field and group. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std Erdos838.Sweep

/-- Coordinates on a fixed span for each color. The older tuple X is
implicit in the index. The change law is needed only on these spans. -/
structure Atlas (F C Z Y : Type) [Field F] where
  dim : C → Nat
  colors : List C
  full : ∀ c, c ∈ colors
  frame : Y → Prop
  inSpan : Nat → C → Z → Prop
  coords : (c : C) → Y → Nat → Z → Col F (dim c)
  change : (c : C) → Y → Y → Mat F (dim c)
  identity : ∀ c y, frame y → ∀ r s, change c y y r s = delta F r s
  transforms : ∀ i c z y y', frame y → frame y' → inSpan i c z →
    coords c y' i z = act (change c y y') (coords c y i z)

namespace Atlas
variable {F G : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
    [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G]
variable {C Z B Y : Type} (A : Atlas F C Z Y) (v : Valuation F G)

def valid (i : Nat) (c : C) (z : Z) (y : Y) : Prop :=
  A.inSpan i c z ∧ ∀ r, 0 < A.coords c y i z r

def u (i : Nat) (c : C) (z : Z) (y : Y) : List G :=
  (List.finRange (A.dim c)).map (values v (A.coords c y i z))

def tests (w : Nat → C) (y : Y) (s : Shape A.dim) (a : Visit Z B)
    (p : Z × (B → Y)) : Prop :=
  w a.i = s.1 → ∀ b,
    let m := error (A.change s.1 y (p.2 b))
    let g := values v (A.coords s.1 y a.i a.z)
    match s.2 with
    | none => ∀ r, m r r ≠ 0 → v.val (m r r) < 0
    | some (r,t) => m r t ≠ 0 → v.val (m r t) + g t < g r

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem total (w : Nat → C) (y : Y) (s : Shape A.dim) (a a' : Visit Z B) :
    (∀ p, A.tests v w y s a p → A.tests v w y s a' p) ∨
    (∀ p, A.tests v w y s a' p → A.tests v w y s a p) := by
  obtain ⟨c,q⟩ := s
  by_cases ha : w a.i = c
  · by_cases ha' : w a'.i = c
    · cases q with
      | none => exact .inl fun _ h _ => h ha
      | some pair =>
        obtain ⟨r,t⟩ := pair
        let g := values v (A.coords c y a.i a.z)
        let g' := values v (A.coords c y a'.i a'.z)
        by_cases le : g r - g t ≤ g' r - g' t
        · refine .inl fun p h _ b => ?_
          let e := error (A.change c y (p.2 b)) r t
          change e ≠ 0 → v.val e + g' t < g' r
          intro ne
          have h' : v.val e + g t < g r := h ha b ne
          grind
        · refine .inr fun p h _ b => ?_
          let e := error (A.change c y (p.2 b)) r t
          change e ≠ 0 → v.val e + g t < g r
          intro ne
          have h' : v.val e + g' t < g' r := h ha' b ne
          grind
    exact .inl fun _ _ e => False.elim (ha' e)
  exact .inr fun _ _ e => False.elim (ha e)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem tests_iff (w : Nat → C) (y : Y) (a : Visit Z B) (p : Z × (B → Y)) :
    (∀ s ∈ shapes A.dim A.colors, A.tests v w y s a p) ↔
      ∀ b, Protects v (A.change (w a.i) y (p.2 b))
        (values v (A.coords (w a.i) y a.i a.z)) := by
  constructor
  · intro h b r s ne
    let c := w a.i
    have test (q : Slot (A.dim c)) (m : q ∈ slots (A.dim c)) :=
      h ⟨c,q⟩ (List.mem_flatMap.mpr ⟨c,A.full c,List.mem_map.mpr ⟨q,m,rfl⟩⟩) rfl b
    by_cases e : s = r
    · subst s
      have lt : v.val (error (A.change (w a.i) y (p.2 b)) r r) < 0 :=
        test none (by simp [slots]) r ne
      grind
    exact test _ (slots_off r s e) ne
  · rintro h ⟨c,q⟩ _ eq b
    change w a.i = c at eq
    subst c
    cases q with
    | none =>
      dsimp only
      intro r ne
      have := h b r r ne
      change v.val (error (A.change (w a.i) y (p.2 b)) r r) < 0
      grind
    | some pair =>
      obtain ⟨r,t⟩ := pair
      exact h b r t

theorem stable {i : Nat} {c : C} {z : Z} {y y' : Y}
    (hy : A.frame y) (hy' : A.frame y') (ha : A.valid i c z y)
    (ok : Protects v (A.change c y y') (values v (A.coords c y i z))) :
    A.valid i c z y' ∧ A.u v i c z y' = A.u v i c z y := by
  obtain ⟨p,e⟩ := preserve v ha.2 ok
  unfold valid u
  rw [A.transforms _ _ _ _ _ hy hy' ha.1,e]
  exact ⟨⟨ha.1,p⟩,rfl⟩

end Atlas
end EH26.Frame
