module

public import EH26.FrameNames
public import EH26.Gap45

/-! Specialize the fiber construction to the exterior rows. -/

@[expose] public section
namespace EH26.Frame.Gap45
open Std Cells Cells.Fiber Trajectory EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F]
variable {A : Nat → F → Prop} {n : Nat} {xs : List F} {d : Data C F}

/-- At the later cut all X rows are available, including positions
to the right. Only completed Z rows are available. -/
structure Exterior (d : Data C F) (A : Nat → F → Prop) (n : Nat) (xs : List F) : Prop where
  fixed : ∀ i j, d.fixed i j ∈ xs ∨ d.fixed i j = 0 ∨ A n (d.fixed i j)
  allX : ∀ i j, A n (d.X i j)
  beforeZ : ∀ i, d.q i → ∀ j, A n (d.Z i j)

theorem supported (ext : Exterior d A n xs) {s : Support} (left : ∀ i ∈ s.zs, d.q i)
    {z : F} (h : d.Defines s z) : Named A n xs z := by
  apply name (e:=d.ctx s []) _ h
  intro k i j
  match k with
  | 0 | 1 | _+6 => exact .inr (.inl rfl)
  | 2 => exact ext.fixed i j
  | 3 | 4 =>
    simp only [Data.ctx,Data.rows]
    split
    · exact .inr (.inr (ext.allX _ _))
    · exact .inr (.inl rfl)
  | 5 =>
    simp only [Data.ctx,Data.rows]
    split
    · rename_i a e
      exact .inr (.inr (ext.beforeZ a (left a (List.mem_iff_getElem?.mpr ⟨i,e⟩)) j))
    · exact .inr (.inl rfl)

theorem persist (inc : ∀ i a, A i a → A (i+1) a) :
    ∀ i j, i ≤ j → ∀ b, Available A i b → Available A j b := by
  intro i j le b h
  obtain ⟨D,defD,r⟩ := h
  refine ⟨D,promote defD ?_,r⟩
  intro a ha
  induction le with
  | refl => exact ha
  | step _ ih => exact inc _ a ih

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

/-- Local field bookkeeping at two consecutive cuts. -/
structure Fields (d : Data C F) (A : Nat → F → Prop) (n : Nat) (xs : List F) : Prop where
  older : Closed d.Lp
  newer : Closed d.Lq
  base : ∀ a, A n a → d.Lp a
  coords : ∀ a ∈ xs, d.Lp a
  exterior : Exterior d A (n+1) xs

theorem fiber (iv : P.IVT F) (fields : Fields d A n xs)
    (inc : ∀ a, A n a → A (n+1) a)
    (defs : ∀ z, d.Lq z → ∃ s : Support, (∀ i ∈ s.zs, d.q i) ∧ d.Defines s z)
    (h : (¬ d.Lq d.y) ∧ ∃ l u, d.Lq l ∧ d.Lq u ∧ l < d.y ∧ d.y < u ∧
      ∀ z, d.Lp z → l < z → z < u → False) :
    (∀ l : List F, (∀ a ∈ l, d.Lq a) → P.H l ≠ 0 → P.H l d.y ≠ 0) ∧
    ∃ b, Available A (n+1) b ∧ Gap (language A) n d.y xs b := by
  refine of_ii4 iv fields.older fields.newer fields.base fields.coords inc ?_ h
  intro z hz
  obtain ⟨s,left,defn⟩ := defs z hz
  exact supported fields.exterior left defn

/-- Discharge the root membership premise for all the projected
shapes from ordinary closure of the later field. -/
theorem Fields.roots (fields : Fields d A n xs)
    (later : ∀ a, A (n+1) a → d.Lq a) (nested : ∀ a, d.Lp a → d.Lq a)
    (a : Shape C) (ys : List Index) (before : ∀ i ∈ ys, d.q i)
    (z : F) (hz : z ∈ (a.atRows d ys).roots) : d.Lq z := by
  have zero : d.Lq 0 := by
    simpa [ops,Lean.Grind.Ring.intCast_zero] using fields.newer.int 0
  have env : ∀ k i j, d.Lq (d.ctx ⟨[],[]⟩ ys k i j) := by
    intro k i j
    match k with
    | 0 =>
      simp only [Data.ctx,Data.rows]
      split
      · exact later _ (fields.exterior.allX _ _)
      · exact zero
    | 1 =>
      simp only [Data.ctx,Data.rows]
      split
      · rename_i u e
        exact later _ (fields.exterior.beforeZ u (before u (List.mem_iff_getElem?.mpr ⟨i,e⟩)) j)
      · exact zero
    | 2 =>
      rcases fields.exterior.fixed i j with m|e|h
      · exact nested _ (fields.coords _ m)
      · exact show d.Lq (d.fixed i j) from e.symm ▸ zero
      · exact later _ h
    | 3 | 4 | 5 | _+6 => exact zero
  obtain ⟨nz,w⟩ := (P.mem _ _).mp hz
  refine fields.newer.root _ ?_ nz z w
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  exact Fiber.term fields.newer env t

theorem coordinate (iv : P.IVT F) (fields : Fields d A n xs)
    (inc : ∀ a, A n a → A (n+1) a) (h : Reviewed d) :
    (∀ l : List F, (∀ a ∈ l, d.Lq a) → P.H l ≠ 0 → P.H l d.y ≠ 0) ∧
    ∃ b, Available A (n+1) b ∧ Gap (language A) n d.y xs b :=
  fiber iv fields inc h.supportQ (ii4 iv d h)

/-- Read coordinates in reverse. Each tail uses the next cut. -/
def Chain (C : Type) (A : Nat → F → Prop) : Nat → List F → Prop
  | _, [] => True
  | i, x::ys => (∃ d : Data C F, d.y = x ∧ Reviewed d ∧ Fields d A i ys) ∧
      Chain C A (i+1) ys

theorem stack (iv : P.IVT F) (inc : ∀ i a, A i a → A (i+1) a)
    (h : Chain C A n xs) :
    ∃ bs, bs.length = xs.length ∧ (∀ b ∈ bs, Available A (n+xs.length) b) ∧
      Inside bs xs ∧ OpenStack bs ∧ Forces (language A) n xs bs := by
  apply force_all iv _ _ (persist inc)
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨d,rfl,review,fields⟩,tail⟩ := h
    exact ⟨(coordinate iv fields (inc n) review).2,ih tail⟩

end EH26.Frame.Gap45
