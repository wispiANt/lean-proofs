module

public import Myers.LimitRectChecks

@[expose] public section

/-! Split large checks at internal nodes. Parent rectangles pass the exact
rational midpoint to each child. -/
namespace Myers.K7.Limit.Rect

structure Box where
  l : ℚ
  r : ℚ
  m : ℚ
  b : ℚ

namespace Box

def xl (p : Box) : Box := {p with r := (p.l+p.r)/2}
def xr (p : Box) : Box := {p with l := (p.l+p.r)/2}
def yl (p : Box) : Box := {p with b := (p.m+p.b)/2}
def yr (p : Box) : Box := {p with m := (p.m+p.b)/2}
def trim (p : Box) (o : Bool) (s : ℕ) : Box :=
  {p with l := max p.l (alpha o s-p.b), m := max p.m (alpha o s-p.r)}

def Checked (o : Bool) (s : ℕ) (p : Box) : Prop :=
  ∃ t, Tree.check o s t p.l p.r p.m p.b = true

variable {o : Bool} {s : ℕ} {p : Box}

theorem cutX (a : Checked o s p.xl) (b : Checked o s p.xr) : Checked o s p := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨.x x y,?_⟩
  rw [Tree.check,Bool.and_eq_true]
  exact ⟨hx,hy⟩

theorem cutY (a : Checked o s p.yl) (b : Checked o s p.yr) : Checked o s p := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨.y x y,?_⟩
  rw [Tree.check,Bool.and_eq_true]
  exact ⟨hx,hy⟩

theorem reduce (a : Checked o s (p.trim o s)) : Checked o s p := by
  obtain ⟨x,h⟩ := a
  exact ⟨.trim x,h⟩

end Box
end Myers.K7.Limit.Rect
