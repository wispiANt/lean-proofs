module

public import RainbowP5.Counts
public import RainbowP5.Paths
public import RainbowP5.Compression

@[expose] public section
namespace RainbowP5.Graph
variable {V : Type} (G : Graph V)

theorem reduction (h : G.Free) :
    ∃ t : V → Label, ∀ c : Color, ∃ bad : V → List V,
      (∀ x, (bad x).length ≤ 12) ∧
      ∀ x y, G.edge c x y → y ∉ bad x → x ∉ bad y → permits c (t x) (t y) := by
  obtain ⟨t,ht⟩ := Classical.skolem.mp (G.assign h)
  refine ⟨fun x => compress (t x), fun c => ?_⟩
  obtain ⟨bad,hb⟩ := Classical.skolem.mp (G.cleanSide t ht c)
  exact ⟨bad, fun x => (hb x).1, fun x y e hx hy =>
    compression c _ _ ((hb x).2 y e hx) ((hb y).2 x (G.symm e) hy)⟩

noncomputable def edits (l : List V) (t : V → Label) (c : Color) :=
  square l fun x y => flag (¬(G.edge c x y ↔ permits c (t x) (t y)))

-- Ordered pairs throughout. Including loops in the template only increases the edit cost.
theorem countReduction (h : G.Free) (l : List V) (hl : l.Nodup) :
    ∃ t : V → Label, ∀ c,
      G.ordered l c ≤ capacity l t c + 24 * l.length ∧
      G.edits l t c + G.ordered l c ≤ capacity l t c + 48 * l.length := by
  obtain ⟨t,ht⟩ := G.reduction h
  refine ⟨t, fun c => ?_⟩
  obtain ⟨bad,hb,he⟩ := ht c
  let f := fun x y => flag (y ∈ bad x)
  let g := fun x y => f y x
  have hf : square l f ≤ l.length * 12 := by
    rw [← tally_const]
    exact tally_le l fun x => Nat.le_trans (exceptional l hl (bad x)) (hb x)
  have hg : square l g = square l f := (exchange l l f).symm
  let p := fun x y => flag (permits c (t x) (t y))
  let e := fun x y => flag (G.edge c x y)
  let d := fun x y => flag (¬(G.edge c x y ↔ permits c (t x) (t y)))
  have one : square l e ≤ square l (fun x y => p x y + (f x y + g x y)) := by
    apply tally_le; intro x; apply tally_le; intro y
    dsimp only [e,p,g,f,flag]
    specialize he x y
    split <;> split <;> split <;> split <;> grind
  have two : square l (fun x y => d x y + e x y) ≤
      square l (fun x y => p x y + (f x y + g x y) + (f x y + g x y)) := by
    apply tally_le; intro x; apply tally_le; intro y
    dsimp only [d,e,p,g,f,flag]
    specialize he x y
    split <;> split <;> split <;> split <;> split <;> grind
  simp only [square_add, hg] at one two
  change square l e ≤ square l p + 24 * l.length ∧
    square l d + square l e ≤ square l p + 48 * l.length
  omega

end RainbowP5.Graph
