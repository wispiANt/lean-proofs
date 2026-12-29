module

public import Myers.SamplingLayouts

@[expose] public section

/-! The 20, 90 and 30 grouped draws replace the full enumeration for the
matrix terms. Edge corrections use 30 assignments, since the orientation of
the extra pair was kept. -/
open Finset
namespace Myers.Sampling.Grouped

def scalarPart (c : Row) (p : Draw (Fin 6)) : ℤ :=
  allSix.words.foldr (fun w acc =>
    scalarAt c (red (lt6 id) (lt6 p)) (read w.1) + acc) 0

def compact (c : Row) (p : Draw (Fin 6)) : ℤ :=
  let x := lt6 id
  let y := lt6 p
  scalarPart c p + weighted 24 repsE (edgeCost c x y) -
    (weighted 36 reps₀ (mat0 c.flags x y) + weighted 8 reps₂ (mat2 c.flags x y) +
      weighted 24 reps₄ (mat4 c.flags x y))

theorem scalarPart_eq (c : Row) (p : Draw (Fin 6)) :
    scalarPart c p = ∑ q : Perm, scalarAt c (red (lt6 id) (lt6 p)) q := by
  unfold scalarPart
  rw [listSum]
  exact (allSix.sum_eq _ _ (fun _ => rfl)).symm

theorem compact_eq (c : Row) (p : Perm) : compact c p = avg (score c) p := by
  have h (q : Perm) : score c (bits q) (bits (p ∘ q)) = residual c (lt6 id) (lt6 p) q := by
    rw [score, boolean_eq, boolean_eq, lt6_eq, lt6_eq]
    exact pull c (compareAt id) (compareAt p) q
  unfold avg compact
  simp only [h, residual, sum_add_distrib, sum_sub_distrib]
  rw [regroup countE,regroup count₀,regroup count₂,regroup count₄,scalarPart_eq]

end Myers.Sampling.Grouped
