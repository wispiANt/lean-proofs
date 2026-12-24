module

public import EvenHulls.CutsSmallCases
public import EvenHulls.TriangleMain

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle
open _root_.EvenHulls.Small

private theorem eight_cases {m s : ℕ}
    (he : exceptional m s) :
    Certificate m s := by
  unfold exceptional at he
  rcases he with ⟨rfl,rfl|rfl|rfl|rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact c5_3
  · exact c6_3
  · exact c7_3
  · exact c8_3
  · exact c10_3
  · exact c12_3
  · exact c5_4
  · exact c6_4

/-- In the eight exceptional cases each adjacent pair is checked on its
own, relative to a maximizing support vertex. Among three direction indices
some pair has equal parity, giving the bound used once in each case of total length three. It is
strictly sharper for m=5, 7, 8 and 10. -/
theorem exceptional_triangle {m a b c : ℕ} (hm : 5 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : exceptional m (a+b+c))
    {u v w : Point} (hu : u ∈ grid m 0 0) (hv : v ∈ grid m 0 0) (hw : w ∈ grid m 0 0) :
    let x := (a:ℝ) • u
    let y := (b:ℝ) • v
    let z := (c:ℝ) • w
    ∃ q ∈ scores m (a+b+c), det (x-y) (y-z) / 2 + gridSupport m (x-y) +
      gridSupport m (y-z) + gridSupport m (z-x) ≤ base m * ↑(a+b+c) + q := by
  obtain ⟨C,ht,q,hq,hb'⟩ := eight_cases he
  obtain ⟨i,hi,rfl⟩ := hu
  obtain ⟨j,hj,rfl⟩ := hv
  obtain ⟨k,hk,rfl⟩ := hw
  simp only [zero_add,add_zero]
  refine ⟨q,hq,?_⟩
  have heq (x y z : Point) :
      det (x-y) (y-z) / 2 + gridSupport m (x-y) + gridSupport m (y-z) + gridSupport m (z-x) =
      edge m x y + edge m y z + edge m z x := by
    simp only [edge,det,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [heq]
  exact le_of_mul_le_mul_left ((ht a b c ha hb hc rfl i hi j hj k hk).trans hb')
    (scale_pos (by omega))

end EvenHulls.Triangle

