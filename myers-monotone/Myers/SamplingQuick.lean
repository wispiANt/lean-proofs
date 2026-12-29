module

public import Myers.SamplingScalar

@[expose] public section

open Finset
namespace Myers.Sampling.Grouped

def repsT : List ℕ := [9059, 13154, 13665, 17242, 17753, 18257, 21274, 21785, 22289, 22737, 41315, 45410, 46432, 49498, 50520, 51024, 53530, 54552, 55056, 55504, 69987, 78177, 78688, 82265, 82776, 83784, 86297, 86808, 87816, 88264, 102754, 106849, 107360, 115025, 115536, 116040, 119057, 119568, 120072, 120968, 135514, 139609, 140120, 143697, 144208, 144712, 151761, 152272, 152776, 153224, 168218, 172313, 172824, 176401, 176912, 177416, 180433, 180944, 181448, 181896]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem countT : expands allSix (blocksT (lt6 id)) 12 repsT := by decide +kernel

def quickScalar (c : Row) (p : Draw (Fin 6)) : ℤ :=
  let r := red (lt6 id) (lt6 p)
  720 * c.scalar.k0 + weighted 8 reps₂ (pairPart r c) +
    weighted 12 repsT (triPart r c) + weighted 24 reps₄ (quadPart r c)

theorem quickScalar_eq (c : Row) (p : Perm) : quickScalar c p = scalarPart c p := by
  have hr (i j : Fin 6) : red (lt6 id) (lt6 p) i j = red (lt6 id) (lt6 p) j i := by
    rw [lt6_eq,lt6_eq]
    exact colour_symm p i j
  dsimp only [quickScalar]
  rw [regroup count₂,regroup countT,regroup count₄,scalarPart_eq]
  simp only [scalar_split (lt6 id) _ hr, sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_perm,Fintype.card_fin]
  rfl

def quick (c : Row) (p : Draw (Fin 6)) : ℤ :=
  let x := lt6 id
  let y := lt6 p
  quickScalar c p + weighted 24 repsE (edgeCost c x y) -
    (weighted 36 reps₀ (mat0 c.flags x y) + weighted 8 reps₂ (mat2 c.flags x y) +
      weighted 24 reps₄ (mat4 c.flags x y))

theorem quick_eq (c : Row) (p : Perm) : quick c p = avg (score c) p := by
  rw [← compact_eq]
  unfold quick compact
  rw [quickScalar_eq]

end Myers.Sampling.Grouped
