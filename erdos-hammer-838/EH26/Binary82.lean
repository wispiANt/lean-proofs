module

public import EH26.Flat82

/-! Binary types. If every node has two children and one rational
slope, and each sign compares the slopes at the two separations, then the
type is flat. The slopes are the only data. -/

@[expose] public section
namespace EH26.Flat82
open Erdos838.Geometry
open EH25.Opt (Code cap)

/-- A binary refinement. For x < y the letter x lies in the first child of the
node where they separate, and σ j n is the slope of node n at substage j. -/
structure Binary (m : Nat) (a : Code) (f : Nat → Nat) (σ : Nat → Nat → Rat) : Prop where
  cut : ∀ i < a.last, f i/m = a.cut i
  first : ∀ x y, x < y → y ≤ a.last →
    (fine a f).block ((fine a f).edge x y-1) x = (fine a f).block ((fine a f).edge x y) x
  up : ∀ x y z, x < y → y < z → z ≤ a.last → a.sign x y z = true →
    σ ((fine a f).edge x y) ((fine a f).block ((fine a f).edge x y) x) <
      σ ((fine a f).edge y z) ((fine a f).block ((fine a f).edge y z) y)
  down : ∀ x y z, x < y → y < z → z ≤ a.last → a.sign x y z = false →
    σ ((fine a f).edge y z) ((fine a f).block ((fine a f).edge y z) y) <
      σ ((fine a f).edge x y) ((fine a f).block ((fine a f).edge x y) x)

theorem block_self (a : Code) (j x : Nat) : a.block j (a.block j x) = a.block j x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have c : a.block j (x+1) = if j < a.cut x then x+1 else a.block j x := rfl
    rw [c]
    split
    · next h => rw [c,if_pos h]
    · exact ih

/-- The first child of each node is at (0,0) and the second at (1,σ). -/
def fork (a : Code) (f : Nat → Nat) (σ : Nat → Nat → Rat) (j b : Nat) : Point :=
  if (fine a f).block j b = b then ⟨0,0⟩ else ⟨1,σ j ((fine a f).block j b)⟩

theorem Binary.flat {k m : Nat} {a : Code} {f : Nat → Nat} {σ : Nat → Nat → Rat} (hm : 0 < m)
    (legal : a.Legal k (cap k)) (h : Binary m a f σ) : Flat m a f (fork a f σ) := by
  have ends {x y : Nat} (xy : x < y) (hy : y ≤ a.last) :
      spot a f (fork a f σ) ((fine a f).edge x y) x = ⟨0,0⟩ ∧
      spot a f (fork a f σ) ((fine a f).edge x y) y =
        ⟨1,σ ((fine a f).edge x y) ((fine a f).block ((fine a f).edge x y) x)⟩ := by
    have pos := Nat.lt_of_lt_of_le hm (Calendar82.edge_bounds hm ⟨legal,h.cut⟩ xy hy).1
    have one := h.first x y xy hy
    have same := ((fine a f).same_block (Nat.le_of_lt xy) _).mpr (Nat.le_refl ((fine a f).edge x y))
    have ne := mt ((fine a f).same_block (Nat.le_of_lt xy) ((fine a f).edge x y-1)).mp (by omega)
    generalize (fine a f).edge x y = e at pos one same ne
    have le := (fine a f).block_le (e-1) y
    have low := ((fine a f).same_block le (e-1)).mp (block_self _ _ y)
    have up := ((fine a f).same_block le e).mpr (by omega)
    constructor
    · unfold spot fork
      rw [one,if_pos (block_self _ _ x)]
    · unfold spot fork
      rw [up,← same,if_neg (fun q => ne (one.trans q))]
  have sec {x y : Nat} (xy : x < y) (hy : y ≤ a.last) : secant a f (fork a f σ) x y =
      σ ((fine a f).edge x y) ((fine a f).block ((fine a f).edge x y) x) := by
    unfold secant slope
    rw [(ends xy hy).1,(ends xy hy).2]
    generalize σ _ _ = s
    change (s-0)/((1:Rat)-0) = s
    rw [Rat.div_def]
    grind
  refine ⟨h.cut,?_,?_,?_⟩
  · intro y hy x xy
    rw [(ends xy hy).1,(ends xy hy).2]
    change (0:Rat) < 1
    decide
  · intro z hz y yz x xy s
    rw [sec xy (by omega),sec yz hz]
    exact h.up x y z xy yz hz s
  · intro z hz y yz x xy s
    rw [sec xy (by omega),sec yz hz]
    exact h.down x y z xy yz hz s

end EH26.Flat82
