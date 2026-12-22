module

public import EH26.Cert50Slots

/-! Actual storage for an answered step. Earlier group entries are
prefixes. The current column is padded at the tail of the site so the
next step again has a constant site width. No padding contributes to
any pivot comparison. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Natural Trajectory Place49
open EH25.SweepOnline (orient orient_map)
open EH26.Sweep.Scalar.Field.Uni

namespace Scheme
variable {C A F Z Y : Type} [Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]
  (D : Scheme F A C (Group F) Z Y) (back : Bool) (old : Entries (Group F))

def block (i : Index) (b : C) := vector (D.optionCol i b) ++ D.optionQ i b

def widths (bs : List C) := (bs.map (fun b => D.dim b + D.q.length)).sum
def maxWidth := (D.colors.map D.dim).sum
def padding (i : Index) := List.replicate (D.maxWidth - D.dim (D.color i)) (0 : Group F)

def store : Entries (Group F) where
  common := old.common ++ D.q
  site x :=
    let i := direction back x
    old.site x ++ vector (D.u i) ++ D.colors.flatMap (D.block i) ++ D.padding i

theorem position (i : Index) :
    site back (D.store back old) i =
      old.site (direction back i) ++ vector (D.u i) ++ D.colors.flatMap (D.block i) ++
        D.padding i := by
  unfold site store
  dsimp only
  rw [Profile50.involution]

def cut (b : C) := (List.append_of_mem (D.full b)).choose

theorem splitAt (b : C) : ∃ tail, D.colors = D.cut b ++ b::tail :=
  (List.append_of_mem (D.full b)).choose_spec

def offsets (n : Nat) (count : List C → Nat) : Offsets C where
  count := count
  common := old.common.length + D.q.length
  initial := old.common.length
  width _ := n + D.maxWidth + D.widths D.colors
  col _ := n
  alt c b := n + D.dim c + D.widths (D.cut b)

theorem leWidth (c : C) : D.dim c ≤ D.maxWidth := by
  suffices ∀ l : List C, c ∈ l → D.dim c ≤ (l.map D.dim).sum from this _ (D.full c)
  intro l m
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl | k
    · omega
    exact Nat.le_trans (ih k) (Nat.le_add_left _ _)

variable (lengths : ∀ i b, (D.optionQ i b).length = D.q.length)
include lengths

theorem blocks (i : Index) (bs : List C) :
    (bs.flatMap (D.block i)).length = D.widths bs := by
  simp only [List.length_flatMap,widths,block,List.length_append,vector,List.length_map,
    List.length_finRange,lengths]

theorem store_width {n : Nat} (size : ∀ x, (old.site x).length = n) (x : Index) :
    ((D.store back old).site x).length = n + D.maxWidth + D.widths D.colors := by
  simp only [store,List.length_append,size,D.blocks lengths,vector,List.length_map,
    List.length_finRange,padding,List.length_replicate]
  have := D.leWidth (D.color (direction back x))
  omega

theorem packed {n : Nat} (size : ∀ x, (old.site x).length = n) {T : Tests}
    {v : Index → Tape F} {count : List C → Nat}
    (shape : ∀ xs, Increasing xs →
      (nonzero (lower D back T v (D.store back old) xs)).length = count (xs.map D.color)) :
    Packed D back T v (D.store back old) (D.offsets old n count) := by
  refine ⟨shape,List.length_append,⟨old.common,[],by simp [store],rfl⟩,
    fun _ => D.store_width back old lengths size _,?_,?_⟩
  · intro i
    refine ⟨old.site (direction back i), D.colors.flatMap (D.block i) ++ D.padding i,?_,size _⟩
    rw [D.position,List.append_assoc _ _ (D.padding i)]
  intro i b _
  obtain ⟨tail,e⟩ := D.splitAt b
  refine ⟨old.site (direction back i) ++ vector (D.u i) ++ (D.cut b).flatMap (D.block i),
    tail.flatMap (D.block i) ++ D.padding i,?_,?_,lengths _ _⟩
  · rw [D.position,e]
    simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc,block]
  simp only [List.length_append,size,D.blocks lengths,vector,List.length_map,
    List.length_finRange,offsets]

end Scheme

end EH26.Frame.Cert50
