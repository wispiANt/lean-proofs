module

public import EH26.Family80

/-! Two columns per color in one array. Each stage has its own columns W and
free columns V, which agree at the canonical colors of the stage. One array
stores both. The two menus have the same common entries and the same slots at
canonical colors. A row identity between W and V on the original line is an
identity in the formal group. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Free80
open Std Lean.Grind Linear Trajectory Describe60 Original74 Array74 Joint55
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block basis)
open Truth67 (Expr Menu column)
open Order69 (Label)
open scoped Classical

/-- The own columns of a stage and its free columns. -/
structure Both (G C : Type) where
  κ : C → C
  common : List G
  own : Index → List G
  free : Index → List G
  n : Nat
  own_size : ∀ i, (own i).length = n
  free_size : ∀ i, (free i).length = n

variable {G C J : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] [DecidableEq C] {a : Nat}

namespace Both
def side (S : Both G C) : Side G :=
  ⟨S.common,fun i => S.own i ++ S.free i,S.n+S.n,fun i => by simp [S.own_size,S.free_size]⟩

def Agree (S : Both G C) (c : Index → C) := ∀ i, S.κ (c i) = c i → S.free i = S.own i
end Both

omit [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [DecidableEq C] in
/-- The first or the second half of every block. -/
theorem half_block {H M : Type} [IntModule H] [IntModule M] (n : Nat) (β : Prop)
    (w v : List H) (T : List M) (hw : w.length = n) (hv : v.length = n) (hT : T.length = n+n) :
    Project (w ++ v) T (if β then w else v) (if β then T.take n else T.drop n) := by
  have l : (T.take n).length = n := by rw [List.length_take]; omega
  have r : (T.drop n).length = n := by rw [List.length_drop]; omega
  have one : Project (w ++ v) (T.take n ++ T.drop n) w (T.take n) := Project.head (hw.trans l.symm)
  have two : Project (w ++ v) (T.take n ++ T.drop n) v (T.drop n) :=
    Project.tail (hw.trans l.symm) (hv.trans r.symm)
  rw [List.take_append_drop] at one two
  split
  · exact one
  · exact two

/-- One half of the slots of a menu, chosen by color. -/
def half (M : Menu C a) (cs : List C) (n : Nat) (β : C → Prop) : Menu C a :=
  slotted M.common cs fun b => if β b then (Truth67.slots M (some b)).take n
    else (Truth67.slots M (some b)).drop n

variable (o : Sweep.Pivot.OrderTable (Label a)) {k d : Nat} (l : Block k d) (x : Matrix R k d)
  (h : R.Enum.Independent x l)

attribute [local instance] funModule in
omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
/-- A row on one half of the columns is a row on both. -/
theorem half_row (S : Both G C) (M : Menu C a) (cs : List C) (full : ∀ b, b ∈ cs)
    (fits : Fits M S.common.length (S.n+S.n)) (β : C → Prop)
    (N : Nat) (ρ : Fin N → C) (is : List (Fin N)) (p : Row) :
    ∃ q : Row, (∀ g : Fin N → Index, dot q (S.side.common ++ is.flatMap fun i => S.side.site (g i)) =
        dot p (S.common ++ is.flatMap fun i => if β (ρ i) then S.own (g i) else S.free (g i))) ∧
      dot q (formal o l x h M N ρ is) = dot p (formal o l x h (half M cs S.n β) N ρ is) := by
  let X := Fin N → Index
  let w := fun (i : Fin N) => spread S.n fun g : X => S.own (g i)
  let v := fun (i : Fin N) => spread S.n fun g : X => S.free (g i)
  let T := fun (i : Fin N) => (Truth67.slots M (some (ρ i))).map (Truth70.eval o l x h N [i.val])
  have hT (i) : (T i).length = S.n+S.n := by simp only [T,List.length_map,fits.sites]
  have lenW (i) : (w i ++ v i).length = (T i).length := by
    rw [hT,List.length_append,spread_length,spread_length]
  have lenK : (still (X:=X) S.common).length =
      (M.common.map (Truth70.eval o l x h N [])).length := by simp [still,fits.common]
  have P : Project (still (X:=X) S.common ++ is.flatMap fun i => w i ++ v i)
      (M.common.map (Truth70.eval o l x h N []) ++ is.flatMap T)
      (still (X:=X) S.common ++ is.flatMap fun i => if β (ρ i) then w i else v i)
      (M.common.map (Truth70.eval o l x h N []) ++ is.flatMap fun i =>
        if β (ρ i) then (T i).take S.n else (T i).drop S.n) :=
    (Project.head lenK).append ((Project.tail lenK (flat_length is lenW)).trans
      (project_flat is lenW fun i => half_block S.n (β (ρ i)) (w i) (v i) (T i)
        (spread_length ..) (spread_length ..) (hT i)))
  obtain ⟨q,one,two⟩ := uniform_row P p
  have wx (i) (g : X) : (w i).map (fun f => f g) = S.own (g i) :=
    spread_apply (f:=fun g : X => S.own (g i)) g (S.own_size _)
  have vx (i) (g : X) : (v i).map (fun f => f g) = S.free (g i) :=
    spread_apply (f:=fun g : X => S.free (g i)) g (S.free_size _)
  refine ⟨q,fun g => ?_,two.trans ?_⟩
  · have := one g
    simp only [List.map_append,List.map_flatMap,still_apply,wx,vx] at this
    refine this.trans (congrArg (fun ys => dot p (S.common ++ ys)) ?_)
    unfold List.flatMap
    refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
    split
    · exact wx i g
    · exact vx i g
  · refine congrArg (dot p) ?_
    unfold formal
    refine congrArg (M.common.map (Truth70.eval o l x h N []) ++ ·) ?_
    unfold List.flatMap
    refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
    rw [half,slotted_slots _ _ _ _ (full _)]
    split
    · exact List.map_take.symm
    · exact List.map_drop.symm

variable {o l x h}

/-- The two menus of a stage. -/
structure Twin (o : Sweep.Pivot.OrderTable (Label a)) {k d : Nat} (l : Block k d)
    (x : Matrix R k d) (h : R.Enum.Independent x l) (c : Index → C) (S : Both G C)
    (m u : Menu C a) : Prop where
  own : Fits m S.common.length S.n
  free : Fits u S.common.length S.n
  common : u.common = m.common
  canonical : ∀ b, S.κ b = b → Truth67.slots u (some b) = Truth67.slots m (some b)
  /-- A row identity between own and free columns on the line holds in the array. -/
  linked : ∀ (N : Nat) (ρ : Fin N → C) (is : List (Fin N)) (p q : Row),
    (∀ g : Fin N → Index, (∀ i j, i < j → g i < g j) → (fun i => c (g i)) = ρ →
      dot p (S.common ++ is.flatMap fun i => S.own (g i)) =
        dot q (S.common ++ is.flatMap fun i => S.free (g i))) →
    dot p (formal o l x h m N ρ is) = dot q (formal o l x h u N ρ is)

/-- Own and free columns of all stages as separate sides. -/
def sides (S : J → Both G C) : J × Bool → Side G
  | (j,true) => ⟨(S j).common,(S j).own,(S j).n,(S j).own_size⟩
  | (j,false) => ⟨(S j).common,(S j).free,(S j).n,(S j).free_size⟩

def menus (m u : J → Menu C a) : J × Bool → Menu C a
  | (j,true) => m j
  | (j,false) => u j

end EH26.Frame.Free80
